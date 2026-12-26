// Independent verifier of the four-column binary LCS certificate.
// The only input files are the signed table, the parameter JSON (via replay.py)
// and a candidate ordered list of keys. No rounded multipliers or slack inputs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <tuple>
#include <vector>
#include <gmp.h>
#include <omp.h>
using std::array;
using std::vector;
using U = uint32_t;
using L = unsigned long;
using Quad = array<int32_t,4>;
static_assert(std::endian::native==std::endian::little && sizeof(L)==8 && sizeof(Quad)==16);

[[noreturn]] void fail(const char* what, uint64_t key=0) {
    std::fprintf(stderr,"FAIL %s (%llu)\n",what,static_cast<unsigned long long>(key));
    std::fflush(stderr);
    std::_Exit(2);
}

template <class T>
vector<T> read_exact(const char* file, size_t count) {
    std::ifstream in(file,std::ios::binary);
    vector<T> out(count);
    if (!in.read(reinterpret_cast<char*>(out.data()),count*sizeof(T)) ||
        in.peek()!=std::char_traits<char>::eof() || in.bad()) fail("input size/read");
    return out;
}

// Every price, multiplier, weighted successor, numerator and denominator
// is represented as an arbitrary-precision integer.
struct Big {
    mpz_t z;
    Big() { mpz_init(z); }
    Big(const Big& b) { mpz_init_set(z,b.z); }
    Big& operator=(const Big& b) { mpz_set(z,b.z); return *this; }
    ~Big() { mpz_clear(z); }
};
struct Rates {
    L price{};
    Big den, factor[2][2]; // [0 = same / 1 = different][corner increment]
    void assign(L X, L Y, L D, L Z) {
        if (!Z) fail("zero price");
        price=Z;
        Big l,r;
        mpz_set_ui(l.z,100);
        mpz_mul_ui(l.z,l.z,X);  // 100 X
        mpz_set_ui(r.z,99);
        mpz_mul_ui(r.z,r.z,Z);  // 99 Z
        if (mpz_cmp(l.z,r.z)>0) fail("reciprocal price");
        mpz_mul_ui(l.z,l.z,Z);  // 100 X Z
        mpz_ui_pow_ui(r.z,D,2);
        mpz_mul_ui(r.z,r.z,99); // 99 D^2
        if (mpz_cmp(l.z,r.z)>0) fail("price");
        mpz_ui_pow_ui(den.z,D,3);
        mpz_mul_ui(den.z,den.z,2);
        mpz_mul_ui(den.z,den.z,Z); // 2 D^3 Z
        for (U t=0;t<2;t++) for (U d=0;d<2;d++) {
            auto& m=factor[t][d];
            mpz_ui_pow_ui(m.z,t==0?Z:D,2);
            mpz_mul_ui(m.z,m.z,X);
            mpz_mul_ui(m.z,m.z,d==0?D:Y);
        }
    }
};

struct Address { uint64_t mask=0; U offset=0; };
struct Edge { U new_arm,delta; };
struct Table {
    U w, shift, mask, letters;
    vector<uint64_t> keys;
    vector<Quad> p;
    vector<Address> index;
    vector<array<Edge,4>> rows;
    vector<U> history;
    vector<array<array<U,4>,2>> updated; // [base arm][absolute u][old mask]
    vector<Rates> rates;

    U canonical(U A,U B) const {
        if (A&2u) { A^=letters; B^=letters; }
        return (A<<shift)|B;
    }
    U locate(U A,U B) const {
        const U key=canonical(A,B);
        const Address& a=index[key>>6];
        const uint64_t bit=uint64_t{1}<<(key&63u);
        if (!(a.mask&bit)) fail("missing key",key);
        const U i=a.offset+std::popcount(a.mask&(bit-1));
        if (i>=keys.size() || keys[i]!=key) fail("lookup mismatch",key);
        return i;
    }
    // Direct height computation, starting both old and new rows at the
    // remote end, with its incoming difference read from the opposite mask.
    Edge compute(U B,U u,U input) const {
        int above=0, below=static_cast<int>(input);
        U output=0;
        for (int k=static_cast<int>(w)-1;k>=0;k--) {
            U digit=(B>>(2*k))&3u, v=digit>>1;
            int diag=above;
            above+=int(digit&1u);
            int current=std::max({above,below,diag+int(v==u)});
            int slope=current-below;
            if (slope<0 || slope>1 || current<above || current>above+1)
                fail("invalid row increment",B);
            output|=(2*v+U(slope))<<(2*k);
            below=current;
        }
        return {output,U(below-above)};
    }
    void build(U width,U hist, size_t n, const char* keyfile,const char* tablefile) {
        w=width; shift=2*w; mask=(1u<<shift)-1u; letters=(mask/3u)*2u;
        keys=read_exact<uint64_t>(keyfile,n);
        p=read_exact<Quad>(tablefile,n);
        index.resize((size_t{1}<<(4*w))>>6);
        for (U i=0;i<n;i++) {
            const auto key=keys[i];
            if (key>=(uint64_t{1}<<(4*w)) || ((key>>shift)&2u)!=0)
                fail("noncanonical key",key);
            if (i && key<=keys[i-1]) fail("unsorted or repeated key",key);
            Address& a=index[key>>6];
            if (!a.mask) a.offset=i;
            a.mask|=uint64_t{1}<<(key&63u);
        }
        // Both pads have all digits (letter 0, slope 1), and both response masks are zero.
        const U pad=mask/3u;
        (void)locate(pad,pad);
        rows.resize(mask+1);
        updated.resize(mask+1);
        history.resize(mask+1);
        for (U A=0;A<=mask;A++) {
            U h=0;
            for (U k=1;k<hist;k++) h|=(((A>>(2*k+1))^(A>>1))&1u)<<(k-1);
            history[A]=h;
            const U alpha=(A>>1)&1u;
            const U a=A>>(shift-1), b=(A>>(shift-2))&1u;
            for (U u=0;u<2;u++) for (U m=0;m<4;m++) {
                // Reconstruct both response bits in absolute-letter coordinates.
                U output=0;
                for (U v=0;v<2;v++) {
                    const U before=(m>>(v^alpha))&1u;
                    const U after=std::max({b,before,U(a==v)})-b;
                    output|=after<<(v^u);
                }
                U check=b ? 0u : m|(1u<<(a^alpha));
                if (u!=alpha) check=((check&1u)<<1)|(check>>1);
                if (output!=check || output>3) fail("response update",A);
                updated[A][u][m]=output;
            }
            if (h>=rates.size()) fail("history index",A);
        }
        for (U B=0;B<rows.size();B++) for (U u=0;u<2;u++) for (U c=0;c<2;c++)
            rows[B][2*u+c]=compute(B,u,c);
        // Histories and response masks are relative to each arm's own
        // newest letter. Simultaneous complement preserves both indices.
        for (U B=0;B<=mask;B++) {
            U C=B^letters;
            if (history[B]!=history[C]) fail("complement of history",B);
            for (U j=0;j<4;j++) {
                const auto& a=rows[B][j]; const auto& b=rows[C][j^2u];
                if (a.delta!=b.delta || (a.new_arm^letters)!=b.new_arm)
                    fail("complement of update",B);
            }
            for (U u=0;u<2;u++) for (U m=0;m<4;m++) {
                if (updated[B][u][m]!=updated[C][u^1u][m] ||
                    enter(B,u,m)!=enter(C,u^1u,m)) fail("complement of response",B);
            }
        }
    }
    static U enter(U B,U u,U n) { return (n>>(u^((B>>1)&1u)))&1u; }
};

struct Minimum {
    Big num,den;
    U i=0,j=0,a=0,b=0;
    bool present=false;
    void consider(const Big& n,const Big& d,U I,U J,U A,U B,Big& left,Big& right) {
        if (present) {
            mpz_mul(left.z,n.z,den.z);
            mpz_mul(right.z,num.z,d.z);
            int cmp=mpz_cmp(left.z,right.z);
            if (cmp>0 || (cmp==0 && std::tie(I,A,B)>=std::tie(i,a,b))) return;
        }
        i=I;j=J;a=A;b=B;num=n;den=d;present=true;
    }
};
struct Thread {
    Big residual[2][4][4],weighted[2][2][4],joint,den,prod1,prod2,least,relative_num;
    Minimum minimum,relative;
    uint64_t orbits=0,fixed=0,combinations=0,zero=0;
    int64_t pmin=std::numeric_limits<int64_t>::max();
    void half(const Table& f,U A,U B,U idx,U which) {
        const Rates& ra=f.rates[f.history[A]];
        const Rates& rb=f.rates[f.history[B]];
        for (U u=0;u<2;u++) for (U c=0;c<2;c++) {
            const auto& edge=f.rows[B][2*u+c];
            const U Anew=((A<<2)|(2*u+edge.delta))&f.mask;
            const U row=f.locate(Anew,edge.new_arm);
            const Big& coeff=ra.factor[u^((A>>1)&1u)][edge.delta];
            for (U m=0;m<4;m++) {
                const U column=f.updated[A][u][m];
                mpz_mul_si(weighted[u][c][m].z,coeff.z,f.p[row][column]);
            }
        }
        for (U m=0;m<4;m++) for (U n=0;n<4;n++) {
            Big& r=residual[which][m][n];
            mpz_mul_si(r.z,ra.den.z,f.p[idx][m]);
            // Exactly one input per u is used. No endpoint maximization.
            for (U u=0;u<2;u++) {
                const U c=Table::enter(B,u,n);
                mpz_sub(r.z,r.z,weighted[u][c][m].z);
            }
            mpz_mul_ui(r.z,r.z,rb.price);
        }
    }
    void visit(const Table& f,U i) {
        const U A=f.keys[i]>>f.shift, B=f.keys[i]&f.mask;
        const U j=f.locate(B,A);
        const U C=f.keys[j]>>f.shift, E=f.keys[j]&f.mask;
        if (f.canonical(E,C)!=f.keys[i]) fail("swap involution",i);
        if (j<i) return;
        orbits++; fixed+=(i==j);
        half(f,A,B,i,0);
        half(f,B,A,j,1);
        const Rates& ra=f.rates[f.history[A]];
        const Rates& rb=f.rates[f.history[B]];
        mpz_mul_ui(den.z,ra.den.z,rb.price);
        U arg_a=0,arg_b=0,rel_a=0,rel_b=0;
        L rel_p=0;
        for (U a=0;a<4;a++) for (U b=0;b<4;b++) {
            const int64_t p=int64_t(f.p[i][a])+f.p[j][b];
            pmin=std::min(p,pmin);
            if (p<1) fail("combined potential below one",i);
            mpz_add(joint.z,residual[0][a][b].z,residual[1][b][a].z);
            if (mpz_sgn(joint.z)<0) fail("negative exact slack",i);
            zero+=(mpz_sgn(joint.z)==0);
            if ((a==0 && b==0) || mpz_cmp(joint.z,least.z)<0) {
                least=joint; arg_a=a; arg_b=b;
            }
            // Within this orbit the common denominator is fixed. Compare
            // slack/(P+P') by multiplying both sides by the positive P sums.
            mpz_mul_ui(prod1.z,joint.z,rel_p);
            mpz_mul_ui(prod2.z,relative_num.z,p);
            if (!rel_p || mpz_cmp(prod1.z,prod2.z)<0) {
                relative_num=joint; rel_p=p; rel_a=a; rel_b=b;
            }
            combinations++;
        }
        minimum.consider(least,den,i,j,arg_a,arg_b,prod1,prod2);
        mpz_mul_ui(den.z,den.z,rel_p);
        relative.consider(relative_num,den,i,j,rel_a,rel_b,prod1,prod2);
    }
    void merge(const Thread& t) {
        orbits+=t.orbits; fixed+=t.fixed; combinations+=t.combinations; zero+=t.zero;
        pmin=std::min(pmin,t.pmin);
        const auto& m=t.minimum;
        if (m.present) minimum.consider(m.num,m.den,m.i,m.j,m.a,m.b,prod1,prod2);
        const auto& r=t.relative;
        if (r.present) relative.consider(r.num,r.den,r.i,r.j,r.a,r.b,prod1,prod2);
    }
};

int main(int argc,char** argv) {
    if (argc!=3) fail("arguments: KEYS SIGNED_TABLE");
    U w,h; L n,X,Y,D,p,q;
    if (!(std::cin>>w>>h>>n>>X>>Y>>D>>p>>q) || w<2 || w>8 || h<1 || h>w || !n || n>=(1ul<<32) ||
        !X || !(X<D && D<Y) || !p || !q || p>100000 || q>100000)
        fail("parameters");
    Big a,b,d;
    mpz_ui_pow_ui(a.z,X,2*q);
    mpz_ui_pow_ui(b.z,Y,p);
    mpz_mul(a.z,a.z,b.z);
    mpz_ui_pow_ui(d.z,D,2*q+p);
    if (mpz_cmp(a.z,d.z)<=0) fail("power test");
    Table f;
    f.rates.resize(1u<<(h-1));
    for (auto& r : f.rates) {
        L z;
        if (!(std::cin>>z)) fail("missing price");
        r.assign(X,Y,D,z);
    }
    std::string extra;
    if (std::cin>>extra) fail("trailing parameter data");
    f.build(w,h,n,argv[1],argv[2]);
    uint64_t negatives=0;
    int32_t lo=std::numeric_limits<int32_t>::max(),hi=std::numeric_limits<int32_t>::min();
    for (const auto& row : f.p) for (int32_t v : row) {
        negatives+=(v<0); lo=std::min(lo,v); hi=std::max(hi,v);
    }
    std::fprintf(stderr,"Input, price, power, seed, order, row complement checks passed. %lu keys.\n",n);
    Thread total;
    #pragma omp parallel
    {
        Thread work;
        #pragma omp for schedule(dynamic,2048)
        for (U i=0;i<n;i++) {
            work.visit(f,i);
            if (i && !(i%8388608u)) std::fprintf(stderr,"Reached block starting at %u\n",i);
        }
        #pragma omp critical
        total.merge(work);
    }
    if (2*total.orbits-total.fixed!=n || total.combinations!=16*total.orbits ||
        !total.minimum.present || !total.relative.present) fail("coverage");
    const auto& m=total.minimum;
    const auto& r=total.relative;
    std::cout<<"{\n"
             <<"  \"base_rows\": "<<n<<", \"seed_index\": "<<f.locate(f.mask/3,f.mask/3)<<",\n"
             <<"  \"swap_orbits\": "<<total.orbits<<", \"swap_fixed\": "<<total.fixed<<",\n"
             <<"  \"full_row_rules\": "<<4*f.rows.size()<<", \"successor_keys_checked\": "<<8*total.orbits<<",\n"
             <<"  \"successor_values_checked\": "<<32*total.orbits<<", \"weighted_terms_used\": "<<64*total.orbits<<",\n"
             <<"  \"mask_pairs_tested\": "<<total.combinations<<", \"zero_slacks\": "<<total.zero<<",\n"
             <<"  \"negative_entries\": "<<negatives<<", \"table_min\": "<<lo<<", \"table_max\": "<<hi<<",\n"
             <<"  \"minimum_combined_potential\": "<<total.pmin<<",\n"
             <<"  \"minimum_slack\": {\"i\": "<<m.i<<", \"j\": "<<m.j
             <<", \"key\": "<<f.keys[m.i]<<", \"swapped_key\": "<<f.keys[m.j]
             <<", \"m\": "<<m.a<<", \"n\": "<<m.b<<",\n";
    gmp_printf("    \"raw_numerator\": \"%Zd\", \"raw_denominator\": \"%Zd\"},\n",m.num.z,m.den.z);
    std::cout<<"  \"minimum_relative_slack\": {\"i\": "<<r.i<<", \"j\": "<<r.j
             <<", \"key\": "<<f.keys[r.i]<<", \"swapped_key\": "<<f.keys[r.j]
             <<", \"m\": "<<r.a<<", \"n\": "<<r.b<<",\n";
    gmp_printf("    \"raw_numerator\": \"%Zd\", \"raw_denominator\": \"%Zd\"}\n}\n",r.num.z,r.den.z);
}
