// Arbitrary rational x and y. engine.hpp is the part of exact.cpp before main.
#include "engine.hpp"
void natural(Big& b) {
    std::string token;
    if (!(std::cin>>token) || mpz_set_str(b.z,token.c_str(),10) || mpz_sgn(b.z)<=0)
        fail("positive rational component");
}
int main(int argc,char** argv) {
    if(argc!=3) fail("arguments");
    U w,h;L n,D;
    if(!(std::cin>>w>>h>>n>>D) || w<2 || w>8 || !h || h>w || !n || n>=(1ul<<32) || !D)
        fail("metadata");
    Big xn,xd,yn,yd;
    natural(xn);natural(xd);natural(yn);natural(yd);
    if(mpz_cmp(xn.z,xd.z)>=0 || mpz_cmp(yn.z,yd.z)<=0) fail("scalar order");
    Table f;
    f.rates.resize(1u<<(h-1));
    for(auto& r:f.rates) {
        L z;
        if(!(std::cin>>z) || !z) fail("price");
        r.price=z;
        // x=xn/xd, y=yn/yd, same-letter price=z/D, other=D/z.
        // Common denominator for one orientation: 2*xd*yd*D*z.
        mpz_mul(r.den.z,xd.z,yd.z);
        mpz_mul_ui(r.den.z,r.den.z,D);
        mpz_mul_ui(r.den.z,r.den.z,z);
        mpz_mul_ui(r.den.z,r.den.z,2);
        for(U t=0;t<2;t++) {
            Big left,right;
            mpz_mul_ui(left.z,xn.z,t?D:z);
            mpz_mul_ui(left.z,left.z,100);
            mpz_mul_ui(right.z,xd.z,t?z:D);
            mpz_mul_ui(right.z,right.z,99);
            if(mpz_cmp(left.z,right.z)>0) fail("price bound");
            for(U d=0;d<2;d++) {
                auto& mult=r.factor[t][d];
                mpz_mul(mult.z,xn.z,d?yn.z:yd.z);
                mpz_mul_ui(mult.z,mult.z,t?D:z);
                mpz_mul_ui(mult.z,mult.z,t?D:z);
            }
        }
    }
    std::string extra;if(std::cin>>extra) fail("trailing metadata");
    f.build(w,h,n,argv[1],argv[2]);
    Thread total;
    #pragma omp parallel
    {
        Thread work;
        #pragma omp for schedule(dynamic,2048)
        for(U i=0;i<n;i++) work.visit(f,i);
        #pragma omp critical
        total.merge(work);
    }
    if(2*total.orbits-total.fixed!=n || total.combinations!=16*total.orbits ||
        !total.minimum.present || !total.relative.present ||
        mpz_sgn(total.minimum.num.z)!=0 || mpz_sgn(total.relative.num.z)!=0)
        fail("intersection does not bind");
    const auto& m=total.minimum;
    std::cout<<"{\"orbits\":"<<total.orbits<<",\"fixed\":"<<total.fixed
        <<",\"combinations\":"<<total.combinations<<",\"zero_slacks\":"<<total.zero
        <<",\"minimum_mass\":"<<total.pmin<<",\"minimum_slack\":0"
        <<",\"binding_example\":["<<m.i<<","<<m.a<<","<<m.b<<"]}\n";
}
