// Exploration only. Locate promising linear constraints in the two scalars.
// The final inequality is proved separately by exact.cpp; no double here is trusted.
#include "table.hpp"
#include <cmath>
#include <iomanip>
#include <utility>

struct Line {
    U i,m,n;
    long double a,b;
    long double at(long double y) const { return a+b*y; }
};
struct Hull {
    struct Node { Line line; U child[2]{}; };
    vector<Node> tree{{}};
    void add(Line l) {
        // A sparse Li Chao tree on [1,4] is just a search heuristic.
        U curr=1;
        if (tree.size()==1) {tree.push_back(Node{l});return;}
        long double lo=1,hi=4;
        for (int depth=0;depth<55;depth++) {
            Node& node=tree[curr];
            long double mid=(lo+hi)/2;
            if (l.at(mid)>node.line.at(mid)) std::swap(l,node.line);
            bool left=l.at(lo)>node.line.at(lo);
            if (!left && l.at(hi)<=node.line.at(hi)) return;
            if (left) hi=mid; else lo=mid;
            if (!node.child[!left]) {
                node.child[!left]=tree.size();
                tree.push_back(Node{l});
                return;
            }
            curr=node.child[!left];
        }
    }
    void emit() const {
        for (U k=1;k<tree.size();k++) {
            const Line& l=tree[k].line;
            std::cout<<l.i<<" "<<l.m<<" "<<l.n<<"\n";
        }
    }
};
struct Part {
    long double a=0,b=0;
    Part operator+(const Part& o) const {return {a+o.a,b+o.b};}
};
struct Search {
    Hull h;
    array<Part,16> side(const Table& f,U A,U B,long double z) {
        Part paid[2][2][4];
        for (U u=0;u<2;u++) for (U c=0;c<2;c++) {
            auto e=f.rows[B][2*u+c];
            U idx=f.locate(((4*A+2*u+e.delta)&f.mask),e.new_arm);
            auto coeff=(((A>>1)&1u)==u ? z : 1/z)/2;
            for (U m=0;m<4;m++) {
                auto value=f.p[idx][f.updated[A][u][m]]*coeff;
                if (e.delta) paid[u][c][m].b=value;
                else paid[u][c][m].a=value;
            }
        }
        array<Part,16> out;
        for (U m=0;m<4;m++) for (U n=0;n<4;n++)
            out[4*m+n]=paid[0][Table::enter(B,0,n)][m]+paid[1][Table::enter(B,1,n)][m];
        return out;
    }
    void key(const Table& f,U i,const vector<long double>& prices) {
        U A=f.keys[i]>>f.shift,B=f.keys[i]&f.mask;
        U j=f.locate(B,A);
        if (j<i) return;
        auto r=side(f,A,B,prices[f.history[A]]),s=side(f,B,A,prices[f.history[B]]);
        for(U m=0;m<4;m++) for(U n=0;n<4;n++) {
            long p=long(f.p[i][m])+f.p[j][n];
            if(p<=0) fail("nonpositive",i);
            auto t=r[4*m+n]+s[4*n+m];
            h.add({i,m,n,t.a/p,t.b/p});
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=3) fail("args");
    U w,h;L n,X,Y,D,p,q;
    if(!(std::cin>>w>>h>>n>>X>>Y>>D>>p>>q) || w>8 || h>w || h==0) fail("profile");
    Table f;
    f.rates.resize(1u<<(h-1));
    vector<long double> prices;
    for(U i=0;i<f.rates.size();i++) {
        L z;
        if(!(std::cin>>z) || !z) fail("price");
        prices.push_back(static_cast<long double>(z)/D);
    }
    f.build(w,h,n,argv[1],argv[2]);
    #pragma omp parallel
    {
        Search s;
        #pragma omp for schedule(static)
        for(U i=0;i<n;i++) s.key(f,i,prices);
        #pragma omp critical
        s.h.emit();
    }
}
