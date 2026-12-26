// Search input only. Encode each arm in base four, least significant digit newest.
#include <bits/stdc++.h>
using namespace std;
using u=uint32_t;
using L=uint64_t;
void need(bool t){if(!t)throw runtime_error("table check");}
struct Grid{
 int w;
 u mask,flip,base;
 vector<u> steps;
 explicit Grid(int n):w(n),mask((1u<<(2*n))-1),flip(2*mask/3),base(mask+1),steps(4*base){
    for(u j=0;j<base;j++)for(u k=0;k<4;k++){
       u a=k>>1, c=k&1, out=0;
       for(int i=w-1;i>=0;--i){
          u x=j>>(2*i)&3;
          u b=x&1;
          u v=(!b)&&(c||((x>>1)==a));
          u y=b+v-c;need(y<=1);
          out=(out<<2)|(x&2)|y;
          c=v;
       }
       steps[4*j+k]=4*out+2*a+c;
    }
 }
 L key(u a,u b)const{
    if(a&2)a^=flip,b^=flip;
    return (L(a)<<(2*w))|b;
 }
 L transition(u a,u b,u k,u &d)const{
    u z=steps[4*b+k];d=z&1;
    return key((4*a+(z&3))&mask,z>>2);
 }
 u hist(u a,int h)const{
    u ans=0;
    for(int j=0;j<h;j++)ans|=((a>>(2*j+1))&1)<<j;
    return ans;
 }
};
vector<L> generation(int w,const vector<L>& old){
 Grid g(w),p(w-1);
 vector<L> all;all.reserve(old.size()*16);
 for(auto s:old){
    u a=s>>(2*(w-1)),b=s&p.mask;
    for(u i=0;i<4;i++)for(u j=0;j<4;j++){
       u r=p.steps[4*b+i],c=p.steps[4*a+j];
       u z=max({r&1,c&1,u(i/2==j/2)});
       u x=(c&~3u)+(i&2)+z-(c&1);
       u y=(r&~3u)+(j&2)+z-(r&1);
       all.push_back(g.key(x,y));
    }
 }
 sort(all.begin(),all.end());
 all.erase(unique(all.begin(),all.end()),all.end());
 all.shrink_to_fit();
 return all;
}
template<class T>void save(string p,const vector<T>& data){
 ofstream f(p,ios::binary);
 f.write((char*)data.data(),data.size()*sizeof(T));
 f.close();need(bool(f));
}
struct Map{
 vector<L> tab;
 vector<u> start;
 size_t base=0;int bits;
 Map(vector<L> &&v,int w):tab(move(v)),bits(max(w*4-21,1)){
   size_t n=(tab.back()>>bits)+1;
   start.resize(n+1);size_t i=0;
   for(size_t a=0;a<=n;a++){
     while(i<tab.size()&&(tab[i]>>bits)<a)++i;
     start[a]=i;
   }
   need(start.back()==tab.size());
 }
 u at(L key)const{
    L a=key>>bits;
    auto p=lower_bound(tab.begin()+start.at(a),tab.begin()+start.at(a+1),key);
    need(p!=tab.end()&&*p==key);
    return p-tab.begin();
 }
};
int main(int argc,char**argv){
 need(argc>=3);int end=stoi(argv[1]);string dir=argv[2];int from=argc>3?stoi(argv[3]):1;
 need(end>=1&&end<=8);vector<L> old={0};Map prev(move(old),0);
 for(int w=1;w<=end;w++){
    Grid g(w);
    Map data(generation(w,prev.tab),w);
    auto &ss=data.tab;
    cout<<"size "<<w<<" "<<ss.size()<<" cpu "<<clock()/1e6<<endl;
    if(w>=from){
       string root=dir+"/g"+to_string(w);
       int h=max(1,w-1);if(argc>4)h=min(stoi(argv[4]),w);
       save(root+".keys",ss);
       u low=(1u<<(2*w-2))-1;
       vector<array<u,4>> vs(ss.size());
       vector<array<u,5>> rows;
       vector<u> groups(ss.size(),UINT_MAX);
       for(u i=0;i<ss.size();i++){
          u a=ss[i]>>(2*w),b=ss[i]&g.mask;
          u sw=data.at(g.key(b,a)),lift=prev.at(L(a&low)<<(2*w-2)|(b&low));
          u x=g.hist(a,h);
          u tag=i;
          if(h<w) {
             // Compress by dropping oldest digit of first arm.
             // A shift maps several different old edges to one outgoing row.
             for(u l=0;l<(a>>(2*w-2));l++){
                L z=g.key((a&low)+(l<<(2*w-2)),b);
                auto p=lower_bound(ss.begin(),ss.begin()+i,z);
                if(p!=ss.begin()+i&&*p==z){tag=p-ss.begin();break;}
             }
          }
          if(groups[tag]==UINT_MAX){
            array<u,5> row;row[0]=x;
            for(u k=0;k<4;k++){
                u d;L z=g.transition(a,b,k,d);row[k+1]=2*data.at(z)+d;
            }
            groups[tag]=rows.size();
            rows.push_back(row);
          }
          vs[i]={sw,groups[tag],lift,a&3};
       }
       save(root+".vert",vs);save(root+".rows",rows);
       ofstream f(root+".meta");f<<w<<" "<<h<<" "<<ss.size()<<" "<<rows.size()<<" "<<prev.tab.size()<<endl;
       cout<<"rows "<<rows.size()<<" cpu "<<clock()/1e6<<endl;
    }
    prev=move(data);
 }
}
