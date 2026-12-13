/*
   Independent fixed-role audit for z_RL(14,4).
   Unlike the first search: the row signatures are decided up front; all
   current and phantom P rows are actually checked after deletion of future
   pairs. No external cap tables, SAT, DSU, vertical-path rule or PP tables.
*/
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <chrono>
#include <string>
#include <cstring>
#include <cassert>
#include <cstdlib>
using namespace std;
using u8=uint8_t;using u16=uint16_t;using u64=uint64_t;
constexpr u8 O=99,B=77; // unitary (dot), blank (unfinished)
constexpr u8 cols[6]={3,5,6,9,10,12};
int asPair[16];
u16 sq[16],cutMask[16][16];
int pop(u64 b){return __builtin_popcountll(b);}
int first(u64 b){return __builtin_ctzll(b);}
void init(){
 for(int i=0;i<6;i++)asPair[cols[i]]=1<<i;
 for(int x=0;x<16;x++)for(int a=0;a<4;a++)for(int b=0;b<4;b++)
    if(a!=b&&(x&(1<<b))){
       if(x&(1<<a))sq[x]|=1<<(4*a+b);
       cutMask[4*a][x]|=(1<<(4*a+b))|(1<<(4*b+a));
    }
}
struct Layout {
 u8 cell[56];
 u64 blank;
 void initrow(int r,int mask){
    for(int j=0;j<4;j++)cell[4*r+j]=(mask>>j&1)?O:B;
 }
 void tie(int x,int y){assert(x!=y&&cell[x]==B&&cell[y]==B);cell[x]=y;cell[y]=x;}
 int pmask(int n)const{
    int z=0;
    for(int i=0;i<n;i++){
      int f=0;for(int a=0;a<4;a++)if(cell[4*i+a]==O)f|=1<<a;
      assert(pop(f)==1||pop(f)==2);
      assert(!(z&asPair[f]));z|=asPair[f];
    }
    return z;
 }
 void refresh(int n){blank=0;for(int i=0;i<4*n;i++)if(cell[i]==B)blank|=1ULL<<i;}
 int appendP(int n,int outside){
    for(int i=0;i<6;i++)if(outside>>i&1)initrow(n++,cols[i]);return n;
 }
 void display(int n)const{
   cout<<"[";for(int r=0;r<n;r++){
     cout<<(r?",[":"[");for(int a=0;a<4;a++){
       int i=4*r+a,j=cell[i];
       cout<<(a?",":"")<<(j==O?0:j==B?-1:1+min(i,j));
     }cout<<"]";
   }cout<<"]"<<endl;
 }
};
struct Rules {
 u16 v[14][14];
 int outstanding;
 bool sees(int x,int y)const{return !(v[x/4][y/4]&(1<<((x%4)*4+y%4)));}
 // completeGrid=true means future cells are NOT holes. Current pairs only.
 bool run(const Layout&u,int n,bool completeGrid=false){
    int occ[14],p[28],q[28],k=0;
    for(int r=0;r<n;r++){
       int z=0;
       for(int a=0;a<4;a++){
          int x=4*r+a,y=u.cell[x];
          if(y!=B || completeGrid)z|=1<<a;
          if(y<56&&x<y){p[k]=x;q[k++]=y;}
       }
       occ[r]=z;v[r][r]=0;
       for(int t=0;t<r;t++)v[t][r]=v[r][t]=sq[occ[t]&z];
    }
    for(int i=0;i<k;i++){
      int a=p[i]&3,b=q[i]&3,r=p[i]/4,s=q[i]/4;
      if(u.cell[4*r+b]==4*s+a){
         u16 mask=(1<<(4*a+b))|(1<<(4*b+a));
         v[r][s]&=~mask;v[s][r]&=~mask;
      }
    }
    for(;;){
      bool changed=false;outstanding=0;
      for(int i=0;i<k;i++){
        int r=p[i]/4,s=q[i]/4,pa=4*(p[i]%4),pb=4*(q[i]%4);
        if(!sees(p[i],q[i])){outstanding++;continue;}
        for(int t=0;t<n;t++){
          int m=((v[t][r]>>pa)^(v[t][s]>>pb))&15;
          if(!m)continue;
          changed=true;
          v[t][r]&=~cutMask[pa][m];v[r][t]=v[t][r];
          v[t][s]&=~cutMask[pb][m];v[s][t]=v[t][s];
        }
      }
      if(!changed)break;
    }
    for(int r=0;r<n;r++)for(int t=0;t<r;t++)if(v[r][t])return false;
    return true;
 }
};
struct Ending{int k;u8 a[9],b[9];};
vector<Ending> endset[64][3];
long long generatedTails=0;
void tailsRec(int pm,int h,Layout&u,u64 open,int n,Ending &e){
   if(!open){endset[pm][h].push_back(e);generatedTails++;return;}
   int x=first(open);open&=open-1;
   for(u64 w=open;w;w&=w-1){
      int y=first(w);
      bool internal=y<4*n;
      if(internal){
         u.tie(x,y);
         Rules rr;
         if(!rr.run(u,n)){u.cell[x]=u.cell[y]=B;continue;}
      }
      e.a[e.k]=x;e.b[e.k]=y;e.k++;
      tailsRec(pm,h,u,open^(1ULL<<y),n,e);
      e.k--;
      if(internal)u.cell[x]=u.cell[y]=B;
   }
}
void tails(){
  int count[7][3]={};
  for(int m=0;m<64;m++)for(int h=1;h<=2;h++){
    for(int d=0;d<(h==1?4:1);d++){
       Layout u{};u.appendP(0,63);
       int n=6+(h==1);
       if(h==1)u.initrow(6,1<<d);
       u64 slots=0;
       for(int i=0;i<4*n;i++)if(u.cell[i]==B&&(i>=24||((m>>(i/4))&1)))slots|=1ULL<<i;
       for(int j=0;j<h;j++)slots|=1ULL<<(4*n+j);
       Ending e{};tailsRec(m,h,u,slots,n,e);
    }
    count[pop(m)][h]+=endset[m][h].size();
  }
  for(int k=0;k<=6;k++)cerr<<"outside-P="<<k<<": "<<count[k][1]<<","<<count[k][2]<<"\n";
  assert(generatedTails==1063);for(int a=0;a<64;a++)if(pop(a)>3)assert(endset[a][1].empty()&&endset[a][2].empty());
}
using Bag=array<vector<Layout>,64>;
Bag F[15][4],L[8][4];
bool made[8][4];
long long num_candidates=0,num_accept=0,num_cut=0,num_tails=0,num_identified=0,num_success=0,num_large=0;
long long this_raw=0,checked=0,kept=0;int maxn=14,vlimit=18;
unordered_set<string> unique_rows;
auto begin_time=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-begin_time).count();}
int vertical(const Layout&a,int n){
 int v=0;for(int x=0;x<4*n;x++)if(a.cell[x]<x&&(a.cell[x]&3)==(x&3))v++;return v;
}
void permute(Layout&dst,const Layout&u,int n,const int*perm){
 for(int i=0;i<4*n;i++){
   int a=u.cell[i];dst.cell[(i&~3)+perm[i&3]]=a>=56?a:(a&~3)+perm[a&3];
 }
}
void orderCols(Layout&u,int n){
   u64 k[4]={};int px[4]={0,1,2,3},perm[4];
   for(int i=0;i<n;i++){
      int b=0,d=0;
      for(int x=4*i;x<4*i+4;x++){b+=u.cell[x]==B;d+=u.cell[x]==O;}
      int base=d==2?0:3;
      for(int x=4*i;x<4*i+4;x++){
         int w=u.cell[x]==O?0:u.cell[x]==B?1:2;
         int key=2*(base+b)+(w==0);
         k[x&3]+=1ULL<<(key*4);
         if(w==1)k[x&3]+=1ULL<<56;
      }
   }
   sort(px,px+4,[&](int a,int b){return k[a]<k[b];});
   for(int i=0;i<4;i++)perm[px[i]]=i;
   Layout v{};permute(v,u,n,perm);u=v;
}
string name(const Layout&u,int n){
  // row signatures independent of row numbers; preserve port order exactly
  int lab[14],best=-1;
  for(int i=0;i<n;i++){
      int a=0;
      for(int j=4*i;j<4*i+4;j++){
         int x=u.cell[j];a=8*a+(x>=56?x==B?5:6:x%4);
      }
      lab[i]=a;best=max(best,a);
  }
  u8 answer[56]={255},z[56];
  for(int i=0;i<n;i++)if(lab[i]==best){
    int id[14]={},rows[14]; int used=1;
    rows[0]=i;id[i]=1;
    for(int j=0;j<n;j++){
       int r=rows[j];
       for(int a=3;a>=0;a--){
          int x=u.cell[4*r+a];
          if(x<56){
             int t=x/4;
             if(!id[t]){rows[used]=t;id[t]=++used;}
             x=4*(id[t]-1)+(x%4);
          }
          z[4*j+a]=x;
       }
    }
    assert(used==n);
    if(memcmp(answer,z,4*n)>0)memcpy(answer,z,4*n);
  }
  return string((char*)answer,4*n);
}
Bag& left(int n,int g){
  if(made[n][g])return L[n][g];
  made[n][g]=true;
  unordered_set<string> all;
  for(auto &group:F[n][g])for(auto &u:group){
     int perm[4]={0,1,2,3};
     do{
        Layout v{};permute(v,u,n,perm);
        auto word=name(v,n);
        if(all.insert(word).second){
           memcpy(v.cell,word.data(),4*n);
           v.refresh(n);L[n][g][v.pmask(n)].push_back(v);
        }
     }while(next_permutation(perm,perm+4));
  }
  return L[n][g];
}
void replay(const Layout&u,int n,int absent,int h){
   int ids[32]={};int outside=0;
   for(int i=0;i<6;i++)if(absent>>i&1){
     for(int j=0;j<4;j++)ids[4*i+j]=4*(n+outside)+j;
     outside++;
   }
   int r=6;
   if(h==1){for(int j=0;j<4;j++)ids[24+j]=4*(n+outside)+j;r++;outside++;}
   assert(n+outside==14);
   u64 w=u.blank;
   for(int j=0;j<h;j++){ids[4*r+j]=first(w);w&=w-1;}
   assert(!w);
   for(const auto& e:endset[absent][h]){
       Layout q=u;q.appendP(n,absent);if(h==1)q.initrow(13,0);
       for(int j=0;j<e.k;j++)q.tie(ids[e.a[j]],ids[e.b[j]]);
       if(h==1){
          int dots=0;for(int j=52;j<56;j++)if(q.cell[j]==B){q.cell[j]=O;dots++;}
          assert(dots==1);
       }
       if(vlimit!=18&&vertical(q,14)>vlimit)continue;
       num_tails++;
       Rules r;
       bool ok=r.run(q,14);
       if(!r.outstanding)num_identified++;
       if(ok){q.display(14);num_success++;cerr<<"HIT!"<<endl;exit(42);}
   }
}
void storeState(Layout u,int n,int g,int pm){
   this_raw++;num_candidates++;
   int s=n-pop(pm),h=s+2-2*g;
   if(h<0||s>8)return;
   if(!h&&(g<2||n<3*g-2))return;
   if(g==4&&h>0&&endset[63^pm][h].empty())return;
   if(vlimit!=18&&vertical(u,n)>vlimit)return;
   // Truly delete all uncovered pairs. Reinstate unused P rows with their dots.
   int tot=u.appendP(n,63^pm);
   Rules check;
   if(!check.run(u,tot))return;
   checked++;
   orderCols(u,n);string key=name(u,n);
   if(!unique_rows.insert(key).second)return;
   memcpy(u.cell,key.data(),4*n);u.refresh(n);
   assert(pop(u.blank)==h);
   int mask=u.pmask(n);
   kept++;num_accept++;
   if(!h){num_large++;cerr<<"OVERSIZE "<<n<<","<<g<<"\n";u.display(n);return;}
   if(g==4){num_cut++;replay(u,n,63^mask,h);return;}
   assert(g<=3);F[n][g][mask].push_back(u);
}
void step(const Layout&u,int n,int g,int pm,int split,bool two){
  u64 low=(1ULL<<(4*(split?split:n)))-1;
  if(!two){
    Rules r;bool need=true;
    for(u64 X=u.blank&low;X;X&=X-1){
      int x=first(X);u64 Y=split?u.blank&~low:X&(X-1);
      for(;Y;Y&=Y-1){
         int y=first(Y);
         if(x%4!=y%4&&x/4!=y/4){
           if(need){r.run(u,n,true);assert(!r.outstanding);need=false;}
           if(!r.sees(x,y))continue;
         }
         Layout z=u;z.tie(x,y);storeState(z,n,g,pm);
      }
    }
  }else{
    for(int i=0;i<(split?split:n);i++){
      int m=(u.blank>>(4*i))&15;
      if(pop(m)<2)continue;
      for(int j=split?split:i+1;j<n;j++){
         int b=m&(u.blank>>(4*j));
         for(int st=b;st;st&=st-1)for(int e=st&(st-1);e;e&=e-1){
            int a=first(st),c=first(e);Layout z=u;
            z.tie(4*i+a,4*j+c);z.tie(4*i+c,4*j+a);storeState(z,n,g,pm);
         }
      }
    }
  }
}
void generate(int n,int g){
   this_raw=checked=kept=0;
   if(n==1&&g==0){
      for(int a=1;a<16;a++)if(pop(a)<=2){
        Layout u{};u.initrow(0,a);storeState(u,1,0,asPair[a]);
      }
   }
   for(int two=0;two<=1;two++){
     int prev=g-1-two;
     if(prev>=0&&prev<=3)for(int mask=0;mask<64;mask++){
       int h=n-pop(mask)+2-2*g;
       if(h<0||(!h&&(g<2||n<3*g-2)))continue;
       for(auto &a:F[n][prev][mask])step(a,n,g,mask,0,two);
     }
     for(int i=1;i<=n/2;i++)for(int p=0;p<=3;p++){
       int j=n-i,t=g-p-two;
       if(t<0||t>3||(i==j&&p>t))continue;
       auto& A=left(i,p);
       for(int x=0;x<64;x++)if(!A[x].empty())for(int y=0;y<64;y++)if(!(x&y)&&!F[j][t][y].empty()){
          int pm=x|y,s=n-pop(pm),h=s+2-2*g;
          if(s>8||h<0||(!h&&(g<2||n<3*g-2)))continue;
          if(g==4&&h>0&&endset[63^pm][h].empty())continue;
          for(auto &a:A[x]){
             for(auto &b:F[j][t][y]){
                Layout u=a;u.blank|=b.blank<<(4*i);
                for(int l=0;l<4*j;l++)u.cell[4*i+l]=b.cell[l]>=56?b.cell[l]:b.cell[l]+4*i;
                step(u,n,g,pm,i,two);
             }
          }
       }
     }
   }
   if(this_raw)cerr<<n<<"."<<g<<" generated="<<this_raw<<" hereditary="<<checked<<" unique="<<kept
       <<" cuts="<<num_cut<<" tails="<<num_tails<<" identities="<<num_identified<<" oversize="<<num_large<<" time="<<elapsed()<<endl;
   decltype(unique_rows)().swap(unique_rows);
}
int main(int argc,char**argv){
 if(argc>1)maxn=atoi(argv[1]);if(argc>2)vlimit=atoi(argv[2]);
 init();tails();
 for(int n=1;n<=maxn;n++)for(int g=0;g<=5;g++){
   if((g==4&&n<10)||(g==5&&n<13))continue;
   generate(n,g);
 }
 cerr<<"DONE up to "<<maxn<<" vertical<="<<vlimit<<" candidates "<<num_candidates<<" states "<<num_accept
     <<" cuts "<<num_cut<<" endings "<<num_tails<<" identities "<<num_identified<<" complete "<<num_success<<" oversize "<<num_large<<" t "<<elapsed()<<endl;
}
