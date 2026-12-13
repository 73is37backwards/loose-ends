#include <bits/stdc++.h>
using namespace std;
using B=uint64_t;
struct G {
 uint8_t m=0,g=0,v=0;uint8_t a[56]={}; // value=1+mate_index
 int deg(int i)const{return (a[4*i]>0)+(a[4*i+1]>0)+(a[4*i+2]>0)+(a[4*i+3]>0);}
 int mask(int i)const{return (a[4*i]>0)+2*(a[4*i+1]>0)+4*(a[4*i+2]>0)+8*(a[4*i+3]>0);}
 int mate(int x)const{return int(a[x])-1;}
 void link(int x,int y){a[x]=y+1;a[y]=x+1;v+=(x%4==y%4);}
 void append(const G&z){for(int i=0;i<4*z.m;i++)a[4*m+i]=z.a[i]?z.a[i]+4*m:0;m+=z.m;g+=z.g;v+=z.v;}
 void print(ostream&os)const{os<<"[";for(int i=0;i<m;i++){os<<(i?",[":"[");for(int x=4*i;x<4*i+4;x++)os<<(x%4?",":"")<<(a[x]?min(x+1,int(a[x])):0);os<<"]";}os<<"]\n";}
};
string canon(const G& q){
 int minmask=16,n=q.m;
 for(int i=0;i<n;i++)minmask=min(minmask,q.mask(i));
 uint8_t best[56]={255},p[56],id[16],inv[16];
 for(int root=0;root<n;root++)if(q.mask(root)==minmask){
    fill_n(id,16,255);int u=1;
    id[root]=0;inv[0]=root;
    for(int r=0;r<n;r++){
        int i=inv[r]*4;
        for(int j=0;j<4;j++){
          int t=q.mate(i+j);
          if(t<0){p[4*r+j]=0;continue;}
          int b=t>>2;
          if(id[b]==255){id[b]=u;inv[u++]=b;}
          p[4*r+j]=4*id[b]+(t&3)+1;
        }
    }
    if(memcmp(p,best,n*4)<0)memcpy(best,p,n*4);
 }
 return string((char*)best,4*n);
}
struct Known{
 int f[550];
 int rt(int i){while(i!=f[i]){f[i]=f[f[i]];i=f[i];}return i;}
 void un(int a,int b){a=rt(a);b=rt(b); if(a!=b)f[max(a,b)]=min(a,b);}
 static int tab[56][56];
 static void prep(){
   int h=0;
   for(int i=0;i<14;i++)for(int j=0;j<i;j++)for(int a=0;a<4;a++)for(int b=0;b<a;b++){
      h++;tab[4*i+a][4*j+b]=tab[4*i+b][4*j+a]=tab[4*j+a][4*i+b]=tab[4*j+b][4*i+a]=h;
   }
 }
 Known(const G& q){
   int m=q.m;
   iota(f,f+1+3*m*(m-1),0);
   for(int i=0;i<4*m;i++)if(int y=q.mate(i);y>i){
      un(0,tab[i][y]);
      for(int z=0;z<4*m;z++)un(tab[i][z],tab[y][z]);
   }
 }
 bool known(int x,int y){return rt(tab[x][y])==0;}
 bool complete(int n){for(int i=1;i<=3*n*(n-1);i++)if(rt(i))return false;return true;}
 bool feasible(G const&q,int *ms){
    uint8_t hit[550]={};
    for(int i=0;i<q.m;i++)if(__builtin_popcount(ms[i])<3){
       for(int x=4*i;x<4*i+4;x++)if(!q.a[x])
         for(int y=0;y<4*q.m;y++)hit[rt(tab[x][y])]=1;
    }
    for(int i=1;i<=3*q.m*(q.m-1);i++)if(f[i]==i&&!hit[i])return false;
    return true;
 }
};
int Known::tab[56][56]={};
void recolor(G& q,int *p){
 uint8_t u[56];
 for(int i=0;i<4*q.m;i++){
    int t=q.mate(i);
    u[(i&~3)+p[i&3]]=t<0?0:1+(t&~3)+p[t&3];
 }
 memcpy(q.a,u,4*q.m);
}
void colororder(G &q){
 int names[]={0,1,2,3},idx[4]; uint64_t profile[4]={};
 int dg[14]; for(int i=0;i<q.m;i++)dg[i]=q.deg(i);
 for(int i=0;i<4*q.m;i++)if(int y=q.mate(i);y>=0){
    int f=dg[i/4]*3+dg[y/4]-4;
    profile[i%4]+=1ULL<<(4*min(8,f)); // bounded nonnegative index for connected graph
 }
 sort(names,names+4,[&](int a,int b){return profile[a]>profile[b];});
 for(int j=0;j<4;j++)idx[names[j]]=j;recolor(q,idx);
}

struct State {
  G q;
  B permit = 0;
  vector<B> holes;
  B image = 0; // feasible P masks
};
struct Bank{
 unordered_set<string> seen;
 vector<State> a;
 long long proposed=0,raw=0,admitted=0,nH=0,nTypes=0;
 int maxH=0,maxTypes=0;
};
Bank D[15][6];
int cap[9]={0,1,2,3,5,6,7,9,10};
int mxV=0,mxN=10,maxobjects=2000000; bool prun=true;
long long Nobjects=0;
int code[16];
vector<G> finalgraphs[15][6];
auto t0=chrono::steady_clock::now();
bool goodS(const G&q,int *d,int S){
  if(S<2)return true;
  int assign[16]={},r[9]={};int w=0;
  for(int i=0;i<q.m;i++)if(d[i]==3){assign[i]=1<<w;r[w++]=i;}
  int e[256]={},sum=0;int b[8]={};
  for(int h=0;h<S;h++){
    int i=r[h];
    for(int x=4*i;x<4*i+4;x++)if(q.a[x]&&q.mate(x)>x){
      int t=q.mate(x)>>2; if(!assign[t])continue;
      int mask=assign[i]|assign[t];e[mask]++;sum++;
    }
  }
  if(sum>cap[S])return false;
  if(sum<2)return true;
  for(int l=1;l<1<<S;l<<=1)for(int z=0;z<1<<S;z++)if(z&l)e[z]+=e[z^l];
  for(int z=1;z<1<<S;z++)if(e[z]>cap[__builtin_popcount(z)])return false;
  return true;
}
bool dosat(const G&q,int *masks,Known& K){
 for(int i=0;i<q.m;i++)if(__builtin_popcount(masks[i])<2)return false;
 int seen=0;
 for(int i=0;i<q.m;i++)if(__builtin_popcount(masks[i])==2){
    if(seen&(1<<masks[i]))return false;
    seen|=1<<masks[i];
 }
 return K.complete(q.m);
}
constexpr B LOW=(1ULL<<56)-1;
constexpr int DOTS[6]={3,5,9,6,10,12};
struct Tail { int n,d; uint8_t from[8],to[8]; };
vector<Tail> tails[64][3];
using Bits=bitset<473>;
Bits allPP,freePP[24],pairPP[24][24],enoughPP[5];
long long tailgroups=0,tailattempts=0,tailtests=0,identified=0,complete=0,oversized=0;
long long tails_by_type[2][15]={},attempts_by_type[2][15]={};int totalfull[13]={};
void init_pp(){
  ifstream f("ppcodes.txt");int k,i=0;
  while(f>>k){
    assert(i<473);allPP.set(i);
    for(int j=0;j<=k;j++)enoughPP[j].set(i);
    int matched=0;
    for(int j=0;j<k;j++){
      int x,y;f>>x>>y;pairPP[x][y].set(i);pairPP[y][x].set(i);
      matched|=(1<<x)|(1<<y);
    }
    for(int x=0;x<24;x++)if(!(matched>>x&1))freePP[x].set(i);
    i++;
  }
  assert(i==473);
  ifstream t("tails.txt");int U,h,d; i=0;
  while(t>>U>>h>>d>>k){
    assert(k<=8);Tail T;T.n=k;T.d=d;
    for(int j=0;j<k;j++){
       int x,y;t>>x>>y;T.from[j]=x;T.to[j]=y;
    }
    tails[U][h].push_back(T);i++;
  }
  assert(i==1063);
}
bool pp_ok(const G&q,B hole,int s,int mark){
   int ids[14]; int eSS=0;
   for(int i=0;i<q.m;i++){
     int dots=15^(q.mask(i)|int((hole>>(4*i))&15));
     ids[i]=(__builtin_popcount(dots)==2)?code[dots]:-1;
   }
   Bits p=allPP;
   for(int x=0;x<4*q.m;x++){
     int y=q.mate(x);if(y<=x)continue;
     int a=ids[x/4],b=ids[y/4];
     if(a<0&&b<0){eSS++;continue;}
     if(a>=0&&b>=0)p&=pairPP[a*4+(x&3)][b*4+(y&3)];
     else if(a>=0)p&=freePP[a*4+(x&3)];
     else p&=freePP[b*4+(y&3)];
   }
   if(eSS>10)return false;
   if(eSS>6)p&=enoughPP[eSS-6];
   return p.any();
}
void audit_full(const G&w){
   int ns=0,ps=0,vert=0;
   for(int i=0;i<14;i++){
       int mask=15^w.mask(i);
       assert(__builtin_popcount(mask)<=2&&mask);
       if(__builtin_popcount(mask)==2)ps|=1<<code[mask];else ns++;
   }
   assert(ps==63&&ns==8);
}
void finish(const G&q,B encoded){
   B H=encoded&LOW;int u=63^(encoded>>56),h=__builtin_popcountll(H);
   assert(h>=1&&h<=2&&q.g==4);
   if(tails[u][h].empty())return;
   tailgroups++;tails_by_type[h-1][q.m]++;
   int ids[30]={};int rows=q.m;
   for(int i=0;i<6;i++)if(u>>i&1){
     for(int j=0;j<4;j++)ids[4*i+j]=4*rows+j;
     rows++;
   }
   if(h==1){for(int j=0;j<4;j++)ids[24+j]=4*rows+j;rows++;}
   assert(rows==14);
   ids[28]=__builtin_ctzll(H);if(h==2)ids[29]=__builtin_ctzll(H&(H-1));
   for(const auto&T:tails[u][h]){
     tailattempts++;attempts_by_type[h-1][q.m]++;
     G W=q;W.m=14;
     int X[8],Y[8];
     for(int k=0;k<T.n;k++){
        int x=ids[T.from[k]],y=ids[T.to[k]];
        assert(!W.a[x]&&!W.a[y]&&x!=y);
        W.link(x,y);X[k]=x;Y[k]=y;
     }
     if(W.v>mxV)continue;
     if(!pp_ok(W,0,8,63))continue;
     tailtests++;
     audit_full(W);
     G base=q;base.m=14;
     Known K(base);
     int pending=(1<<T.n)-1;
     while(pending){
        int old=pending;
        for(int k=0;k<T.n;k++)if(pending>>k&1){
           int x=X[k],y=Y[k];
           if(!K.known(x,y)&&W.mate((x&~3)+(y&3))!=(y&~3)+(x&3))continue;
           K.un(0,Known::tab[x][y]);
           for(int z=0;z<56;z++)K.un(Known::tab[x][z],Known::tab[y][z]);
           pending^=1<<k;
        }
        if(pending==old)break;
     }
     if(pending)continue;
     identified++;
     if(!K.complete(14))continue;
     complete++;cerr<<"COMPLETE FROM TAIL"<<endl;W.print(cout);cout.flush();exit(9);
   }
}
struct Hitting{
  int n,masks[14],sig[14],ord[16],k=0,qty=0;
  B C[600];State st;
  bool full=false;
  void search(int pos,int s,int mark,B allowed){
    if(s>8)return;
    for(int i=0;i<qty;i++)if(!(C[i]&allowed))return;
    if(pos==k){
        if(!allowed){full=true;return;}
        if(!pp_ok(st.q,allowed,s,mark))return;
        if(st.q.g==4&&tails[63^mark][__builtin_popcountll(allowed)].empty())return;
        st.permit|=allowed;
        st.holes.push_back(allowed|(B(mark)<<56));
        st.image|=1ULL<<mark;
        return;
    }
    int r=ord[pos],unused=(15^masks[r]);int sh=4*r;
    B nxt=allowed&~(15ULL<<sh);
    for(int ab=unused;ab;ab=(ab-1)&unused)if(__builtin_popcount(ab)==2 && !(mark&(1<<code[ab]))){
      search(pos+1,s,mark|(1<<code[ab]),nxt|(B(unused^ab)<<sh));
    }
    if(s<8)for(int ab=unused;ab;ab&=ab-1){
      int dot=ab&-ab;
      search(pos+1,s+1,mark,nxt|(B(unused^dot)<<sh));
    }
  }
  bool permit(const G&q,Known &K){
    n=q.m;
    
    B possible=0;
    int s=0;
    for(int i=0;i<n;i++){
      masks[i]=q.mask(i);
      if(__builtin_popcount(masks[i])<3){
        ord[k++]=i; possible|=B(15^masks[i])<<(4*i);
      }else s++;
    }
    B C0[550]={};
    for(B p=possible;p;p&=p-1){
      int x=__builtin_ctzll(p);
      for(int y=0;y<4*n;y++){int h=K.rt(K.tab[x][y]);if(h)C0[h]|=(1ULL<<x);}
    }
    for(int i=1;i<=3*n*(n-1);i++)if(K.f[i]==i){
       if(!C0[i])return false;
       C[qty++]=C0[i];
    }
    if(q.v)for(int a=0;a<4;a++)for(int b=0;b<a;b++){
      for(int r=0;r<n;r++)for(int l=0;l<=1;l++){
        int col=l?a:b,other=(a+b)-col;
        if(q.a[4*r+col])continue;
        int target=q.mate(4*r+other);
        if(target<0 || (target&3)!=other)continue;
        int h=r,orig=4*r+col;
        while(true){
            target=q.mate(4*h+other);
            if(target<0){
               int end=4*h+other;
               if(orig<end){B clause=((1ULL<<orig)|(1ULL<<end))&possible;
                 if(!clause)return false;C[qty++]=clause;
               }
               break;
            }
            if((target&3)!=other)break;
            h=target/4;swap(col,other);
        }
      }
    }
    for(int i=0;i<k;i++)sig[ord[i]]=0;
    for(int h=0;h<qty;h++)for(int i=0;i<k;i++)if((C[h]>>(4*ord[i]))&15)sig[ord[i]]+=1;
    sort(ord,ord+k,[&](int a,int b){return sig[a]>sig[b];});
    st.q=q;search(0,s,0,possible);return full||st.permit;
  }
};
void consider(G q){
 int n=q.m,g=q.g;
 if(q.v>mxV || g>5 || (g==5&&n<13) || (g==4&&n<10))return;
 auto &db=D[n][g];db.proposed++;
 int masks[16],d[16],s=0,poss=0,count=0;
 for(int i=0;i<n;i++){
   d[i]=__builtin_popcount(masks[i]=q.mask(i));
   if(d[i]>3)return;
   if(d[i]==3)s++;
   if(d[i]==2)poss|=1<<masks[i],count++;
 }
 if(s+count-__builtin_popcount(poss)>8)return;
 if(!goodS(q,d,s))return;
 colororder(q);
 db.raw++;
 string c=canon(q);
 if(db.seen.size()>4000000&&g>=4)db.seen.clear();
 auto [it,ok]=db.seen.insert(c);
 if(!ok)return;
 G z=q;memcpy(z.a,&(*it)[0],4*n);
 for(int i=0;i<n;i++)masks[i]=z.mask(i);
 Known K(z);
 Hitting R; if(prun&&!R.permit(z,K))return;
 db.admitted++;
 if(dosat(z,masks,K)){
   finalgraphs[n][g].push_back(z);
   if(n==14&&g==5){
      cerr<<"HIT!"<<endl;z.print(cout);cout.flush();exit(0);
   }
 }
 if(R.full&&g>=2&&n>=3*g-2){
    oversized++;cerr<<"OVERSIZE "<<n<<" "<<g<<"\n";z.print(cout);cout.flush();
 }
 if(g==4){for(B h:R.st.holes)finish(z,h);}
 if(g<=3 && R.st.permit){
      db.nH+=R.st.holes.size();db.maxH=max(db.maxH,int(R.st.holes.size()));
      db.nTypes+=__builtin_popcountll(R.st.image);db.maxTypes=max(db.maxTypes,__builtin_popcountll(R.st.image));
      db.a.push_back(move(R.st));
    }
 if(++Nobjects>maxobjects){cerr<<"object limit at "<<n<<" "<<g<<"\n";exit(2);}
}

B paired[64];
bool query(const G&q,int x,int y,int split){
 if(x%4==y%4)return true;
 int buf[550],n=0,h=0;static int seen[550],tic=0;
 if(tic==2147483647){memset(seen,0,sizeof(seen));tic=0;}
 tic++;
 auto add=[&](int a,int b)->bool{
     if(a%4==b%4)return true;int id=Known::tab[a][b];
     if(seen[id]!=tic){seen[id]=tic;buf[n++]=(a<<6)|b;}return false;
 };
 add(x,y);
 while(h<n){
   int v=buf[h++],a=v>>6,b=v&63;
   for(int f=0;f<2;f++){
      int c=q.mate(a),d=q.mate(b);
      if(c>=0&&add(c,b))return true;
      if(d>=0&&add(a,d))return true;
      a=(a&~3)+(v&3);b=(b&~3)+((v>>6)&3);
   }
 }
 return false;
}
void inner(const State &R,bool two){
 const G&q=R.q;
 int n=q.m;
 if(two){
   B tried[56]={};
   for(B encoded:R.holes){
      B h=encoded&LOW;
      for(int i=0;i<n;i++)if(__builtin_popcount((h>>(4*i))&15)>=2)
       for(int j=0;j<i;j++){
        int f=((h>>(4*i))&(h>>(4*j)))&15;
        if(__builtin_popcount(f)<2)continue;
        for(int a=0;a<4;a++)if(f>>a&1)for(int b=0;b<a;b++)if(f>>b&1){
          int x=4*i+a,y=4*j+b;
          if(tried[x]>>y&1)continue;tried[x]|=1ULL<<y;
          G z=q;z.g+=2;z.link(x,y);z.link(4*i+b,4*j+a);consider(z);
        }
       }
   }
 }else{
    Known T(q);B tried[56]={};
    for(B encoded:R.holes){
       B h=encoded&LOW;
       for(;h;h&=h-1){
         int x=__builtin_ctzll(h);
         for(B k=(h&(h-1))&~tried[x];k;k&=k-1){
            int y=__builtin_ctzll(k);tried[x]|=1ULL<<y;
            if(x%4==y%4&&q.v>=mxV)continue;
            if(T.known(x,y)){G z=q;z.g++;z.link(x,y);consider(z);}
         }
       }
    }
 }
}
void join(const State&A,const State&B0,bool two){
 if(!A.permit||!B0.permit||A.q.v+B0.q.v>mxV)return;
 int n=A.q.m+B0.q.m,g=A.q.g+B0.q.g+int(two);
 if(g==5&&n<13)return;
 // Allows side assignments with disjoint P rows and <=8 singleton rows.
 bool have=false;
 for(B v=A.image;v&&!have;v&=v-1){
   int mark=__builtin_ctzll(v);
   for(B u=B0.image&paired[mark];u;u&=u-1)
     if(n-__builtin_popcount(mark|__builtin_ctzll(u))<=8){have=true;break;}
 }
 if(!have)return;
 G q=A.q;q.append(B0.q);
 B eligible[56]={};
 for(B k:A.holes)for(B l:B0.holes){
    int a=k>>56,b=l>>56;if((a&b)||n-__builtin_popcount(a|b)>8)continue;
    B h=k&LOW,j=(l&LOW)<<(4*A.q.m);
    if(two){
      for(int i=0;i<A.q.m;i++)if(__builtin_popcount((h>>(4*i))&15)>=2)
       for(int r=A.q.m;r<n;r++){
        int f=((h>>(4*i))&(j>>(4*r)))&15;
        if(__builtin_popcount(f)<2)continue;
        for(int a=0;a<4;a++)if(f>>a&1)for(int b=0;b<a;b++)if(f>>b&1){
           int x=4*i+a,y=4*r+b;
           if(eligible[x]>>y&1)continue;eligible[x]|=1ULL<<y;
           G z=q;z.g++;z.link(x,y);z.link(4*i+b,4*r+a);consider(z);
        }
       }
    }else{
      for(B v=h;v;v&=v-1)eligible[__builtin_ctzll(v)]|=j;
    }
 }
 if(!two){
    for(B v=A.permit;v;v&=v-1){
      int x=__builtin_ctzll(v);
      for(B u=eligible[x];u;u&=u-1){
        int y=__builtin_ctzll(u);
        if(x%4==y%4&&q.v>=mxV)continue;
        if(query(q,x,y,A.q.m)){
           G z=q;z.link(x,y);consider(z);
        }
      }
    }
 }
}
vector<State> rotated[15][6];
vector<State>&orientations(int n,int g){
 auto&ans=rotated[n][g];if(!ans.empty())return ans;
 unordered_set<string> seen;
 for(const State&R:D[n][g].a){
    int p[4]={0,1,2,3};
    do{
       G r=R.q;recolor(r,p);string c=canon(r);
       if(seen.insert(c).second){
          Known K(r);Hitting H;H.permit(r,K);ans.push_back(move(H.st));
       }
    }while(next_permutation(p,p+4));
 }
 return ans;
}
int main(int argc,char**argv){
 if(argc>1)mxV=atoi(argv[1]);if(argc>2)mxN=atoi(argv[2]);if(argc>3)maxobjects=atoll(argv[3]);
 Known::prep();
 for(int i=0;i<6;i++)code[DOTS[i]]=i;init_pp();
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(!(i&j))paired[i]|=1ULL<<j;
 G init;init.m=1;consider(init);
 for(int n=1;n<=mxN;n++)for(int g=0;g<=5;g++){
   if((g==5&&n<13)||(g==4&&n<10))continue;
   if(g>=1)for(const auto&q:D[n][g-1].a)inner(q,false);
   if(g>=2)for(const auto&q:D[n][g-2].a)inner(q,true);
   for(int i=1;i<=n/2;i++)for(int t=0;t<=g;t++)for(int two=0;two<=1;two++){
      int j=n-i,h=g-t-two;if(h<0||h>3||t>3||(i==j&&t>h))continue;
      auto &A=orientations(i,t),&B0=D[j][h].a;
      for(const auto&b:B0)for(const auto&a:A)join(a,b,two);
   }
   auto& d=D[n][g];
   if(d.seen.size()||d.proposed)cerr<<n<<"."<<g<<" prop="<<d.proposed<<" raw="<<d.raw<<" uniq="<<d.seen.size()<<" kept="<<d.admitted<<" full="<<finalgraphs[n][g].size()<<" holes="<<d.nH<<"/"<<d.maxH<<" imgs="<<d.nTypes<<"/"<<d.maxTypes<<" tail="<<tailgroups<<"/"<<tailattempts<<"/"<<tailtests<<" resolved="<<identified<<" oversized="<<oversized<<" t="<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<"\n";
   decltype(d.seen)().swap(d.seen);
 }
 cerr<<"DONE objects "<<Nobjects<<" groups "<<tailgroups<<" attempts "<<tailattempts<<" PPpass "<<tailtests<<" resolved "<<identified<<" complete "<<complete<<" oversized "<<oversized<<endl;
 for(int h=0;h<2;h++)for(int n=0;n<15;n++)if(tails_by_type[h][n])
   cerr<<"tails "<<h+1<<" n "<<n<<" groups "<<tails_by_type[h][n]<<" attempts "<<attempts_by_type[h][n]<<endl;
}
