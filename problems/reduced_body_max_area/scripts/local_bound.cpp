// Interval proof of the local lemma (paper, Section "Near the extremal configuration").
// Variables (degrees): s in [0,8.1], g1 in [53,67.5], g2 in [51.9,g1].  Shows Theta(s,g1,g2;k,mu) < phi(60 deg) with (k,mu) from a finite list,
// except in a small cube around (0,60,60), where the signs of the three directional derivatives are verified.
#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <functional>
#include <array>
using std::max; using std::min;
struct I{double a,b;}; static double dn(double x){return std::nextafter(x,-INFINITY);} static double up(double x){return std::nextafter(x,INFINITY);}
static I mk(double a,double b){return {a,b};} static I C(double x){return {x,x};}
static I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};} static I operator-(I x,I y){return {dn(x.a-y.b),up(x.b-y.a)};} static I operator-(I x){return {-x.b,-x.a};}
static I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static I inv(I y){ if(y.a<=0&&y.b>=0){puts("division by zero");exit(1);} return {dn(1/y.b),up(1/y.a)};} static I operator/(I x,I y){return x*inv(y);}
static double wd(double x,int d){ double e=4e-16*(1+fabs(x)); return d>0?x+e:x-e; } // libm results are assumed accurate to 1.8 ulp or better
static I isin(I x){ if(x.a<-1.5||x.b>4.6){puts("sin range");exit(1);} double p=std::sin(x.a),q=std::sin(x.b),l=wd(min(p,q),-1),u=wd(max(p,q),1); if(x.a<=1.5707963267948968&&x.b>=1.5707963267948963)u=1; return {l,u}; }
static const I PI={3.141592653589793,3.1415926535897936};
static I icos(I x){ double p=std::cos(x.a),q=std::cos(x.b),l=wd(min(p,q),-1),u=wd(max(p,q),1); if(x.a<=0&&x.b>=0)u=1; if(x.b>=3.141592653589793){puts("cos range");exit(1);} return {l,u}; }
static I isqrt(I x){return {max(0.,wd(std::sqrt(max(0.,x.a)),-1)),wd(std::sqrt(x.b),1)};}
// value, gradient and Hessian with respect to (s,g1,g2) in radians
struct J{I v,d[3],h[3][3];};
#define FOR for(int i=0;i<3;i++)
#define FO2 for(int i=0;i<3;i++)for(int j=0;j<3;j++)
static J cst(double x){J r;r.v=C(x);FOR r.d[i]=C(0);FO2 r.h[i][j]=C(0);return r;}
static J operator+(J x,J y){J r;r.v=x.v+y.v;FOR r.d[i]=x.d[i]+y.d[i];FO2 r.h[i][j]=x.h[i][j]+y.h[i][j];return r;}
static J operator-(J x){J r;r.v=-x.v;FOR r.d[i]=-x.d[i];FO2 r.h[i][j]=-x.h[i][j];return r;} static J operator-(J x,J y){return x+(-y);}
static J operator*(J x,J y){J r;r.v=x.v*y.v;FOR r.d[i]=x.d[i]*y.v+x.v*y.d[i];FO2 r.h[i][j]=x.h[i][j]*y.v+x.v*y.h[i][j]+x.d[i]*y.d[j]+x.d[j]*y.d[i];return r;}
static J operator*(double c,J y){J r;I q=C(c);r.v=q*y.v;FOR r.d[i]=q*y.d[i];FO2 r.h[i][j]=q*y.h[i][j];return r;}
static J ch(I v,I d1,I d2,J x){J r;r.v=v;FOR r.d[i]=d1*x.d[i];FO2 r.h[i][j]=d1*x.h[i][j]+d2*(x.d[i]*x.d[j]);return r;}
static J operator/(J x,J y){I q=inv(y.v);return x*ch(q,-(q*q),C(2)*q*q*q,y);}
static J Sin(J x){I u=isin(x.v),w=icos(x.v);return ch(u,w,-u,x);} static J Cos(J x){I u=isin(x.v),w=icos(x.v);return ch(w,-u,-w,x);} static J Tan(J x){return Sin(x)/Cos(x);}
static J phi(J g){return 2*Tan(.5*g)-g;}
// R-sin R cos R is increasing with derivative 2 sin^2 R
static J Seg(J x){ I l=C(x.v.a),u=C(x.v.b); I p=l-isin(l)*icos(l),q=u-isin(u)*icos(u),s=isin(x.v); return ch(mk(p.a,q.b),C(2)*s*s,C(4)*s*icos(x.v),x);}
struct F{J A,E,R,f1,f2;double k,mu;};
// sg1, sg2: signs used for f at the ends of N; valid as |f| only if they are the true ones, returned in out->ok
static J Theta(J s,J g1,J g2,double k,double mu,F*out,int sg1,int sg2){
  J pi=cst(0);pi.v=PI; J R=.5*(pi-g1-g2-s),T1=Tan(.5*g1),T2=Tan(.5*g2),sR=Sin(R),cR=Cos(R);
  J A=(T1*(cR-Cos(R+g1))+T2*(cR-Cos(R+g2)))/(2*sR), E=(T1*(sR-Sin(R+g1))+T2*(Sin(R+g2)-sR))/Seg(R);
  J K=cst(k),M=cst(mu),ev=A+(K-A)*cR,od=M*sR-.5*(E*R*cR),fR=ev+od,fL=ev-od; J d=(A-K)*sR+M*cR-.5*(E*(cR-R*sR))-T1;
  J c1=Cos(g1),s1=Sin(g1),f1=fR*c1+d*s1,d1=T1-fR*s1+d*c1,f2=f1*Cos(s)+d1*Sin(s);
  J c2R=Cos(2*R),s2R=Sin(2*R),Y=.5*(.5*s2R-R*c2R); J In=(cst(2)-A)*(2*(R*A)+2*((K-A)*sR))-E*(M*Seg(R)-.5*(E*Y));
  J ts=Tan(.5*s),NN=2*((double(sg1)*f1+double(sg2)*f2)*ts)+phi(s)+s*ts*(cst(1)+f1*f1+d1*d1); /* 2 sqrt(q)<=1+q */
  if(out){out->A=A;out->E=E;out->R=R;out->k=k;out->mu=mu;out->f1=f1;out->f2=f2;}
  return phi(g1)+phi(g2)+T1*(f1-fR)-T2*(fL+f2)+In+NN; }
// f(y) >= tan(8.5 deg)|f'(y)| + (tan(8.5 deg)/(8.5 deg)-1)/2 on [-R,R]; the constants .15 and .0038 are rounded up
static bool gapcond(const F&q,double RR){ int n=24; for(int z=0;z<n;z++){ std::function<bool(double,double,int)> go=[&](double lo,double hi,int dep){ I y=mk(lo,hi),A=q.A.v,E=q.E.v,k=C(q.k),mu=C(q.mu); double mid=(lo+hi)/2; I ym=C(mid);
      auto f=[&](I t){return A*(C(1)-icos(t))+k*icos(t)+mu*isin(t)-C(.5)*E*t*icos(t);}; auto f1=[&](I t){return (A-k)*isin(t)+mu*icos(t)-C(.5)*E*(icos(t)-t*isin(t));};
      I d=f1(y),v=f(ym)+d*(y-ym); double ad=max(fabs(d.a),fabs(d.b)); if(v.a-.15*ad>=.0038)return true; if(dep>7)return false; return go(lo,mid,dep+1)&&go(mid,hi,dep+1); };
    if(!go(-RR+2*RR*z/n-1e-12,-RR+2*RR*(z+1)/n+1e-12,0))return false; } return true; }
static const I DEG=PI/C(180); static J var(int i,double lo,double hi){J r=cst(0);r.v=mk(lo,hi)*DEG;r.d[i]=C(1);return r;}
static J TH(const double*lo,const double*hi,double k,double mu,F*q,int a,int b){return Theta(var(0,lo[0],hi[0]),var(1,lo[1],hi[1]),var(2,lo[2],hi[2]),k,mu,q,a,b);}
static I grad(const J&c,const J&b,int i,const double*lo,const double*hi,const double*m){I r=c.d[i];for(int j=0;j<3;j++)r=r+b.h[i][j]*(mk(lo[j]-m[j],hi[j]-m[j])*DEG);return mk(max(r.a,b.d[i].a),min(r.b,b.d[i].b));}
static double PS; static const double RAD=0.6; // cube of radius RAD degrees
// plain double version, used only to choose (k,mu)
static double ThD(const double*c,double k,double mu){ const double D=M_PI/180; double s=c[0]*D,g1=c[1]*D,g2=c[2]*D,R=.5*(M_PI-g1-g2-s),T1=tan(g1/2),T2=tan(g2/2),sR=sin(R),cR=cos(R);
  double A=(T1*(cR-cos(R+g1))+T2*(cR-cos(R+g2)))/(2*sR),E=(T1*(sR-sin(R+g1))+T2*(sin(R+g2)-sR))/(R-sR*cR),ev=A+(k-A)*cR,od=mu*sR-.5*E*R*cR,fR=ev+od,fL=ev-od,d=(A-k)*sR+mu*cR-.5*E*(cR-R*sR)-T1;
  double f1=fR*cos(g1)+d*sin(g1),d1=T1-fR*sin(g1)+d*cos(g1),f2=f1*cos(s)+d1*sin(s),Y=.5*(.5*sin(2*R)-R*cos(2*R)),In=(2-A)*(2*R*A+2*(k-A)*sR)-E*(mu*(R-sR*cR)-.5*E*Y),ts=tan(s/2);
  return 2*T1-g1+2*T2-g2+T1*(f1-fR)-T2*(fL+f2)+In+2*(fabs(f1)+fabs(f2))*ts+2*ts-s+s*ts*(1+f1*f1+d1*d1); }
static const double Ks[]={.0165,.018,.02,.025,.03,.035,.04,.05,.06,.08,.1,.15,.25,.4,.6,1,1.5,2.5,4};
static long nb=0,fails=0; static double closest=-1; static int DM=24;
// |f| = max over signs, so the bound is needed for every sign pattern not excluded on the box
static bool below(const double*lo,const double*hi,const double*c,double k,double mu,double&worst){ F q; J b=TH(lo,hi,k,mu,&q,1,1); if(!gapcond(q,q.R.v.b))return false;
  for(int s1=-1;s1<=1;s1+=2)for(int s2=-1;s2<=1;s2+=2){ if(s1>0?q.f1.v.b<0:q.f1.v.a>0)continue; if(s2>0?q.f2.v.b<0:q.f2.v.a>0)continue;
    J B=TH(lo,hi,k,mu,0,s1,s2),m=TH(c,c,k,mu,0,s1,s2); I r=m.v; I w[3];FOR w[i]=mk(lo[i]-c[i],hi[i]-c[i])*DEG; FOR{I g=m.d[i];for(int j=0;j<3;j++)g=g+C(.5)*B.h[i][j]*w[j]; r=r+g*w[i];} worst=max(worst,min(r.b,B.v.b)-PS); if(min(r.b,B.v.b)>=PS)return false; } return true; }
static bool prove(const double*lo,const double*hi,int dep){
  if(lo[2]>hi[1])return true; // g2>g1
  if(hi[0]<=RAD&&lo[1]>=60-RAD&&hi[1]<=60+RAD&&lo[2]>=60-RAD&&hi[2]<=60+RAD)return true; // cube
  if(fails>8)return false; nb++; double c[3];FOR c[i]=(lo[i]+hi[i])/2;
  bool leaf=dep>6; if(leaf){ std::vector<std::array<double,3>> L; for(double k:Ks){ std::array<double,3> best={1e9,0,0}; double M=sqrt(2*(k-.0153)); for(int z=0;z<=24;z++){ double mu=-M*z/24,v=ThD(c,k,mu); if(v<best[0])best={v,k,mu}; } if(best[0]<PS)L.push_back(best); } std::sort(L.begin(),L.end());
    for(auto&e:L){double w=-1; if(below(lo,hi,c,e[1],e[2],w)){closest=max(closest,w);return true;}}
    if(dep>DM){fails++; if(L.size()){F q;J b=TH(lo,hi,L[0][1],L[0][2],&q,1,1);printf("fail s=%.3f g=%.3f,%.3f best %.5f k=%.3f mu=%.2f gapcond %d\n",c[0],c[1],c[2],L[0][0]-PS,L[0][1],L[0][2],gapcond(q,q.R.v.b));}else printf("fail s=%.3f g=%.3f,%.3f no candidate\n",c[0],c[1],c[2]); return false;} }
  int j=0;double m=0;FOR if(hi[i]-lo[i]>m){m=hi[i]-lo[i];j=i;} double h1[3]={hi[0],hi[1],hi[2]},l2[3]={lo[0],lo[1],lo[2]}; h1[j]=l2[j]=c[j]; bool r=prove(lo,h1,dep+1); return prove(l2,hi,dep+1)&&r; }
static bool cube(int sg,double k,double mu,const double*lo,const double*hi,int dep){ // part sg*(g1+g2-120)>=0, g1>=g2, of the cube
  if(sg>0?hi[1]+hi[2]<120:lo[1]+lo[2]>120)return true; if(hi[1]<lo[2])return true; if(fails>6)return false; double c[3];FOR c[i]=(lo[i]+hi[i])/2; F q; TH(lo,hi,k,mu,&q,1,1); bool ok=gapcond(q,q.R.v.b); I ds,dp,dm;
  int s1=q.f1.v.a>0?1:q.f1.v.b<0?-1:0,s2=q.f2.v.a>0?1:q.f2.v.b<0?-1:0; ok=ok&&s1&&s2; if(ok){ J B=TH(lo,hi,k,mu,0,s1,s2),m=TH(c,c,k,mu,0,s1,s2); ds=grad(m,B,0,lo,hi,c); I u=grad(m,B,1,lo,hi,c),v=grad(m,B,2,lo,hi,c); dp=u+v;dm=u-v; if(ds.b<0&&(sg>0?dp.b<0:dp.a>0)&&dm.b<0)return true; }
  if(dep>17){fails++;printf("cube fail %d s=%.2f g=%.2f,%.2f signs %d %d ds %.3f dp [%.3f,%.3f] dm %.3f gapcond %d\n",sg,lo[0],lo[1],lo[2],s1,s2,ds.b,dp.a,dp.b,dm.b,gapcond(q,q.R.v.b));return false;}
  int j=0;double m=0;FOR if(hi[i]-lo[i]>m*1.0001){m=hi[i]-lo[i];j=i;} double h1[3]={hi[0],hi[1],hi[2]},l2[3]={lo[0],lo[1],lo[2]}; h1[j]=l2[j]=c[j]; return cube(sg,k,mu,lo,h1,dep+1)&&cube(sg,k,mu,l2,hi,dep+1); }
int main(){ setvbuf(stdout,0,_IONBF,0);  I ps=phi(var(1,60,60)).v; PS=ps.a; printf("phi(60)=%.10f\n",PS); F q; double e0[3]={0,60,60}; J z=TH(e0,e0,.05,-.06,&q,1,1); printf("corner Theta-phi in [%.2e,%.2e], A=[%.15f,%.15f]\n",z.v.a-PS,z.v.b-PS,q.A.v.a,q.A.v.b);
  double cl[3]={0,60-RAD,60-RAD},ch[3]={RAD,60+RAD,60+RAD}; bool c1=cube(1,.07,-.08,cl,ch,0); fails=0; bool c2=cube(-1,.02,-.08,cl,ch,0); fails=0; printf("cube: %d %d\n",c1,c2);
  double lo[3]={0,53,51.9},hi[3]={8.1,67.5,68}; bool r=prove(lo,hi,0); printf("outside cube: %s, boxes %ld, fails %ld, closest %.2e\n",r?"PROVED":"FAILED",nb,fails,closest); return !(r&&c1&&c2); }
