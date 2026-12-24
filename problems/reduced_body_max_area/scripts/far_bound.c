/* Upper bound for J by a piecewise linear supersolution of the dynamic programme (see paper, Section "The far region").
   Coordinates: c=-cos x in [-1,1], xi. Rows c_j=-1+j e, e=2/N; nodes of row j: xi=(i-m+(j odd)/2) h, h=2e.
   usage: far_bound N k gL gH delta w L0     (angles in degrees)
   L0=0 : all configurations with largest gap g1 in [gL,gH], except those having a second gap adjacent within w to g1,
          of equal sign and of length 60+-w (w=0: no exception).
   L0>0 : only the excepted configurations which have, in addition, a third gap of length >= L0 after the second one. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define NEG (-1e9)
#define OK(v) ((v)>-1e8)
#define NC 4
static const int WC[NC]={4,6,9,18};           /* window half-widths, in units of h/2 */
static const double EY[NC]={.1,.3,1.5,60};      /* admissible second order error of the landing point, in units of h^2 */
static const double RND=1e-12;                /* allowance for rounding, added at every step */
static double mx(double a,double b){return a>b?a:b;} static double mn(double a,double b){return a<b?a:b;}
static double phi(double g){return 2*tan(g/2)-g;}
static int N,m,MT,js,jlo; static double e,h,k,*x,*s,*t;
static double XI(int j,int i){return (i-m+(j&1)*.5)*h;}
static double smin(int a,int b){return mn(s[a],s[b]);}
static double smax(int a,int b){return (x[a]<=M_PI/2&&x[b]>=M_PI/2)?1:mx(s[a],s[b]);}
/* concave defect of V on the strip between rows q and q+1, window centred at half-position */
static void defect(const double*A,const double*Bv,int q,double*def,double*lip,int w){ /* output indexed by half positions p: xi=(p/2-m)h */
  static double*a=0,*b; if(!a){a=malloc(16*MT);b=malloc(16*MT);} int P=2*MT;
  for(int r=0;r<2;r++){ const double*Z=r?Bv:A; double*o=r?b:a; int od=(q+r)&1; for(int p=0;p<P;p++){ int d=p-od; if(d<0){o[p]=NEG;continue;} if(!(d&1))o[p]=Z[d/2]; else {int i=d/2; o[p]=(i+1<MT&&OK(Z[i])&&OK(Z[i+1]))?(Z[i]+Z[i+1])/2:NEG;} } }
  for(int p=0;p<P;p++){ def[p]=0;lip[p]=0; int lo=p-w<0?0:p-w,hi=p+w>P-1?P-1:p+w; int n=0; int id[40]; double be=0; for(int r=lo;r<=hi;r++)if(OK(a[r])&&OK(b[r])){id[n++]=r;be+=b[r]-a[r];} if(!n)continue; be/=n;
    int H[40],nh=0; double U[40]; for(int r=0;r<n;r++)U[r]=mn(a[id[r]],b[id[r]]-be);
    for(int r=0;r<n;r++){ while(nh>1&&(U[H[nh-1]]-U[H[nh-2]])*(id[r]-id[H[nh-2]])>=(U[r]-U[H[nh-2]])*(id[H[nh-1]]-id[H[nh-2]]))nh--; H[nh++]=r; }
    double d=0,L=0; int z=0; for(int r=0;r<n;r++){ while(z<nh-1&&H[z+1]<r)z++; double g=U[H[z]]; if(nh>1&&r>H[z]){double sl=(U[H[z+1]]-U[H[z]])/(id[H[z+1]]-id[H[z]]); g+=sl*(id[r]-id[H[z]]); L=mx(L,fabs(sl)*2/h);} d=mx(d,mx(a[id[r]],b[id[r]]-be)-g); }
    def[p]=d;lip[p]=L; } }
int main(int ac,char**av){ const double D=M_PI/180; if(ac<8)return 1;
  N=atoi(av[1]);k=atof(av[2]); double gL=atof(av[3])*D,gH=atof(av[4])*D,del=atof(av[5])*D,wx=atof(av[6])*D,L0=atof(av[7])*D,us=172*D; int three=L0>0;
  e=2.0/N;h=2*e;m=(int)(1/h)+20;MT=2*m+4; const int mar=11; double cap=gH; const double KA=getenv("KA")?atof(getenv("KA")):.03; const int KD=getenv("KD")?atoi(getenv("KD")):16;
  x=malloc(8*(N+1));s=malloc(8*(N+1));t=malloc(8*(N+1)); for(int j=0;j<=N;j++){double c=-1+j*e;x[j]=acos(-c);s[j]=sin(x[j]);t[j]=(j&&j<N)?c/s[j]:0;}
  double*dls=malloc(8*(N+1)); /* dls[l]: gaps starting between rows l and l+1 are short if shorter than dls[l]; nondecreasing */
  js=(int)ceil((1-cos(us))/e);us=x[js];jlo=(int)floor((1-cos(gL))/e)-2; double cs=t[js]; for(int l=jlo-1;l<js;l++){dls[l]=mx(del,KD*mx(x[l+1]-x[l],x[l]-x[l-1])); if(l>=jlo)dls[l]=mx(dls[l],dls[l-1]);}
  double**VV[3],**VH[3][NC]; for(int z=0;z<3;z++){VV[z]=calloc(N+2,sizeof(double*));for(int c=0;c<NC;c++)VH[z][c]=calloc(N+2,sizeof(double*));
    if(z==2||three)for(int j=jlo;j<=js;j++){VV[z][j]=malloc(8*MT);for(int i=0;i<MT;i++)VV[z][j][i]=NEG;for(int c=0;c<NC;c++){VH[z][c][j]=malloc(8*MT);for(int i=0;i<MT;i++)VH[z][c][j][i]=NEG;}}}
#define LIM(j) (1-fabs(-1+(j)*e)+mar*h)
  const double PEN=getenv("PEN")?atof(getenv("PEN")):.04;
  double B=phi(M_PI-us)+2*k*tan((M_PI-us)/2); for(int i=0;i<MT;i++)if(fabs(XI(js,i))<=LIM(js)){VV[2][js][i]=B;for(int c=0;c<NC;c++)VH[2][c][js][i]=B; if(three)for(int z=0;z<2;z++){VV[z][js][i]=B-PEN;for(int c=0;c<NC;c++)VH[z][c][js][i]=B-PEN;}}
  double*w=malloc(8*MT),*def=malloc(16*MT),*lip=malloc(16*MT); double LMAX=0;
  for(int l=js-1;l>jlo;l--)for(int st=2;st>=(three?0:2);st--){ double*Vl=VV[st][l],*Vn=VV[st][l+1]; int skip=st==0&&x[l-1]>gH+wx+6*D; /* far beyond the second gap: value is V2-PEN */ double sl=s[l],lim=LIM(l); int i0=2,i1=MT-3; while(fabs(XI(l,i0))>lim)i0++; while(fabs(XI(l,i1))>lim)i1--; for(int i=0;i<MT;i++)w[i]=NEG;
    double dx=x[l+1]-x[l],dxl=mx(dx,x[l]-x[l-1]),sa=mn(smin(l-1,l),smin(l,l+1)),Sa=mx(smax(l-1,l),smax(l,l+1)),ca=mx(fabs(cos(x[l-1])),fabs(cos(x[l+1]))),p=1/sa,dl=dls[l];
    if(!skip)for(int q=l+1;q<=js;q++){ double g=x[q]-x[l],dq=mx(x[q]-x[q-1],q<js?x[q+1]-x[q]:0),mg=dxl+dq; if(g<dls[l-1]-mg)continue; if(g>cap+mg)break; int q1=q<js?q+1:q;
      double T=tan(g/2),Dt=t[q]-t[l],sb=mn(smin(q-1,q),smin(q,q1)),Sb=mx(smax(q-1,q),smax(q,q1)),cb=mx(fabs(cos(x[q-1])),fabs(cos(x[q1]))),r_=1/sb;
      /* bounds over the cell for the second order terms */
      double Tm=tan((g+mg)/2),T1=.5*(1+Tm*Tm),T2=Tm*T1,ph1=Tm*Tm,ph2=2*T2,DD=t[q1]-t[l-1],df=mx(Sb-sa,Sa-sb);
      double p3=p*p*p,r3=r_*r_*r_,Da=p3,Db=r3,Daa=3*ca*p3*p*p,Dbb=3*cb*r3*r_*r_;
      double zu=T1*Sa+Tm*ca,zv=T1*Sa,zuu=T2*Sa+2*T1*ca+Tm*Sa,zuv=T2*Sa+T1*ca,zvv=T2*Sa; double za=zu*p,zb=zv*r_,zaa=zuu*p*p+zu*ca*p3,zbb=zvv*r_*r_+zv*cb*r3,zab=zuv*p*r_;
      double yu=T1*df+Tm*ca,yv=T1*df+Tm*cb,yuu=T2*df+2*T1*ca+Tm*Sa,yvv=T2*df+2*T1*cb+Tm*Sb,yuv=T2*df+T1*(ca+cb); double ya=yu*p,yb=yv*r_,yaa=yuu*p*p+yu*ca*p3,ybb=yvv*r_*r_+yv*cb*r3,yab=yuv*p*r_;
      double c8=e*e/8,errY=c8*(yaa+ybb+2*yab),W=1+(ya+yb)/2; int cl=0; while(cl<NC&&(WC[cl]<2*W+2*errY/h+1+1e-9||errY>EY[cl]*h*h))cl++; if(cl==NC){fprintf(stderr,"window %f errY %f\n",W,errY/h/h);return 2;}
      double K0=c8*(ph2*(p*p+r_*r_+2*p*r_)+ph1*(ca*p3+cb*r3)+(Daa+Dbb)*k*k+DD*(2*za*za+2*zb*zb+4*za*zb)+8*DD+8*DD*(za+zb));
      double K1=c8*(4*Da*za+4*Db*zb+2*DD*(zaa+zbb)+4*(Da*zb+Db*za)+4*DD*zab+8*(Da+Db)),K2=c8*(Daa+Dbb);
      double dz=h+(za+zb)*e; double S0=K0+K1*dz+2*K2*dz*dz,S1=K1,S2=2*K2; /* |z|<=node+dz, (a+b)^2<=2a^2+2b^2 */
      double mm=.1; S0+=S1*mm/2;S2+=S1/(2*mm); /* |z|<=m/2+z^2/(2m) */
      for(int to=st;to<=(three?(st<2?st+1:2):2);to++){
        double pen=0; if(st==1&&to==2)pen=PEN*mx(0,1-(g+mg)/L0); if(st==0&&to==1)pen=PEN*mn(1,mx(0,fabs(g-M_PI/3)-wx-mg)/(10*D)+mx(0,x[l]-gH-wx-mg)/(5*D));
        const double*Vq=VH[to][cl][q]; double ph=phi(g)+S0+RND-pen;
        for(int sg=1;sg>=-1;sg-=2){ if(st==0&&to==1&&sg<0)continue; if(!three&&wx>0&&sg>0&&x[l]<=gL+wx-mg&&g>=M_PI/3-wx+mg&&g<=M_PI/3+wx-mg)continue;
          double sh=sg*T*(s[q]-sl),r=((l&1)-(q&1))*.5+sh/h; int ir=(int)floor(r); double fr=r-ir,in=-sg*T*sl+(((l&1)*.5)-m)*h-k; int p0=i0,p1=i1; if(p0+ir<0)p0=-ir; if(p1+ir+1>MT-1)p1=MT-2-ir;
          double cst=ph+Dt*k*k,De=Dt-S2; const double*Z=Vq+ir; for(int i=p0;i<=p1;i++){double z=in+i*h; double v=cst-De*z*z+(1-fr)*Z[i]+fr*Z[i+1]; w[i]=v>w[i]?v:w[i];} } } }
    /* terminal gap [al,be], be in [us,pi] */
    if(st&&us-x[l]<=cap+2*dxl){ int S=64; double a1=x[l-1],a2=x[l+1]; for(int z=0;z<S;z++){ double b1=us+(M_PI-us)*z/S,b2=us+(M_PI-us)*(z+1)/S,g1=mx(0,b1-a2),g2=b2-a1; if(g1>cap)break; if(g2>cap)g2=cap; double pt=st==1?PEN*mx(0,1-g2/L0):0;
        double T1=tan(g1/2),T2=tan(g2/2),r=1+cos(b1),tail=2*k*mx(0,(cos(g1)+cos(a1))/sa),sg1=mn(sin(g1),sin(g2)),sg2=(g1<M_PI/2&&g2>M_PI/2)?1:mx(sin(g1),sin(g2)),d1=sin(b2)-Sa,d2=sin(b1)-sa;
        double lo0=mn(mn(T1*d1,T2*d1),mn(T1*d2,T2*d2)),hi0=mx(mx(T1*d1,T2*d1),mx(T1*d2,T2*d2));
        for(int sg=1;sg>=-1;sg-=2){ if(!three&&wx>0&&sg<0&&b1>=M_PI-wx-1e-9&&g1>=M_PI/3-wx&&g2<=M_PI/3+wx)continue;
          double base=phi(g2)+phi(M_PI-b1)+tail+(sg>0?-2*k*T1*sg1/Sa:2*k*T2*sg2/sa)+RND-pt,lo=(sg>0?lo0:-hi0)-h,hi=(sg>0?hi0:-lo0)+h;
          for(int i=i0;i<=i1;i++){ double X=XI(l,i); if(X+hi<-r||X+lo>r)continue; double y1=X-h-(sg>0?T2*Sa:-T1*sa),y2=X+h-(sg>0?T1*sa:-T2*Sa),mi=y1>0?y1:(y2<0?-y2:0),v=base-mi*mi*mx(0,cs-t[l+1]); if(v>w[i])w[i]=v; } } } }
    /* arcs and gaps shorter than delta */
    double tau=tan(dl/2),si=smin(l,l+1),Si=smax(l,l+1),is3=1/(si*si*si),im3=1/(Si*Si*Si),is2=1/(si*si),th=tau*mx(fabs(t[l]),fabs(t[l+1])); if(th>1)return 3; int o=l&1;
#define F1(lo,hi) ({double z_=(lo)>0?(lo):((hi)<0?-(hi):0),p_=k*k-z_*z_; e*(p_>0?p_*is3:p_*im3)+RND;})
#define F2(lo,hi) (e*2*tau*mx(fabs(lo),fabs(hi))*is2)
    for(int i=i0;i<=i1;i++){ double X=XI(l,i)-k,vm=Vn[i-1+o],vp=Vn[i+o],r=w[i],fc=F1(X-h/2,X+h/2); if(OK(vm))r=mx(r,vm+mx(fc,F1(X-h,X))); if(OK(vp))r=mx(r,vp+mx(fc,F1(X,X+h)));
      if(OK(vm)&&OK(vp))r=mx(r,(vm+vp)/2+th*fabs(vp-vm)/2+fc+F2(X-h/2,X+h/2)); Vl[i]=OK(r)?r:NEG; if(skip)Vl[i]=VV[2][l][i]-PEN; }
    int bad=!skip; for(int pass=0;bad&&pass<400;pass++){ bad=0; for(int i=i0;i<i1;i++){ double v=Vn[i+o],a=Vl[i],b=Vl[i+1]; if(!OK(v)||!OK(a)||!OK(b))continue; double X=XI(l,i)-k,A=v+F1(X,X+h)+F2(X,X+h); if((a+b)/2-th*fabs(a-b)/2>=A)continue; bad=1;
        /* raise the smaller, then both */ double hi=mx(a,b),lo=mn(a,b),nl=(A-hi*(1-th)/2)*2/(1+th); if(nl<=hi)lo=nl; else lo=hi=A; if(a<b){Vl[i]=lo+RND;Vl[i+1]=mx(b,hi)+RND;}else{Vl[i+1]=lo+RND;Vl[i]=mx(a,hi)+RND;} } }
    if(bad){fprintf(stderr,"no convergence\n");return 4;}
    /* the restrictions of the run L0>0 are relaxed: they may be violated at the price PEN (only raises values) */
    if(st<2)for(int i=i0;i<=i1;i++)Vl[i]=mx(Vl[i],VV[2][l][i]-PEN);
    /* outside the cone |xi|<=1-|c| the values are irrelevant; raising them there is always admissible and removes a spurious jump */
    { double L=1-fabs(-1+l*e)+1e-12; int a=-1,b=-1; for(int i=0;i<MT;i++)if(fabs(XI(l,i))<=L&&OK(Vl[i])){if(a<0)a=i;b=i;} if(a>=0){for(int i=i0;i<a;i++)Vl[i]=mx(Vl[i],Vl[a]);for(int i=b+1;i<=i1;i++)Vl[i]=mx(Vl[i],Vl[b]);} }
    /* inflated copies for use as targets: strip (l,l+1) corrects rows l and l+1. */
    double Lm=0; for(int c=0;c<NC;c++){ defect(Vl,Vn,l,def,lip,WC[c]); { double ey=EY[c]*h*h,ka=KA*h/2; int P=2*MT; for(int p=0;p<P;p++)def[p]+=ey*lip[p]; /* spread the correction: Lipschitz envelope of slope KA, keeps the recursion stable */
      for(int p=1;p<P;p++)def[p]=mx(def[p],def[p-1]-ka); for(int p=P-2;p>=0;p--)def[p]=mx(def[p],def[p+1]-ka); } for(int r=0;r<2;r++){ double*O=VH[st][c][l+r],*Z=r?Vn:Vl; int od=(l+r)&1; for(int i=0;i<MT;i++)if(OK(Z[i])){ int P=2*i+od; double d=def[P]; if(P>0)d=mx(d,def[P-1]);if(P+1<2*MT)d=mx(d,def[P+1]); if(Z[i]+d>O[i])O[i]=Z[i]+d; } } for(int P=0;P<2*MT;P++)Lm=mx(Lm,lip[P]); }
    LMAX=mx(LMAX,Lm); if(getenv("DBG")&&l%(N/100)==0){double M=NEG,Q=0;int I=0;for(int i=0;i<MT;i++){if(OK(Vl[i])&&VH[st][0][l][i]-Vl[i]>Q){Q=VH[st][0][l][i]-Vl[i];I=i;}M=mx(M,Vl[i]);}fprintf(stderr,"x=%.1f max %.4g defmax %.3g at xi=%.3f (lim %.3f) lip %.3g\n",x[l]/D,M,Q,XI(l,I),1-fabs(-1+l*e),Lm);}
  }
  if(getenv("DUMP")){FILE*f=fopen(getenv("DUMP"),"wb");double H[9]={N,k,jlo,js,m,MT,gH,wx,gL};fwrite(H,8,9,f);fwrite(dls,8,N+1,f);for(int j=jlo+1;j<=js;j++)fwrite(VV[2][j],8,MT,f);fclose(f);} /* for check_supersolution.py */
  double worst=NEG,wg=0; int st=three?0:2; for(int l=jlo+1;x[l]<gH;l++){ if(x[l+1]<=gL)continue; double g1=mx(x[l],gL),g2=mn(x[l+1],gH),v=NEG; for(int r=0;r<2;r++)for(int i=0;i<MT;i++){double q=XI(l+r,i),c=-1+(l+r)*e; if(fabs(q-(1+c))<=h)v=mx(v,VV[st][l+r][i]);} v+=phi(g2)-2*k*tan(g1/2); if(v>worst){worst=v;wg=g1;} }
  printf("%s N=%d k=%.3f g1=[%.2f,%.2f] delta=%.2f w=%.0f L0=%.0f bound=%.6f at %.2f (lip %.1f)\n",worst<0.1075?"OK  ":"FAIL",N,k,gL/D,gH/D,del/D,wx/D,L0/D,worst,wg/D,LMAX); return worst<0.1075?0:5; }
