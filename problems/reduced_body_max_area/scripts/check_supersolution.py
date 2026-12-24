"""Independent sampling test of the value function dumped by far_bound.c (DUMP=file).
At random points of the feasible cone it checks, without any discretisation, that
  V(a,xi) >= payoff(gap [a,b]) + V(b,xi_out)      (long gaps ending before us, both signs),
  V(a,xi) >= payoff(gap [a,b]) + phi(pi-b)+tail    (terminal gaps),
  V(a,xi) >= payoff(arc)       + V(b,xi+int rho)   (arcs of constant density rho),
A deliberately lowered V (argument "bad") must be rejected."""
import sys, numpy as np
f=np.fromfile(sys.argv[1]); bad=len(sys.argv)>2; rng=np.random.default_rng(1)
N,k,jlo,js,m,MT,gH,wx,gL=f[:9]; N,jlo,js,m,MT=map(int,(N,jlo,js,m,MT)); dls=f[9:10+N]; V=f[10+N:].reshape(js-jlo,MT); e=2/N; h=2*e
if bad: V=V.copy(); V-= .02*np.linspace(1,0,V.shape[0])[:,None]
X=lambda j: np.arccos(1-j*e); us=X(js); phi=lambda g:2*np.tan(g/2)-g
def val(c,xi):
    """piecewise linear interpolation on the staggered triangulation"""
    j=np.clip(np.floor((c+1)/e).astype(int),jlo+1,js-1); t=(c+1)/e-j
    p=xi/h+m-(j&1)*.5; q=xi/h+m-((j+1)&1)*.5          # node coordinates in rows j, j+1
    # apex in row j: |p-i|<=t/2, else base in row j
    i=np.rint(p).astype(int); up=np.abs(p-i)<=t/2
    row=lambda jj,ii: V[jj-jlo-1,ii]
    s=np.clip(np.where(t>0,(p-i)/np.where(t>0,t,1),0),-.5,.5)           # in [-1/2,1/2]: position on the base of row j+1
    y=(i+(j&1)*.5+s)-((j+1)&1)*.5; l=np.floor(y+1e-12).astype(int); fr=y-l
    A=(1-t)*row(j,i)+t*((1-fr)*row(j+1,l)+fr*row(j+1,l+1))
    i2=np.rint(q).astype(int); r=1-t; s2=np.clip(np.where(r>0,(q-i2)/np.where(r>0,r,1),0),-.5,.5); y2=(i2+((j+1)&1)*.5+s2)-(j&1)*.5; l2=np.floor(y2+1e-12).astype(int); fr2=y2-l2
    B=t*row(j+1,i2)+(1-t)*((1-fr2)*row(j,l2)+fr2*row(j,l2+1))
    return np.where(up,A,B)
n=4_000_000; worst={}
c0=-1+(jlo+3)*e; c=rng.uniform(c0,-1+js*e-1e-6,n); a=np.arccos(-c); L=1-np.abs(c); xi=rng.uniform(-1,1,n)*L; Va=val(c,xi)
cot=lambda x:np.cos(x)/np.sin(x)
def gaps(b,sg):
    g=b-a; T=np.tan(g/2); xin=xi-sg*T*np.sin(a); out=xin+sg*T*np.sin(b); pay=phi(g)+(cot(a)-cot(b))*(k*k-(xin-k)**2); return g,T,out,pay
thr=dls[np.clip(np.floor((c+1)/e).astype(int),0,N)]
for sg in (1,-1):
    for nm,b in (("gap",a+rng.uniform(0,1,n)*(np.minimum(us,a+gH)-a)),("shortest long gaps",a+thr*(1+.3*rng.uniform(0,1,n))),("short gaps",a+thr*rng.uniform(0,1,n))):
        g,T,out,pay=gaps(b,sg); ok=(g<=gH)&(b<us)&(np.abs(out)<=1+np.cos(b))&(np.abs(out)<=1-np.cos(b))
        if wx>0: ok&=~((sg>0)&(a<=gL+wx)&(abs(g-np.pi/3)<=wx))
        r=pay[ok]+val(-np.cos(b[ok]),out[ok])-Va[ok]; worst[nm,sg]=(r.max(),ok.sum())
    b=us+rng.uniform(0,1,n)**2*(np.pi-us-1e-7); b[::4]=np.pi-1e-7; g,T,out,pay=gaps(b,sg); xin=xi-sg*T*np.sin(a); ok=(g<=gH)&(np.abs(out)<=1+np.cos(b)+1e-12)
    if wx>0: ok&=~((sg<0)&(b>=np.pi-wx)&(abs(g-np.pi/3)<=wx))
    # exact sub-option after b: one arc of constant density bringing xi to 0
    z=np.pi-b; rho=np.where(z>1e-5,-out/(1+np.cos(b)),0); tail=np.zeros(n)
    # numerical tail payoff int (2k xi - xi^2)/sin^2 with xi=-rho(1+cos y), z small
    for u,w in zip(*np.polynomial.legendre.leggauss(6)):
        yy=b+z*(u+1)/2; X_=-rho*(1+np.cos(yy)); tail+=w*z/2*(2*k*X_-X_**2)/np.maximum(np.sin(yy),1e-300)**2
    r=(phi(g)+(cot(a)-cot(b))*(k*k-(xin-k)**2)+tail)[ok]-Va[ok]; worst["terminal",sg]=(r.max() if ok.any() else None,ok.sum())
rho=rng.choice([-1,1,0,.5,-.5],n); dc=rng.uniform(0,.1,n); dc=np.minimum(dc,-1+js*e-1e-9-c); out=xi+rho*dc; ok=np.abs(out)<=1-np.abs(c+dc); pay=np.zeros(n)
for u,w in zip(*np.polynomial.legendre.leggauss(12)):
    cc=c+dc*(u+1)/2; z=xi+rho*(cc-c); pay+=w*dc/2*(k*k-(z-k)**2)/(1-cc*cc)**1.5
r=pay[ok]+val((c+dc)[ok],out[ok])-Va[ok]; worst["arc",0]=(r.max(),ok.sum())
M=max(v[0] for v in worst.values() if v[0] is not None)
for a_,b_ in worst.items(): print(a_,"max violation %.3e over %d samples"%(b_[0],b_[1]))
print("PASS" if M<=1e-9 else "VIOLATION"); sys.exit(int((M>1e-9)!=bad))
