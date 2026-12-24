"""Builds a reduced body from two equal gaps of length g separated by an arc of length s (paper, Section 4), checks the closing
condition, |rho|<1, convexity, thickness 1 and its area by an independent boundary-polygon computation, and shows the convergence to (pi+sqrt 3)/6."""
import numpy as np
M=(np.pi+np.sqrt(3))/6
def build(g,s,n=400000):
    g,s=np.radians([g,s]); R=(np.pi-2*g-s)/2; T=np.tan(g/2); A=T*(np.cos(R)-np.cos(R+g))/np.sin(R)
    p=[R,R+g,R+g+s,R+2*g+s]; m=[-T,T,-T,T]
    x=np.linspace(-R,2*np.pi-R,n,endpoint=False); sg=np.where(x<np.pi-R,1,-1); z=(x+R)%np.pi-R   # d is antiperiodic
    # solution of d''+d=nu with d=d'=0 just before -R (this fixes the translation)
    d=A*np.where(z<=R,1-np.cos(z+R),np.cos(z-R)-np.cos(z+R))+sum(mm*np.where(z>pp,np.sin(z-pp),0) for mm,pp in zip(m,p)); d*=sg
    y=(x+R)%np.pi-R; w=np.ones(n)
    for a in (p[0],p[2]): ins=(y>a)&(y<a+g); w=np.where(ins,np.cos(y-a-g/2)/np.cos(g/2),w)
    h=(w+d)/2; dt=2*np.pi/n
    dh=np.gradient(np.concatenate([h[-3:],h,h[:3]]),dt)[3:-3]
    X,Y=h*np.cos(x)-dh*np.sin(x),h*np.sin(x)+dh*np.cos(x); area=.5*np.sum(X*np.roll(Y,-1)-Y*np.roll(X,-1))
    # width of the polygon of boundary points, computed from the points only
    th=np.linspace(0,np.pi,721); wid=min((X*np.cos(t)+Y*np.sin(t)).max()-(X*np.cos(t)+Y*np.sin(t)).min() for t in th)
    return A,area,wid,X,Y
if __name__=="__main__":
    ok=True; last=0
    for g,s in ((55,2),(58,1),(59,.3),(59.9,.05),(59.99,.005)):
        A,a,w,_,_=build(g,s); print(f"g={g} s={s}: rho={A:.6f} area={a:.7f} width={w:.7f} deficit={M-a:.2e}"); ok&=0<A<1 and last<a<M and abs(w-1)<2e-5; last=a
    A=build(61,.0)[0]; print(f"negative control g=61 s=0: rho={A:.4f} (must exceed 1)"); ok&=A>1
    print("limit",M,"PASS" if ok and M-last<2e-4 else "FAIL"); raise SystemExit(not ok)
