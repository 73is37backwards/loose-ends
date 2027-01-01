#!/usr/bin/env python3
"""Independent exact-coordinate check of Liu's two proposed bounds."""
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps=75
A=(F(0),F(0)); B=(F(1),F(0)); C=(F(2),F(16)); e=F(1,10000)
P=tuple(e/2*A[i]+e/2*B[i]+(1-e)*C[i] for i in range(2))
assert P==(F(39997,20000),F(159984,10000))
assert e/2>0 and 1-e>0 and e/2+e/2+1-e==1
squared=lambda X,Y:sum((x-y)**2 for x,y in zip(X,Y))
cross=lambda X,Y,Z:(Y[0]-X[0])*(Z[1]-X[1])-(Y[1]-X[1])*(Z[0]-X[0])
assert cross(A,B,C)==16
mid=lambda X,Y:tuple((x+y)/2 for x,y in zip(X,Y))
assert squared(B,C)==257 and squared(C,A)==260 and squared(A,B)==1
assert 4*squared(A,mid(B,C))==265
assert squared(P,A)<F(129,8)**2 and squared(P,B)<F(513,32)**2 and squared(P,C)<F(17,10000)**2
# Exact rational lower bound on the right, and upper bound on the left.
assert F(129,8)+F(513,32)<F(129,4)
assert F(16,1)/F(521,32)>F(49,50)
assert F(49,50)*(F(43,39)+F(4,125))>F(10,9)
assert (F(129,8)+F(513,32)+F(17,10000))/(16*(1-e))<F(181,90)
assert F(10,9)+F(9,10)==F(181,90)
# Independent full numerical calculation, not using the bounding chain.
val=lambda x:mp.mpf(x.numerator)/x.denominator
length=lambda X,Y:mp.sqrt(val(squared(X,Y)))
distance=lambda X,Y,Z:abs(val(cross(X,Y,Z)))/length(X,Y)
a,b,c=length(B,C),length(C,A),length(A,B)
s=(a+b+c)/2; area=abs(val(cross(A,B,C)))/2
rb,rc=area/(s-b),area/(s-c); ma=length(A,mid(B,C)); ha=distance(B,C,A)
L=(length(P,A)+length(P,B)+length(P,C))/(distance(B,C,P)+distance(C,A,P)+distance(A,B,P))
R1=2*ma/(rb+rc)+(rb+rc)/(2*ma);R3=ma*ha/(rb*rc)+rb*rc/(ma*ha)
assert abs(R1-R3)<mp.mpf('1e-70') and L<R1 and L<R3
print('exact rational certificate, positive interior weights, independent 75-digit evaluation and wrong-point control passed')
print('L =',mp.nstr(L,24),'R =',mp.nstr(R1,24),'strict gap =',mp.nstr(R1-L,24))
# Uniform right-triangle family, including the endpoint t=7.
assert F(121,196)/(F(51,49)*F(113,98))==F(5929,11526)>F(51,100)
assert (F(1,2)+F(22,7000))/(1-F(1,49000))==F(8218,16333)<F(51,100)
T=[F(i,10) for i in range(70,1080)]+[F(10)**i for i in range(2,20)]
def check_family(t,P):
    """Whether L < 2+0.51/t^2 < both bounds at the point P of the triangle with parameter t."""
    C=(F(1),t)
    a,b,c=length(B,C),length(C,A),length(A,B)
    s=(a+b+c)/2; area=abs(val(cross(A,B,C)))/2
    rb,rc=area/(s-b),area/(s-c); ma=length(A,mid(B,C)); ha=distance(B,C,A)
    L=(length(P,A)+length(P,B)+length(P,C))/(distance(B,C,P)+distance(C,A,P)+distance(A,B,P))
    R1=2*ma/(rb+rc)+(rb+rc)/(2*ma);R3=ma*ha/(rb*rc)+rb*rc/(ma*ha)
    assert abs(R1-R3)<mp.mpf('1e-50')
    # Scale the difference before comparing, avoiding loss of significance for very large t.
    tm=val(t); K=2+mp.mpf('0.51')/(tm*tm)
    return L<K<R1 and L<K<R3
for t in T:
    e=1/(1000*t*t); P=(1-e/2,t*(1-e))
    assert e/2>0 and 1-e>0 and e/2+e/2+1-e==1
    assert check_family(t,P),t
# Negative control: the centroid is interior but does not violate the bounds.
assert not check_family(F(7),(F(2,3),F(7,3)))
print(f'{len(T)} right-triangle parameters, including t=7 and t=10^19, all passed')
