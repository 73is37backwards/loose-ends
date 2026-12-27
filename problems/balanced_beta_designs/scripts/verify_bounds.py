from math import comb,isqrt,factorial,prod
from bisect import bisect_right
from fractions import Fraction

def primes(N):
 a=bytearray(b'\1')*(N+1);a[:2]=b'\0\0'
 for p in range(2,isqrt(N)+1):
  if a[p]:a[p*p::p]=b'\0'*((N-p*p)//p+1)
 return [p for p in range(N+1) if a[p]]
PS=primes(25000)
powers=[]
for p in PS:
 q=p
 while q<=11000:
  powers.append((q,p));q*=p
powers.sort(); qvals=[q for q,p in powers]

def phi(k,R): return sum(comb(k-1,j)*comb(k+1,j+1) for j in range(R))
def maxA(k,R): return (isqrt(16*(R-1)*k+1)-1)//2
def ceiling_sqrt(n):
 a=isqrt(n);return a+(a*a<n)

def finite():
 total=0
 for R in range(5,24):
  count=0
  for k in range(2*R*(R+2),10000,R*(R+1)):
   assert k%R==0 and (k+2)%(R+1)==0
   A=maxA(k,R); M=k+A+1
   assert M<=11000
   pp=set(p for q,p in powers[bisect_right(qvals,k):bisect_right(qvals,M)])
   assert prod(pp)%phi(k,R)!=0
   count+=1
  total+=count
  print('R',R,'finite cases',count)
 assert total==1550

def forcing():
 triples=[(2,8,2),(2,4,1),(3,9,1),(5,5,1),(11,11,1),(2,4,1),(2,16,4),(2,16,3),(2,8,2),(2,4,1),(3,9,2),(3,9,1),(19,19,1),(2,4,1),(5,25,5),(3,27,6),(2,8,2),(2,4,1)]
 for R,(p,P,g) in zip(range(6,24),triples):
  assert p in PS and 4*g<=P and g<=R
  q=P
  while q%p==0:q//=p
  assert q==1 and g==P-R%P
  for b in range(P-2*g,P-g): assert comb(2*b,b)%p==0
  print('R',R,'forced',p,P,g)
 for R in range(24,397): assert sum(R<p and 3*p<=4*R for p in PS)>=2
 print('373 comparison-prime ranges PASS')

def rational_bounds():
 for N,target in [(5045,Fraction(1907,1000)),(6000,Fraction(193,100)),(25000,Fraction(21,10))]:
  num=sum((10**8+p-1)//p for p in PS if 2<p<=N)
  assert Fraction(num,10**8)<target
  print(N,'prime reciprocal numerator',num)
 k0=10000
 for R in range(5,24):
  r=R-1
  d0=max(ceiling_sqrt(4*r*k0)+1,2*ceiling_sqrt(r*k0)+1)
  if R==5: n,den=31,4
  else:
   n2=(ceiling_sqrt(r)+1)//2
   n,den=10*R+5*n2+27,10
  assert (2*R-1)*den>n
  lhs=(k0**(r+1)*(k0-4*r+1)**r)**den
  rhs=(factorial(r)*factorial(R))**den*(k0+d0)**n
  assert lhs>rhs
  print('R',R,'lower power comparison PASS')

if __name__=='__main__':
 finite();forcing();rational_bounds()
