from math import gcd, prod
D=10**9; T=10**6
for M, omit in [(800,0),(200,7)]:
    eligible=[q for q in range(2,M+1) if not omit or q%omit]
    C=prod(eligible)
    S=sum((D//m-D//(m+1)-1)*(T*sum(gcd(q,r)==1 for r in range(q))//q)
          for m in range(2,M+1) for q in eligible if m%q==0)
    print(M, omit, S, 'digits N:',len(str(D*T*C)))
    assert (2*S>D*T) if not omit else (20*S>9*D*T and D*T*C%7!=0)
print('PASS')
