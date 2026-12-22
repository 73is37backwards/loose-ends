# Direct independent exact evaluation using base conversion of the full integer.
b, k = 2310, 2309
N = b**k
values = []
for p in (2,3,5,7,11):
    n, s, count = N, 0, 0
    while n:
        n, d = divmod(n,p)
        s += d
        count += 1
    assert (N-s) % (p-1) == 0
    values.append((N-s)//(p-1))
    print(p, count, s)
Z=min(values)
assert Z==values[-1]==N//10-2570
print('literal floor defect',N//10-Z)
print('nonterminating expansion defect',(N-1)//10-Z)
assert b<=N//10-Z<b*b
assert b<=(N-1)//10-Z<b*b
print('PASS')
