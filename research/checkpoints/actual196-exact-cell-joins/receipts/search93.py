# Exploratory search only. The proof obligations are all in Lean.
from itertools import combinations
n=196
for t in range(93):
    n+=int(str(n)[::-1])
a=list(map(int,str(n)))
assert len(a)==44
sites=list(range(8,37,2))
excess=[i for i in sites if a[i]+a[43-i]>9]
others=[i for i in sites if i not in excess]
for k in range(len(others)+1):
    for extra in combinations(others,k):
        selected=excess+list(extra)
        order=sorted(selected,key=lambda i:-a[43-i])
        b=a.copy()
        for j,x in zip(order,sorted(a[i] for i in selected)):
            b[j]=x
        if all(x+y<=9 for x,y in zip(b,b[::-1])):
            print(n, ''.join(map(str,b)), [i for i in sites if a[i]!=b[i]])
            raise SystemExit
raise RuntimeError('No candidate')

