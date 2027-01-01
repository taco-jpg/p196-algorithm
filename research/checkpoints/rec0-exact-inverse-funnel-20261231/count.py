from inverse import *
roots=[(j,d) for j in range(8) for d in [b'']+[bytes([v]) for v in range(0,19,2)]]
for j,d in roots:
    for k in (0,1):
        t=(j-1)%8
        assert count_reduced(t,d,k)==sum(reduced(t,c) for c in inverses(t,d,k))
print('enumeration/count comparisons',len(roots)*2)
for k in range(1,10):
    counts=[count_reduced((j-1)%8,d,k) for j,d in roots]
    print('k',k,'nonempty',sum(x>0 for x in counts),'total',sum(counts),'max',max(counts))
print('root counts by k=1,2,3:')
for j,d in roots:
    c=[count_reduced((j-1)%8,d,k) for k in (1,2,3)]
    print(j,list(d),*c)
