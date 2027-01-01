from anchor import roots
from pathlib import Path
for offset in range(12):
    g,A,B,s,m=roots(24,offset)
    assert len([e for e in g.edges(s) if e[0]==s and e[1]==9 and e[2]==9])==1
    with Path(f'root24_{offset}.txt').open('w') as f:
        print(g.T,g.D,file=f)
        print(*g.g,file=f)
        for row in s: print(*row,file=f)
        print(len(A),*A,file=f)
        print(*B,file=f)
