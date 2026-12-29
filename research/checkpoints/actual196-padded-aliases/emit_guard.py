"""Output a reachable DFA over the nineteen sum letters and all eleven centers."""
import json
from pathlib import Path
from make_ranges import layers

def dfa():
    rows=layers()[1]
    items=tuple((n,tuple(p)) for n,ps in rows for p in ps)
    def residual(s,x):
        a=tuple((max(n-1,0),p[1:]) for n,p in s if not p or p[0]==x)
        if not a:return ()
        if not a[0][1]:
            assert len(a)==1
        return a
    states=[items]
    ids={items:0}
    table=[]
    for s in states:
        edges=[]
        for x in range(19):
            z=residual(s,x)
            if z not in ids:
                ids[z]=len(states)
                states.append(z)
            edges.append(ids[z])
        table.append((0 if (0,()) in s else 2047,edges))
    return states,table

if __name__=='__main__':
    states,table=dfa()
    text=str(len(table))+'\n'+''.join(' '.join(map(str,[mask]+row))+'\n' for mask,row in table)
    Path('filter528.dfa').write_text(text)
    Path('filter528-labels.json').write_text(json.dumps(states,separators=(',',':'))+'\n')
