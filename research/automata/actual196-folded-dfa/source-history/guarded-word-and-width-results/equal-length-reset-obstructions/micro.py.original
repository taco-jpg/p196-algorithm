"""Finite center-sensitive monitor for the learner collisions."""
from pathlib import Path
import hashlib
from collections import deque
from probe_layers import parents
from image_search import centers,actual
from strip import encode

badwords={((1,1),6),((1,0,16),16),((1,0,12),None),((10,9),2)}
aliases=[((1,1),6),((1,0,16),16),((1,0,12),None),((1,1,12),None),((3,6,17),None),((2,16,10),None),((1,18,2),14)]
badprefixes={(1,x) for x in range(11,19)}|{(1,1,x) for x in range(11,19)}|{(1,8,5),(3,6,17),(2,16,10)}
def table():
    proper={p[:j] for p in list(badprefixes)+[p for p,c in badwords] for j in range(len(p))}
    def goto(q,x):
        if type(q)==str:return q
        p=q+(x,)
        if p in badprefixes:return 'reject'
        if p in proper or any(p==u for u,v in badwords):return p
        return 'pass'
    names=[()]
    ids={():0}
    rows=[]
    for p in names:
        mask=0 if p=='reject' else sum(1<<j for j,z in enumerate(centers) if (p,z) not in badwords)
        row=[mask]
        for x in range(19):
            q=goto(p,x)
            if q not in ids:ids[q]=len(names);names.append(q)
            row.append(ids[q])
        rows.append(row)
    return names,rows
def run(rows,w):
    p,z=w
    i=0
    for x in p:i=rows[i][1+x]
    return bool((rows[i][0]>>centers.index(z))&1)
if __name__=='__main__':
    labels,rows=table()
    text=str(len(rows))+'\n'+''.join(' '.join(map(str,r))+'\n' for r in rows)
    Path('micro528.dfa').write_text(text)
    print(hashlib.sha256(text.encode()).hexdigest())
    print(list(enumerate(labels)))
    for w in aliases:
        p=parents(w)
        print(w,p,[parents(q) for q in p],run(rows,w))
        assert not run(rows,w)
    for w in actual(128):assert run(rows,w)
    for n in [5490200,5511145,10922300]:
        assert run(rows,encode(n))
    print('128 inclusive seed walk and three positive controls passed.')
