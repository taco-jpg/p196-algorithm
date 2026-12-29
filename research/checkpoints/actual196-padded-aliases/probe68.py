from probe_layers import *
from make_ranges import pull
from strip import decode

def parse(s):
    return tuple(ord(c)-97 for c in s[:-1]),centers[ord(s[-1])-65]
def trial(s):
    w=parse(s)
    print('question',w)
    f=[w]
    for d in range(18):
        f=prev(f)
        print(d+1,len(f),f[:3])
        if not f or len(f)>12000:break
    for j in range(1,len(w[0])+1):
        p=[w[0][:j]]
        r=[]
        for d in range(6):
            p=sorted(set(tuple(g) for q in p for g in pull(q)))
            r.append(len(p))
            if not p or len(p)>2000:break
        print(j,r)
if __name__=='__main__':trial('kodeolkfkqolI')
