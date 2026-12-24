"""Bounded complete-word search; a witness is computational until its Lean gate."""
from pathlib import Path
from itertools import product
import json, time

PREFIX = [6, 3, 9, 13]
EXPECTED_CLOCK = [0, 1, 0, 0, 1, 0, 1, 0, 0, 0]

def realise(q):
    w = len(q)
    if w % 2:
        if q[w//2] % 2:
            return None
        states = {((-1)**(w//2) * (q[w//2]//2)) % 11: []}
    else:
        states = {0: []}
    for i in range(w//2):
        following = {}
        for residue, choices in states.items():
            for a in range(max(0, q[i]-9), min(q[i], 9)+1):
                b = q[i]-a
                if i == 0 and b == 0:
                    continue
                r = (residue + (-1)**i*a + (-1)**(w-1-i)*b) % 11
                following.setdefault(r, choices+[a])
        states = following
    if 0 not in states:
        return None
    digits = [0]*w
    for i, a in enumerate(states[0]):
        digits[i], digits[w-1-i] = a, q[i]-a
    if w % 2:
        digits[w//2] = q[w//2]//2
    n = sum(d*10**i for i,d in enumerate(digits))
    assert len(str(n)) == w and n % 11 == 0
    return n

def row(n):
    d = list(map(int,str(n)[::-1]))
    q = [a+b for a,b in zip(d,d[::-1])]
    c = [0]
    for x in q:
        c.append((x+c[-1])//10)
    return {'n':n,'digits':d,'width':len(d),'pairs':q,'carries':c,
            'mod11':n%11,'mod3':n%3,'palindrome':d==d[::-1]}

def run():
    started=time.monotonic(); counts={}; attempted=0; simulations=0
    for w in range(9,15):
        counts[str(w)]=0
        free=w//2-4
        for mid in product(range(19),repeat=free):
            left=PREFIX+list(mid)
            for centre in (range(0,19,2) if w%2 else [None]):
                q=left+([] if centre is None else [centre])+left[::-1]
                attempted+=1;counts[str(w)]+=1
                n=realise(q)
                if n is None or n%3==0:
                    continue
                simulations+=1; rows=[]; current=n; ok=True
                for t in range(11):
                    r=row(current);rows.append(r)
                    if r['mod11']!=0 or r['mod3']==0 or r['palindrome']!=(t==10):
                        ok=False;break
                    if t<10 and r['carries'][-1]!=EXPECTED_CLOCK[t]:
                        ok=False;break
                    current+=int(str(current)[::-1])
                if ok and rows[2]['pairs'][:4]==[3,10,16,16] and rows[3]['pairs'][:3]==[7,1,14] and rows[4]['pairs'][:3]==[14,3,9] and rows[5]['pairs'][:3]==[5,8,13] and rows[6]['pairs'][:3]==[10,17,6]:
                    return {'status':'COMPUTATIONAL_WITNESS_LEAN_PENDING','seed':n,'counts':counts,'attempted':attempted,'simulations':simulations,'seconds':time.monotonic()-started,'clock':EXPECTED_CLOCK,'rows':rows}
    return {'status':'NO_WITNESS_IN_DECLARED_FINITE_SEARCH_NOT_A_PROOF','counts':counts,'attempted':attempted,'simulations':simulations,'seconds':time.monotonic()-started}

if __name__=='__main__':
    result=run()
    Path(__file__).with_name('joint_ancestry_residue_result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
