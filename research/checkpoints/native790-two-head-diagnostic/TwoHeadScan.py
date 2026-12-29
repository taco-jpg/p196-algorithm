#!/usr/bin/env python3
"""Small independent arithmetic diagnostic. Not a kernel theorem.
Exactly 648 canonical two-symbol left starts; stop at first
left width > 50, whole literal+phase repeat, or 100 updates.
No numeric reverse-add orbit, no right-cap search.
"""
from collections import Counter
import csv
import sys

def folded_step(p, c=None):
    q = p + (() if c is None else (c,)) + p[::-1]
    out = []
    carry = 0
    for x in q[::-1]:
        carry, digit = divmod(x + carry, 10)
        out.append(digit)
    if carry:
        out.append(carry)
    out.reverse()
    n = len(out)
    return tuple(out[i] + out[-1-i] for i in range(n//2)), (2*out[n//2] if n%2 else None)

def update(q):
    p, x = q
    pairs, _ = folded_step(p + (x,)*3)
    y = 12 if x == 6 else 6
    raw_left = pairs[:len(p)+1]
    left = raw_left
    while left and left[-1] == y:
        left = left[:-1]
    return left, y

def run(a,b,x):
    start = q = ((a,b),x)
    seen = {q:0}
    trims = Counter()
    returned_small = False
    above = False
    repeat_from = -1
    for d in range(1,101):
        r = update(q)
        trims[len(q[0])+1-len(r[0])] += 1
        q = r
        returned_small |= above and len(q[0])<=2
        above |= len(q[0])>2
        if len(q[0])>50:
            status='width'
            break
        if q in seen:
            status='repeat'
            repeat_from=seen[q]
            break
        seen[q]=d
    else:
        status='horizon'
    return [a,b,x,status,d,len(q[0]),repeat_from,*[trims[i] for i in range(4)],int(returned_small)]

def main():
    rows=[run(a,b,x) for a in range(1,19) for b in range(19) for x in (6,12) if b!=x]
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['a','b','phase','status','depth','left_length','repeat_from','trim0','trim1','trim2','trim3','returned_to_small'])
    w.writerows(rows)
    print('counts',dict(Counter(r[3] for r in rows)),file=sys.stderr)
    print('survivors',[(r[:3],r[5]) for r in rows if r[3]=='horizon'],file=sys.stderr)
    print('trim_totals',[sum(r[k] for r in rows) for k in range(7,11)],file=sys.stderr)
    print('return_to_small',sum(r[11] for r in rows),file=sys.stderr)
if __name__=='__main__':
    main()
