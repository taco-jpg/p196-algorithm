"""Extract the finite prefix guards and their backward layers."""
from image_search import choices,starts
from pathlib import Path
import json

def pull(xs):
    frontier=[(s,[]) for s in starts]
    for y in xs:
        frontier=[(n,p+[x]) for s,p in frontier for x,z,n in choices(s) if z==y]
    return [p for s,p in frontier]

def layers():
    values={}
    for x in range(19):
        words=[[6,10,11,12,12,17,9,2,x]]
        counts=[]
        for _ in range(3):
            words=sorted(set(tuple(q) for w in words for q in pull(w)))
            counts.append(len(words))
        values[x]=counts
    large=[[6,10,11,12,12,17,9,2,x] for x in range(19) if values[x][-1]==0]
    guards=[(3,[[1,0,x] for x in range(9)]),(11,large)]
    for pairs in (10,9):
        p=sorted(set(tuple(q) for w in guards[-1][1] for q in pull(w)))
        guards.append((pairs,list(map(list,p))))
    assert not any(pull(w) for w in guards[-1][1]+guards[0][1])
    return values,guards
if __name__=='__main__':
    values,guards=layers()
    print(json.dumps({'diagnostic_prefix_counts':values,'minimum_pair_count_and_forbidden_prefixes':guards},separators=(',',':')))
