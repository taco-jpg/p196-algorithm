"""Search Euler trails of actual projected factor streams."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
import heapq
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"monitor-refinement"))
from suffix_search import edge_path, fold, ordinary, projection, step
from window_bound import orbit


@dataclass(slots=True,eq=False)
class Trace:
    parent: "Trace | None" = None
    chunk: tuple = ()
    length: int = 0

    def __len__(self):
        return self.length

    def add(self, *words):
        return Trace(self,words,self.length+len(words))

    def words(self):
        pieces=[]
        node=self
        while node:
            pieces.append(node.chunk)
            node=node.parent
        return tuple(word for chunk in reversed(pieces) for word in chunk)


def euler(graph, start, recipe):
    """Hierholzer traversal. Each stack entry remembers its incoming edge."""
    choices={key:edges.copy() for key,edges in graph.items()}
    for edges in choices.values():
        recipe.shuffle(edges)
    stack=[(start,-1)]
    output=[]
    while stack:
        v,token=stack[-1]
        if choices.get(v):
            dest,label=choices[v].pop()
            stack.append((dest,label))
        else:
            stack.pop()
            if token>=0:
                output.append(token)
    return output[::-1]


def trails(table, word, order, phase, prefix, suffix, count, recipe):
    tokens=edge_path(table,word)
    n=len(tokens)
    lo,hi=max(prefix,order-1),n-suffix
    if hi-lo < 2:
        return
    states=[0]+[table[x] for x in tokens]
    keys=[(states[i],i%phase,tuple(tokens[i-order+1:i])) for i in range(lo,hi+1)]
    graph=defaultdict(list)
    for i,v in enumerate(keys[:-1]):
        graph[v].append((keys[i+1],tokens[i+lo]))
    if not any(len(set(edges))>1 for edges in graph.values()):
        return
    seen={word}
    for _ in range(count):
        span=euler(graph,keys[0],recipe)
        assert len(span)==hi-lo
        result=word[:lo]+"".join(chr(97+edge%19) for edge in span)+word[hi:]
        if result not in seen:
            seen.add(result)
            yield result


def search(table, terms, depth, order, phase, prefix, suffix, count, seed, cap, width, walk,
           dive=0, neighbors=trails):
    recipe=random.Random(seed)
    queue=[]
    reached=set()
    expanded=tested=0
    args=dict(terms=terms,depth=depth,order=order,phase=phase,prefix=prefix,suffix=suffix,
              count=count,seed=seed,cap=cap,width=width,walk=walk)

    if dive:
        args["dive"]=dive

    def priority(word,path):
        debt=sum(max(0,ord(c)-ord('j')) for c in word[:-1])
        return (len(word)//5,debt,len(path))

    def push(word,index,path):
        if len(word)-1>width or word in reached or (dive and len(path)>200):
            return
        reached.add(word)
        debt=sum(c>'j' for c in word[:-1])
        cost=priority(word,path) if dive else (len(path),debt,len(word))
        heapq.heappush(queue,(*cost,word,index,path))

    for index,word in enumerate(orbit(terms)):
        push(word,index,Trace())
    while queue and expanded<cap:
        _,_,_,current,index,path=heapq.heappop(queue)
        expanded+=1
        for alias in neighbors(table,current,order,phase,prefix,suffix,count,recipe):
            tested+=1
            value=ordinary(alias)
            first=step(value)
            end=first
            history=[]
            for distance in range(1,depth+2):
                literal=str(end)
                if literal==literal[::-1]:
                    return dict(**args,result="REFUTED",tested=tested,expanded=expanded,
                                reached=len(reached),index=index,path=path.add(alias).words(),
                                steps=distance,palindrome=literal)
                if dive:
                    history.append(end)
                end=step(end)
            if walk:
                push(fold(first),index,path.add(alias))
            if dive:
                choices=[]
                for offset in (3,7,15,23,31,47):
                    if offset<len(history):
                        dest=fold(history[offset])
                        choices.append((priority(dest,path),offset,dest))
                for _,offset,dest in sorted(choices)[:dive]:
                    bridge=tuple(fold(n) for n in history[:offset])
                    push(dest,index,path.add(alias,*bridge))
        if walk and path:
            push(fold(step(ordinary(current))),index,path.add(current))
    return dict(**args,result="BOUNDED" if queue else "FINITE_QUEUE_EMPTY",
                tested=tested,expanded=expanded,reached=len(reached))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path)
    for name in ("terms","depth","order","phase","prefix","suffix","count","seed","cap","width","walk"):
        p.add_argument(name,type=int)
    p.add_argument("--dive",type=int,default=0)
    a=p.parse_args()
    assert a.phase>=1 and a.order>=2 and a.prefix>=a.order-1 and a.walk in (0,1)
    print(json.dumps(search(projection(a.table),a.terms,a.depth,a.order,a.phase,a.prefix,
                            a.suffix,a.count,a.seed,a.cap,a.width,a.walk,a.dive),indent=2))
