"""Stream a projected DFA with a last-factor register and exact-prefix guards."""
from array import array
from collections import deque
from itertools import combinations
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"monitor-refinement"))
from suffix_search import edge_path


def ranks(table, reports, length):
    scores={}
    for report in reports:
        evidence=json.loads(report.read_text())
        for record in evidence["rows"]:
            a,b=(edge_path(table,record[field]) for field in ("source","substitute"))
            left={tuple(a[i:i+length]):i for i in range(len(a)-length+1)}
            right={tuple(b[i:i+length]):i for i in range(len(b)-length+1)}
            for x,y in combinations(sorted(left.keys()|right.keys()),2):
                l=left.get(x,-1)-left.get(y,-1)
                r=right.get(x,-1)-right.get(y,-1)
                if ((l>0)-(l<0))!=((r>0)-(r<0)):
                    scores[x,y]=scores.get((x,y),0)+1
    return sorted(scores,key=lambda pair:(-scores[pair],pair))


def automaton(markers):
    trie=[{}]
    label=[0]
    incoming=[0]
    for event,marker in enumerate(markers,1):
        state=0
        for token in marker:
            if token not in trie[state]:
                trie[state][token]=len(trie)
                trie.append({})
                label.append(0)
                incoming.append(token)
            state=trie[state][token]
        label[state]=event
    failure=[0]*len(trie)
    queue=deque(trie[0].values())
    while queue:
        state=queue.popleft()
        for token,nxt in trie[state].items():
            suffix=failure[state]
            while suffix and token not in trie[suffix]:
                suffix=failure[suffix]
            failure[nxt]=trie[suffix].get(token,0)
            queue.append(nxt)
    # Only marked tokens can preserve a nonempty suffix.
    alphabet=set(incoming[1:])
    move=[]
    for state in range(len(trie)):
        row={}
        for token in alphabet:
            suffix=state
            while suffix and token not in trie[suffix]:
                suffix=failure[suffix]
            dest=trie[suffix].get(token,0)
            if dest:
                row[token]=(dest,label[dest])
        move.append(row)
    return move


def emit(base, markers, prefixes, target, limit, register=None):
    moves=automaton(markers)
    trie=[{}]
    for word in sorted(prefixes):
        node=0
        for c in word:
            x=ord(c)-97
            if x not in trie[node]:
                trie[node][x]=len(trie)
                trie.append({})
            node=trie[node][x]
    if register is None:
        width=len(markers)+1
        register=[tuple(event or last for event in range(width)) for last in range(width)]
    width=len(register)
    exact=array("i",[-1])*len(trie)
    plain=array("i",[-1])*(len(base)//19*width)
    context=array("i",[-1])*(len(moves)*width)
    # Each nonempty factor context identifies its own final projected edge.
    exact[0]=0
    states=array("i",[0,0,0,0])
    words=array("I")
    swap=sys.byteorder!="little"
    with target.open("wb") as stream:
        pos=0
        while pos<len(states):
            q,a,l,p=states[pos:pos+4]
            pos+=4
            row=moves[a]
            advance=register[l]
            prefix=trie[p] if p>=0 else {}
            q0=q*19
            for x in range(19):
                token=q0+x
                q1=base[token]
                a1,event=row.get(token,(0,0))
                l1=advance[event]
                p1=prefix.get(x,-1)
                if p1>=0:
                    slots,key=exact,p1
                elif a1:
                    slots,key=context,a1*width+l1
                else:
                    slots,key=plain,q1*width+l1
                state=slots[key]
                if state<0:
                    state=len(states)//4
                    if state==limit:
                        return None
                    slots[key]=state
                    states.extend((q1,a1,l1,p1))
                words.append(state)
            if len(words)>=262144:
                if swap:
                    words.byteswap()
                words.tofile(stream)
                words=array("I")
        if swap:
            words.byteswap()
        words.tofile(stream)
    return len(states)//4
