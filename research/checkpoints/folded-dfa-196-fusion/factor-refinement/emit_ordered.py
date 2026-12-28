"""Stream the canonical landmark/prefix product without storing its rows."""
from array import array
import sys


def emit(base, landmarks, prefixes, target, limit):
    trie=[{}]
    for word in sorted(prefixes):
        t=0
        for c in word:
            x=ord(c)-97
            if x not in trie[t]:
                trie[t][x]=len(trie)
                trie.append({})
            t=trie[t][x]
    exact=array("i",[-1])*len(trie)
    width=len(landmarks)+1
    generic=array("i",[-1])*(len(base)//19*width)
    # Flat signed triples keep the reachable-state worklist compact.
    work=array("i",[0,0,0])
    exact[0]=0
    omit=-1
    output=array("I")
    large=sys.byteorder!="little"
    with target.open("wb") as stream:
        for i in range(limit):
            if i*3>=len(work):
                if large:
                    output.byteswap()
                output.tofile(stream)
                return len(work)//3
            q,k,t=work[i*3:i*3+3]
            edge=q*19
            defaults=trie[t] if t>=0 else {}
            marked=landmarks[k]-edge if k<len(landmarks) else -1
            for x in range(19):
                dest=base[edge+x]
                t1=defaults.get(x,omit)
                k1=k+(x==marked)
                if t1>=0:
                    index=t1
                    where=exact
                else:
                    index=dest*width+k1
                    where=generic
                state=where[index]
                if state<0:
                    state=len(work)//3
                    if state>=limit:
                        return None
                    where[index]=state
                    work.extend((dest,k1,t1))
                output.append(state)
            if len(output)>=262144:
                if large:
                    output.byteswap()
                output.tofile(stream)
                output=array("I")
    if large:
        output.byteswap()
    with target.open("ab") as stream:
        output.tofile(stream)
    return len(work)//3
