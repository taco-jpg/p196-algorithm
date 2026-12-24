#!/usr/bin/env python3
"""Extract one shortest path from the saved complete B9 guarded graph.
No inverse, determinization or automaton construction is performed.
"""
import argparse,gzip,hashlib,io,json,zipfile
from collections import deque
from pathlib import Path

def accept(nfa,word):
    states={nfa["initial"]};sizes=[len(states)]
    for a in word:
        states={r for q in states for r in nfa["table"][q][a]}
        sizes.append(len(states))
    return bool(states&set(nfa["finals"])),sizes

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    args=p.parse_args()
    assert not args.out.exists()
    raw=args.archive.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="da6f47e72a45fbca17dad0a8dade1c0f98ba5d17ead1d609b6ba03a3e56d468f"
    with zipfile.ZipFile(io.BytesIO(raw)) as outer:
        inner=outer.read("b9_guard_results.zip")
    with zipfile.ZipFile(io.BytesIO(inner)) as z:
        def get(name):return json.loads(gzip.decompress(z.read(name+".json.gz")))
        q=get("guard_quotient")
        trim=get("guard_trimmed")
        cert=get("guard_quotient_certificate")
        product=get("guard_product")
        original=get("source_B9_nfa")
        guard=json.loads(z.read("FwdW3_guard.json"))
    todo=deque([q["initial"]]);parent={q["initial"]:None}
    finals=set(q["finals"]);found=None
    while todo:
        state=todo.popleft()
        if state in finals:
            found=state;break
        for a,destinations in enumerate(q["table"][state]):
            for r in destinations:
                if r not in parent:
                    parent[r]=(state,a);todo.append(r)
    assert found is not None
    word=[];qpath=[found]
    while parent[qpath[-1]] is not None:
        state,a=parent[qpath[-1]];word.append(a);qpath.append(state)
    word.reverse();qpath.reverse()
    assert len(word)>=8 and qpath[0]==q["initial"] and qpath[-1] in finals
    nfa=trim["automaton"];classes=cert["class_of_original_state"]
    path=[nfa["initial"]]
    for i,a in enumerate(word):
        choices=[r for r in nfa["table"][path[-1]][a] if classes[r]==qpath[i+1]]
        assert choices;path.append(min(choices))
    assert path[-1] in nfa["finals"]
    product_path=[trim["raw_state_indices"][r] for r in path]
    source_path=[product["states"][r][1] for r in product_path]
    checks={}
    for label,n in (("quotient",q),("trim",nfa),("product",product),("original_B9",original)):
        accepted,sizes=accept(n,word);assert accepted
        checks[label]={"accepted":accepted,"fixed_word_frontier_sizes":sizes}
    for label,n,sp in (("quotient",q,qpath),("trim",nfa,path),
                       ("product",product,product_path),("original_B9",original,source_path)):
        assert sp[0]==n["initial"] and sp[-1] in n["finals"]
        assert all(sp[i+1] in n["table"][sp[i]][a] for i,a in enumerate(word))
    code=1
    for a in word[:3]:code=19*code+a
    assert code in set(guard["keys"])
    result={
        "status":"COMPUTATIONAL_SHORTEST_ACCEPTED_WORD_FROM_SAVED_GRAPH",
        "source_commit":"314fb05196df2d0cb59bfb27af4fcd733295ab27",
        "archive_sha256":hashlib.sha256(raw).hexdigest(),
        "word":word,"length":len(word),"first_three_guard_code":code,
        "breadth_first_search_discovered_states":len(parent),
        "quotient_state_path":qpath,"trim_state_path":path,
        "product_state_path":product_path,"original_B9_state_path":source_path,
        "independent_fixed_word_acceptance":checks,
        "new_preimages":0,"new_determinization":0,"new_automata":0,
        "scope":"Shortest accepted word in this saved finite NFA only. Concrete graph/source-chain instances are not Lean-certified here, and no actual196 occurrence or full-word center compatibility is asserted."
    }
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__=="__main__":main()

