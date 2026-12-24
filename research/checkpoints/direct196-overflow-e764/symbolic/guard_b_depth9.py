#!/usr/bin/env python3
"""Intersect the COMPLETE saved B depth9 NFA with the established source guard.
No preimage routine, old inverse layer, or forward closure is run.
Numerical results remain computational until concrete tables are certified.
"""
import argparse,gzip,hashlib,importlib,io,json,os,re,sys,time,zipfile
from pathlib import Path

OUTER_SHA="45c3df9e778c931e6b509697e93add9945ae39f3caf3775b873f123657b2b954"
INNER_SHA="7fad609d2f57afc68ebe870811444100d2420e4965c9c7b1448ab26c5c22036d"
NFA_GZIP_SHA="019a831d3116443bd90d73897d25e217322439a4e962388376d856e785670331"
NFA_JSON_SHA="92631566524b051a83fa013ea97fbc5ad95670bdf7a73a932fda5b6237fe853d"
GUARD_SHA="6abfdb069251753726aa276e85856ca220929361a07dc895b200643615c11495"
WORKER_SHA="f83711ff21393a0a8b0bae9f6258fb5ef021b55197b6a5203c5b7dd4d8bc9219"

def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def load_guard(path,repo):
    raw=path.read_bytes();assert sha(raw)==GUARD_SHA
    data=json.loads(raw);assert data["key_count"]==4194 and data["word_length"]==3
    texts={}
    for name,pin in data["source_pins"].items():
        b=(repo/name).read_bytes();assert git(b)==pin;texts[Path(name).name]=b.decode()
    definitions={}
    def parse(body):
        tokens=re.findall(r"\.node|\.empty|leaf\d+|\d+|[()]",body)
        assert "".join(tokens)==re.sub(r"\s","",body)
        cursor=0
        def term():
            nonlocal cursor
            token=tokens[cursor];cursor+=1
            if token=="(":
                tree=term();assert tokens[cursor]==")";cursor+=1;return tree
            if token==".empty":return None
            if token==".node":
                key,rank=int(tokens[cursor]),int(tokens[cursor+1]);cursor+=2
                return key,rank,term(),term()
            return definitions[token]
        tree=term();assert cursor==len(tokens);return tree
    for name in ("A124W3Data000.lean","A124W3Data001.lean","A124W3Tree.lean"):
        found=0
        for match in re.finditer(r"^def\s+(leaf\d+|fset)\s*:\s*CodeTree\s*:=\s*(.*)$",texts[name],re.M):
            definitions[match[1]]=parse(match[2]);found+=1
        assert found==(1 if name=="A124W3Tree.lean" else 8)
    keys=[]
    def visit(tree,lo,hi):
        if tree is None:return
        key,rank,left,right=tree;assert lo<key<hi and rank>=0
        visit(left,lo,key);keys.append(key);visit(right,key,hi)
    visit(definitions["fset"],-1,10**20)
    assert keys==data["keys"] and len(keys)==4194
    assert sha(json.dumps(keys,separators=(",",":")).encode())==data["canonical_keys_sha256"]
    assert all(k//19**3==1 for k in keys)
    return set(keys),data,raw

def load_input(core,path):
    outer=path.read_bytes();assert sha(outer)==OUTER_SHA
    with zipfile.ZipFile(io.BytesIO(outer)) as z:
        assert z.namelist()==["length_filtered_results.zip"]
        inner=z.read("length_filtered_results.zip")
    assert sha(inner)==INNER_SHA
    with zipfile.ZipFile(io.BytesIO(inner)) as z:
        status_raw=z.read("B/STATUS.json");old=json.loads(status_raw)
        packed=z.read("B/depth_9_nfa_quotient.json.gz")
        assert sha(packed)==NFA_GZIP_SHA
        raw=gzip.decompress(packed);assert sha(raw)==NFA_JSON_SHA
        d=json.loads(raw)
        cert=z.read("B/depth_9_nfa_quotient_certificate.json.gz")
        assert sha(cert)=="09a37d65a6098d1621de42c73e614f795425f5c84173053fdf18ebd4092b0b77"
    assert old["status"]=="UNKNOWN_RESOURCE_CAP"
    assert old["stop"]==dict(phase="subset construction",reason="DFA subset cap",stage="depth_9",partial_preserved=True)
    assert old["new_preimage_calls"]==1 and not old["layers"]
    nfa=core.NFA(d["initial"],set(d["finals"]),d["states"],
        [[set(ds) for ds in row] for row in d["table"]])
    assert len(nfa.states)==len(nfa.table)==10985
    assert sum(len(ds) for row in nfa.table for ds in row)==36446
    assert max(len(ds) for row in nfa.table for ds in row)==2
    assert sum(len(ds) for ds in nfa.table[nfa.initial])==3
    return nfa,old,status_raw,packed,cert

def code(word):
    c=1
    for a in word:c=19*c+a
    return c

def unroll_guard(core,nfa,allowed,budget):
    # Keys(0,q) are post-guard native states; keys(1,q,seen) are pending.
    initial=(1,nfa.initial,())
    states=[initial];ids={initial:0};table=[[set() for _ in range(19)]]
    finals=set();edges=0;cursor=0;letter=0
    def accepting(s):return s[0]==0 and s[1] in nfa.finals
    def successors(s,a):
        if s[0]==0:return [(0,r) for r in sorted(nfa.table[s[1]][a])]
        seen=s[2]+(a,)
        if len(seen)<3:
            return [(1,r,seen) for r in sorted(nfa.table[s[1]][a])]
        return [(0,r) for r in sorted(nfa.table[s[1]][a])] if code(seen) in allowed else []
    def snapshot():
        return dict(complete=False,cursor=dict(state=cursor,letter=letter),
            automaton=core.NFA(0,finals,states,table).record(),labelled_edges=edges,
            source_nfa_sha256=NFA_JSON_SHA,guard_sha256=GUARD_SHA)
    while cursor<len(states):
        for letter in range(19):
            now=time.monotonic()
            if (now-budget.total_start>budget.limits.total_seconds or
                    now-budget.layer_start>budget.limits.layer_seconds):
                budget.check("three-symbol guard product",snapshot())
            dests=successors(states[cursor],letter)
            assert len(set(dests))==len(dests)
            new=[s for s in dests if s not in ids]
            if len(states)+len(new)>budget.limits.nfa_states:
                raise core.LimitReached("NFA state cap","three-symbol guard product",snapshot())
            if edges+len(dests)>budget.limits.nfa_edges:
                raise core.LimitReached("NFA labelled-transition cap","three-symbol guard product",snapshot())
            for s in new:
                ids[s]=len(states);states.append(s);table.append([set() for _ in range(19)])
                if accepting(s):finals.add(ids[s])
            table[cursor][letter]={ids[s] for s in dests};edges+=len(dests)
        cursor+=1
    assert len(states)<=11103 and edges<=40895
    for i,s in enumerate(states):
        now=time.monotonic()
        if (now-budget.total_start>budget.limits.total_seconds or
                now-budget.layer_start>budget.limits.layer_seconds):
            saved=snapshot()
            saved["construction_complete"]=True
            saved["verification_cursor"]=i
            budget.check("three-symbol unrolling contract",saved)
        assert (i in finals)==accepting(s)
        for a in range(19):
            assert {states[j] for j in table[i][a]}==set(successors(s,a))
    mapping=[[s[1],3,[]] if s[0]==0 else [s[1],len(s[2]),list(s[2])] for s in states]
    assert mapping[0]==[nfa.initial,0,[]]
    return core.NFA(0,finals,states,table),dict(
        product_mapping=mapping,guard_phase_3_means_accepted=True,
        initial_checked=True,all_finals_checked=True,
        every_projected_edge_and_every_lift_checked=True,
        labels_outside_0_to_18="false in both relations",
        native_states=sum(s[0]==0 for s in states),
        pending_states=sum(s[0]==1 for s in states),
        labelled_edges=edges,closure_recomputed=False)

def main():
    here=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",required=True,type=Path)
    p.add_argument("--guard",type=Path,default=here/"FwdW3_guard.json")
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--repo-root",type=Path,default=here.parents[3])
    a=p.parse_args()
    assert sha((here/"continue_length_filtered.py").read_bytes())==WORKER_SHA
    sys.path.insert(0,str(here))
    support=importlib.import_module("continue_length_filtered")
    assert Path(support.__file__).resolve()==here/"continue_length_filtered.py"
    support.hard_limits()
    core,quotient=support.load_core(here)
    def forbidden(*args,**kwargs):
        raise RuntimeError("Inverse generation is forbidden in this refinement")
    core.preimage_nfa=forbidden
    allowed,guard_data,guard_raw=load_guard(a.guard,a.repo_root)
    source,old,status_raw,packed,source_certificate=load_input(core,a.archive)
    if a.out.exists():raise SystemExit("Output exists; do not overwrite a saved cursor")
    a.out.mkdir(parents=True)
    (a.out/"source_B_STATUS.json").write_bytes(status_raw)
    (a.out/"source_B9_nfa.json.gz").write_bytes(packed)
    (a.out/"source_B9_quotient_certificate.json.gz").write_bytes(source_certificate)
    (a.out/"FwdW3_guard.json").write_bytes(guard_raw)
    budget=core.Budget(core.Limits(**old["limits_per_family"]))
    prior_total=old["total_elapsed_seconds"]
    prior_layer=prior_total-old["filter_summary"]["elapsed_seconds"]
    assert 0<=prior_layer<=prior_total
    budget.total_start-=prior_total;budget.layer_start-=prior_layer
    report=dict(status="RUNNING_COMPUTATIONAL_ONLY",family="B",inverse_depth=9,
        operation="source-guard intersection of complete saved B9 quotient; no preimage generation",
        source_outer_sha256=OUTER_SHA,source_inner_sha256=INNER_SHA,
        source_nfa_gzip_sha256=NFA_GZIP_SHA,source_nfa_json_sha256=NFA_JSON_SHA,
        guard_sha256=GUARD_SHA,guard_source_pins=guard_data["source_pins"],
        checkout=os.environ.get("GITHUB_SHA"),new_preimage_calls=0,
        earlier_layers_repeated=False,closure_recomputed=False,
        original_limits=vars(budget.limits),prior_total_seconds_charged=prior_total,
        prior_layer_seconds_charged=prior_layer,artifacts=[],
        actual_scope="Only the SAME actual canonical source at time>=100 satisfies the reused forward guard. Full prefix fit and its ordinary-time identification are parent-owned conditional bridges, not established by this computation. Full B and earlier times are separate.",
        formal_scope="RegularPrefixGuard gives a generic unrolling contract. Concrete numerical tables remain computational evidence.")
    def checkpoint():support.atomic_json(a.out/"STATUS.json",report)
    def save(name,value):
        rec=core.save_record(a.out,name,value);report["artifacts"].append(rec);checkpoint();return rec
    def partial(label,exc):
        save(label+"_partial_"+exc.phase.replace(" ","_"),dict(
            reason=exc.reason,phase=exc.phase,partial=exc.snapshot))
    def finish(status):
        report["status"]=status
        report["total_charged_seconds"]=time.monotonic()-budget.total_start
        report["layer_charged_seconds"]=time.monotonic()-budget.layer_start
        checkpoint()
        print(json.dumps({k:report[k] for k in report if k not in
            ("artifacts","guard_source_pins")}),flush=True)
    checkpoint()
    try:
        guarded,contract=unroll_guard(core,source,allowed,budget)
        save("guard_product",guarded.record());save("guard_unrolling_contract",contract)
        report["guard_product_summary"]={k:contract[k] for k in
            ("native_states","pending_states","labelled_edges")}
        trimmed,old_ids=core.trim_nfa(guarded,budget)
        save("guard_trimmed",dict(raw_state_indices=old_ids,automaton=trimmed.record()))
        used=trimmed;repair=False
        try:
            deterministic,subsets=core.determinize(trimmed,budget)
        except core.LimitReached as exc:
            if exc.reason!="DFA subset cap":raise
            partial("original",exc)
            reduced,certificate=quotient.bisimulation_quotient(trimmed,budget)
            save("guard_quotient_certificate",certificate)
            save("guard_quotient",reduced.record())
            if len(reduced.states)>=len(trimmed.states):
                raise core.LimitReached(
                    "DFA subset cap; exact quotient gives no state reduction",
                    "subset construction",exc.snapshot)
            used=reduced;repair=True
            deterministic,subsets=core.determinize(reduced,budget)
        save("guard_subsets",subsets)
        minimal,certificate=core.minimize(deterministic,budget)
        save("guard_minimization",certificate);save("guard_dfa",minimal.record())
        save("guard_dfa_quotient_check",
            support.verify_dfa_quotient(core,deterministic,minimal,certificate,budget))
        witness=core.shortest(minimal,budget)
        if witness is not None:
            assert len(witness)>=8 and code(witness[:3]) in allowed
        report["result"]=dict(
            inverse_depth=9,guarded_nfa_states=len(guarded.states),
            trimmed_nfa_states=len(trimmed.states),exact_quotient_repair_used=repair,
            determinization_input_states=len(used.states),
            deterministic_states=len(deterministic.table),
            minimal_dfa_states=len(minimal.table),
            canonical_dfa_sha256=core.digest(minimal.record()),shortest_word=witness)
        finish("EMPTY_GUARDED_LANGUAGE_COMPUTED" if witness is None else "NONEMPTY_GUARDED_DEPTH9_COMPUTED")
    except core.LimitReached as exc:
        partial("guard",exc)
        report["stop"]=dict(reason=exc.reason,phase=exc.phase,partial_preserved=True)
        finish("UNKNOWN_RESOURCE_CAP")
    except Exception as exc:
        report["stop"]=dict(exception_type=type(exc).__name__,message=str(exc),
            last_completed_artifacts_preserved=True)
        finish("FAILED_UNACCEPTED_COMPUTATION")
        raise

if __name__=="__main__":main()
