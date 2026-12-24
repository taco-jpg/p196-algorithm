#!/usr/bin/env python3
"""Read-only audit of saved length-filter outputs; no inverse is generated."""
import argparse,gzip,hashlib,io,json,zipfile
from collections import deque
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def digest(d): return sha(json.dumps(d,sort_keys=True,separators=(",",":")).encode())

def dfa(d):
    n=len(d["table"]); assert n>0 and 0<=d["initial"]<n
    assert sorted(set(d["finals"]))==d["finals"]
    assert all(0<=q<n for q in d["finals"])
    assert all(len(r)==19 and all(type(q) is int and 0<=q<n for q in r) for r in d["table"])
    return n

def nfa(d):
    n=len(d["states"]);assert n==len(d["table"]) and n<=20000
    assert len({json.dumps(s) for s in d["states"]})==n
    assert 0<=d["initial"]<n
    assert sorted(set(d["finals"]))==d["finals"]
    assert all(0<=q<n for q in d["finals"])
    edges=0
    for row in d["table"]:
        assert len(row)==19
        for ds in row:
            assert ds==sorted(set(ds)) and all(0<=q<n for q in ds)
            edges+=len(ds)
    assert edges<=200000
    return n,edges

def dquotient(old,new,c):
    dfa(old);dfa(new);m=c["original_state_to_quotient"]
    assert len(m)==len(old["table"])
    assert set(m)==set(range(len(new["table"])))
    assert m[old["initial"]]==new["initial"]
    inverse=[[] for _ in new["table"]]
    for q,r in enumerate(m):
        inverse[r].append(q)
        assert (q in set(old["finals"]))==(r in set(new["finals"]))
        for a in range(19):assert m[old["table"][q][a]]==new["table"][r][a]
    assert inverse==c["quotient_classes"]

def trim(raw,t):
    old=t["raw_state_indices"];d=t["automaton"];nfa(d)
    assert old==sorted(set(old)) and d["states"]==[raw["states"][q] for q in old]
    rev=[set() for _ in raw["states"]]
    for q,row in enumerate(raw["table"]):
        for ds in row:
            for r in ds:rev[r].add(q)
    keep=set(raw["finals"]);todo=list(keep)
    for q in todo:
        for r in rev[q]:
            if r not in keep:keep.add(r);todo.append(r)
    if raw["initial"] not in keep:
        assert len(old)==1 and old[0]==raw["initial"] and not d["finals"]
        assert all(not ds for row in d["table"] for ds in row)
        return d
    assert set(old)==keep
    ids={q:i for i,q in enumerate(old)}
    assert d["initial"]==ids[raw["initial"]]
    assert set(d["finals"])=={ids[q] for q in raw["finals"] if q in keep}
    for i,q in enumerate(old):
        for a in range(19):
            assert set(d["table"][i][a])=={ids[r] for r in raw["table"][q][a] if r in keep}
    return d

def subsets(n,s,partial=False):
    ss=s["subsets"];tab=s["table"];count=len(ss)
    assert count==len(tab)<=4096 and s["initial"]==0
    assert ss[0]==[n["initial"]]
    assert len({tuple(x) for x in ss})==count
    nf=set(n["finals"])
    assert set(s["finals"])=={i for i,x in enumerate(ss) if set(x)&nf}
    for x in ss:assert x==sorted(set(x)) and all(0<=q<len(n["states"]) for q in x)
    cur=s["cursor"] if partial else {"state":count,"letter":0}
    assert 0<=cur["state"]<=count and 0<=cur["letter"]<19
    for q,row in enumerate(tab):
        assert len(row)==19
        for a,r in enumerate(row):
            done=q<cur["state"] or (q==cur["state"] and a<cur["letter"])
            if not done:
                assert partial and r is None
                continue
            assert type(r) is int and 0<=r<count
            expected=set()
            for x in ss[q]:expected.update(n["table"][x][a])
            assert expected==set(ss[r])
    return {"initial":0,"finals":s["finals"],"table":tab}

def nquotient(old,new,c):
    nfa(old);nfa(new);m=c["class_of_original_state"]
    assert len(m)==len(old["states"]) and set(m)==set(range(len(new["states"])))
    assert new["initial"]==m[old["initial"]]
    nf,of=set(new["finals"]),set(old["finals"])
    classes=[[] for _ in new["states"]]
    for q,r in enumerate(m):
        classes[r].append(q)
        assert (q in of)==(r in nf)
        for a in range(19):
            assert {m[v] for v in old["table"][q][a]}==set(new["table"][r][a])
    assert classes==c["classes"]
    assert c["original_states"]==len(old["states"])
    assert c["quotient_states"]==len(new["states"])

def accept(d,word):
    q=d["initial"]
    for a in word:q=d["table"][q][a]
    return q in set(d["finals"])

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("directory",type=Path)
    a=p.parse_args();root=a.directory
    outer=(root/"Direct196LengthFilter_dc6189d_full.zip").read_bytes()
    assert sha(outer)=="45c3df9e778c931e6b509697e93add9945ae39f3caf3775b873f123657b2b954"
    with zipfile.ZipFile(io.BytesIO(outer)) as oz:
        assert oz.namelist()==["length_filtered_results.zip"]
        inner=oz.read("length_filtered_results.zip")
    assert sha(inner)=="7fad609d2f57afc68ebe870811444100d2420e4965c9c7b1448ab26c5c22036d"
    z=zipfile.ZipFile(io.BytesIO(inner))
    manifest_raw=z.read("MANIFEST.json");manifest=json.loads(manifest_raw)
    assert manifest["checkout"]=="dc6189d0309460e41e5e2418a4c90b54c75dfcc3"
    assert len(z.namelist())==len(set(z.namelist()))
    assert set(z.namelist())=={r["path"] for r in manifest["files"]}|{"MANIFEST.json"}
    for r in manifest["files"]:
        b=z.read(r["path"])
        assert len(b)==r["bytes"] and sha(b)==r["sha256"] and git(b)==r["git_blob"]
    pins=json.loads((root/"published_source_pins.json").read_text())
    assert set(pins)=={r["path"] for r in manifest["source_files"]}
    for r in manifest["source_files"]:
        assert git(z.read("SOURCE/"+r["path"]))==r["git_blob"]==pins[r["path"]]
    inputs=json.loads(z.read("inputs/INPUTS.json"))
    assert inputs["checkout"]==manifest["checkout"]
    assert sha(z.read("inputs/INPUTS.json"))=="be8e14f3d9b6c9a49d4b7d63051cba764d77e0474e41658f244dfebf1aa3d67a"
    output={}
    for family,threshold,completed,calls in [("A",9,[9,10],3),("B",8,[],1)]:
        def read(name):return json.loads(gzip.decompress(z.read(family+"/"+name+".json.gz")))
        status=json.loads(z.read(family+"/STATUS.json"))
        assert status==manifest["family_statuses"][family]
        assert status["status"]=="UNKNOWN_RESOURCE_CAP"
        assert status["new_preimage_calls"]==calls
        assert status["minimum_length"]==threshold and status["seed_inverse_depth"]==8
        assert not status["earlier_inverse_layers_repeated"]
        assert [s["inverse_depth"] for s in status["layers"]]==completed
        assert status["limits_per_family"]==dict(nfa_states=20000,nfa_edges=200000,dfa_subsets=4096,layer_seconds=30.0,total_seconds=120.0)
        assert status["total_elapsed_seconds"]<=120
        assert len({r["file"] for r in status["artifacts"]})==len(status["artifacts"])
        for r in status["artifacts"]:
            b=z.read(family+"/"+r["file"]);raw=gzip.decompress(b)
            assert len(b)==r["gzip_bytes"] and sha(b)==r["gzip_sha256"]
            assert len(raw)==r["json_bytes"] and sha(raw)==r["json_sha256"]
        original=read("saved_depth8_input");dfa(original)
        source=json.loads(gzip.decompress(z.read("inputs/"+family+"_depth8_dfa.json.gz")))
        assert original==source
        assert digest(original)==inputs["families"][family]["canonical_dfa_sha256"]
        product=read("length_filter_product");dfa(product)
        cert=read("length_filter_contract");states=cert["states"]
        assert states[product["initial"]]==[original["initial"],threshold]
        assert len(states)==len(product["table"])<=4096
        of,pf=set(original["finals"]),set(product["finals"])
        for q,(old,n) in enumerate(states):
            assert (q in pf)==(n==0 and old in of)
            for symbol,r in enumerate(product["table"][q]):
                assert states[r]==[original["table"][old][symbol],max(n-1,0)]
        current=read("length_filter_dfa");dfa(current)
        dquotient(product,current,read("length_filter_minimization"))
        assert digest(current)==status["filter_summary"]["canonical_dfa_sha256"]
        assert accept(current,status["filter_summary"]["shortest_word"])
        assert len(status["filter_summary"]["shortest_word"])>=threshold
        for summary in status["layers"]:
            stem="depth_"+str(summary["inverse_depth"])
            raw_record=read(stem+"_product");raw=raw_record["automaton"]
            assert raw_record["complete"] and nfa(raw)==(summary["reachable_states"],summary["labelled_edges"])
            t=trim(raw,read(stem+"_trimmed"))
            det=subsets(t,read(stem+"_subsets"))
            nxt=read(stem+"_dfa");dfa(nxt)
            dquotient(det,nxt,read(stem+"_minimization"))
            assert digest(nxt)==summary["canonical_dfa_sha256"]
            assert len(nxt["table"])==summary["minimal_dfa_states"]
            assert accept(nxt,summary["shortest_word"]) and len(summary["shortest_word"])>=threshold
            current=nxt
        details={"status":status["status"],"filter":status["filter_summary"],
                 "completed_layers":status["layers"],"stop":status["stop"],"new_preimage_calls":calls}
        if family=="A":
            rec=read("depth_11_partial_inverse_product");part=rec["partial"]
            assert part["target"]==current and not part["complete"]
            ns,es=nfa(part["automaton"])
            assert ns==20000 and es==part["labelled_edge_count"]==77316
            assert part["cursor"]==dict(state=18704,letter=11)
            for q,row in enumerate(part["automaton"]["table"]):
                for j,ds in enumerate(row):
                    if q>18704 or (q==18704 and j>=11):assert ds==[]
            details["cursor"]=part["cursor"];details["partial_nfa_states"]=ns;details["partial_nfa_edges"]=es
        else:
            rr=read("depth_9_product");raw=rr["automaton"];raw_stats=nfa(raw)
            t=trim(raw,read("depth_9_trimmed"))
            before=read("depth_9_original_partial_subset_construction")["partial"]
            subsets(t,before,partial=True)
            quotient=read("depth_9_nfa_quotient");qc=read("depth_9_nfa_quotient_certificate")
            nquotient(t,quotient,qc)
            after=read("depth_9_partial_subset_construction")["partial"]
            subsets(quotient,after,partial=True)
            assert before["cursor"]==dict(state=2956,letter=4)
            assert after["cursor"]==dict(state=3025,letter=8)
            details.update(raw_product_states=raw_stats[0],raw_product_edges=raw_stats[1],
                trimmed_states=len(t["states"]),quotient_states=len(quotient["states"]),
                quotient_edges=sum(len(ds) for row in quotient["table"] for ds in row),
                original_subset_cursor=before["cursor"],quotient_subset_cursor=after["cursor"],
                maximum_successors_per_label=max(len(ds) for row in quotient["table"] for ds in row),
                root_successor_count=sum(len(ds) for ds in quotient["table"][quotient["initial"]]))
            details["reuse_artifacts"]=[r for r in status["artifacts"] if r["file"] in
                ("depth_9_product.json.gz","depth_9_trimmed.json.gz","depth_9_nfa_quotient.json.gz","depth_9_nfa_quotient_certificate.json.gz")]
        output[family]=details
    result=dict(status="READBACK_AUDIT_PASS_COMPUTATIONAL_ONLY",
        source_commit=manifest["checkout"],run_id=51568085819,job_id=159379672621,artifact_id=17761370529,
        outer=dict(bytes=len(outer),sha256=sha(outer)),inner=dict(bytes=len(inner),sha256=sha(inner)),
        manifest_sha256=sha(manifest_raw),archive_members=len(z.namelist()),
        source_files_verified=len(pins),compressed_records_verified=sum(len(json.loads(z.read(f+"/STATUS.json"))["artifacts"]) for f in ("A","B")),
        source_pins=pins,families=output,no_inverse_generated_during_audit=True,
        verification_scope="All archived bytes, source bindings, counter edges, trimming/coaccessibility, recorded subset transitions, quotient identities, witnesses and resume cursors checked from saved tables. No inverse transition relation was regenerated; no numerical Lean certificate or ordinary ancestry theorem is claimed.")
    (root/"AUDIT.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__=="__main__":main()
