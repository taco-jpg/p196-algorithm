#!/usr/bin/env python3
"""Read-only audit of saved B9 guard evidence; no inverse or subset is generated."""
import argparse,gzip,hashlib,io,json,re,resource,zipfile
from collections import deque
from pathlib import Path, PurePosixPath

def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def digest(d): return sha(json.dumps(d,sort_keys=True,separators=(",",":")).encode())

def dfa(d):
    n=len(d["table"]); assert 0<n<=4096 and 0<=d["initial"]<n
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


BASE="research/checkpoints/direct196-overflow-e764/symbolic/"
LIMITS=dict(nfa_states=20000,nfa_edges=200000,dfa_subsets=4096,
            layer_seconds=30.0,total_seconds=120.0)
INPUT_SHA="45c3df9e778c931e6b509697e93add9945ae39f3caf3775b873f123657b2b954"
INPUT_INNER_SHA="7fad609d2f57afc68ebe870811444100d2420e4965c9c7b1448ab26c5c22036d"
GUARD_SHA="6abfdb069251753726aa276e85856ca220929361a07dc895b200643615c11495"
NFA_GZIP_SHA="019a831d3116443bd90d73897d25e217322439a4e962388376d856e785670331"
NFA_JSON_SHA="92631566524b051a83fa013ea97fbc5ad95670bdf7a73a932fda5b6237fe853d"

def safezip(data):
    z=zipfile.ZipFile(io.BytesIO(data));infos=z.infolist()
    assert len(infos)<=300 and len(infos)==len({i.filename for i in infos})
    assert sum(i.file_size for i in infos)<=512*1024**2
    for i in infos:
        p=PurePosixPath(i.filename)
        assert not p.is_absolute() and ".." not in p.parts and "\\" not in i.filename
        assert not i.is_dir() and ((i.external_attr>>16)&0o170000)!=0o120000
    return z

def triple_code(word):
    assert len(word)==3 and all(type(a) is int and 0<=a<19 for a in word)
    return ((19+word[0])*19+word[1])*19+word[2]

def check_guard(z,data):
    assert data["word_length"]==3 and data["key_count"]==4194
    text={}
    for name,pin in data["source_pins"].items():
        raw=z.read("SOURCE/"+name);assert git(raw)==pin
        text[Path(name).name]=raw.decode()
    defs={}
    def parse(body):
        tokens=re.findall(r"\.node|\.empty|leaf\d+|\d+|[()]",body)
        assert "".join(tokens)==re.sub(r"\s","",body)
        i=0
        def term():
            nonlocal i
            t=tokens[i];i+=1
            if t=="(":
                out=term();assert tokens[i]==")";i+=1;return out
            if t==".empty":return None
            if t==".node":
                k,r=int(tokens[i]),int(tokens[i+1]);i+=2
                return (k,r,term(),term())
            assert t in defs
            return defs[t]
        out=term();assert i==len(tokens);return out
    for name,count in (("A124W3Data000.lean",8),("A124W3Data001.lean",8),("A124W3Tree.lean",1)):
        matches=list(re.finditer(r"^def\s+(leaf\d+|fset)\s*:\s*CodeTree\s*:=\s*(.*)$",text[name],re.M))
        assert len(matches)==count
        for m in matches:defs[m[1]]=parse(m[2])
    keys=[]
    def walk(t,lo,hi):
        if t is None:return
        k,r,l,h=t;assert lo<k<hi and r>=0
        walk(l,lo,k);keys.append(k);walk(h,k,hi)
    walk(defs["fset"],-1,10**20)
    assert keys==data["keys"] and len(keys)==4194
    assert all(k//19**3==1 for k in keys)
    assert sha(json.dumps(keys,separators=(",",":")).encode())==data["canonical_keys_sha256"]
    return set(keys)

def reachable(d):
    seen={d["initial"]};todo=[d["initial"]]
    for q in todo:
        for destinations in d["table"][q]:
            for r in destinations:
                if r not in seen:seen.add(r);todo.append(r)
    return seen

def product_contract(source,guarded,certificate,allowed):
    count,edges=nfa(guarded)
    assert count<=11103 and edges<=40895
    assert guarded["initial"]==0
    assert guarded["states"][0]==[1,source["initial"],[]]
    mapping=[]
    for s in guarded["states"]:
        assert s[0] in (0,1) and 0<=s[1]<len(source["states"])
        if s[0]==0:
            assert len(s)==2
            mapping.append((s[1],3,()))
        else:
            assert len(s)==3 and len(s[2])<3
            assert all(type(a) is int and 0<=a<19 for a in s[2])
            mapping.append((s[1],len(s[2]),tuple(s[2])))
    assert len(set(mapping))==count
    assert certificate["product_mapping"]==[[q,k,list(w)] for q,k,w in mapping]
    source_final=set(source["finals"]);product_final=set(guarded["finals"])
    for i,(q,k,word) in enumerate(mapping):
        assert (i in product_final)==(k==3 and q in source_final)
        for a in range(19):
            if k==3:next_guard=(3,())
            elif k<2:next_guard=(k+1,word+(a,))
            else:next_guard=(3,()) if triple_code(word+(a,)) in allowed else None
            expected=set() if next_guard is None else {
                (r,next_guard[0],next_guard[1]) for r in source["table"][q][a]}
            actual={mapping[r] for r in guarded["table"][i][a]}
            assert actual==expected
    assert reachable(guarded)==set(range(count))
    native=sum(k==3 for _,k,_ in mapping);pending=count-native
    assert certificate["native_states"]==native
    assert certificate["pending_states"]==pending
    assert certificate["labelled_edges"]==edges
    assert certificate["initial_checked"] and certificate["all_finals_checked"]
    assert certificate["every_projected_edge_and_every_lift_checked"]
    assert certificate["guard_phase_3_means_accepted"]
    assert certificate["closure_recomputed"] is False
    assert certificate["labels_outside_0_to_18"]=="false in both relations"
    return dict(states=count,native_states=native,pending_states=pending,
                labelled_edges=edges,ordered_first_three_checked=True,
                all_representative_edges_and_finals_checked=True,
                unreachable_states=0)

def subset_cap_check(source,record):
    assert record["reason"]=="DFA subset cap" and record["phase"]=="subset construction"
    s=record["partial"]
    assert s["complete"] is False and len(s["subsets"])==4096
    subsets(source,s,partial=True)
    q,a=s["cursor"]["state"],s["cursor"]["letter"]
    assert q<len(s["subsets"]) and s["table"][q][a] is None
    next_set=set()
    for x in s["subsets"][q]:next_set.update(source["table"][x][a])
    assert tuple(sorted(next_set)) not in {tuple(x) for x in s["subsets"]}
    return dict(states=len(s["subsets"]),cursor=s["cursor"],
                every_completed_transition_checked=True,
                every_unprocessed_cell_is_null=True,
                next_subset_absent=True,next_subset_size=len(next_set),
                next_subset_sha256=digest(sorted(next_set)))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",required=True,type=Path)
    p.add_argument("--input-archive",required=True,type=Path)
    p.add_argument("--source-pins",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--expected-head",default="314fb05196df2d0cb59bfb27af4fcd733295ab27")
    p.add_argument("--expected-zip-sha256",default="da6f47e72a45fbca17dad0a8dade1c0f98ba5d17ead1d609b6ba03a3e56d468f")
    a=p.parse_args()
    assert not a.out.exists(), "Do not overwrite an audit receipt"
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    outer=a.archive.read_bytes()
    assert sha(outer)==a.expected_zip_sha256
    oz=safezip(outer);assert oz.namelist()==["b9_guard_results.zip"]
    inner=oz.read("b9_guard_results.zip");z=safezip(inner)
    manifest_raw=z.read("MANIFEST.json");m=json.loads(manifest_raw)
    assert m["checkout"]==a.expected_head
    assert m["status"]=="COMPUTATIONAL_EVIDENCE_ONLY"
    assert m["inverse_generation_permitted"] is False
    assert set(z.namelist())=={r["path"] for r in m["files"]}|{"MANIFEST.json"}
    for r in m["files"]:
        data=z.read(r["path"])
        assert len(data)==r["bytes"] and sha(data)==r["sha256"] and git(data)==r["git_blob"]
    pins_raw=a.source_pins.read_bytes();pins=json.loads(pins_raw)
    assert pins["source_commit"]==a.expected_head
    assert set(pins["files"])=={r["path"] for r in m["source_files"]}
    for r in m["source_files"]:
        data=z.read("SOURCE/"+r["path"])
        assert len(data)==r["bytes"] and sha(data)==r["sha256"]
        assert git(data)==r["git_blob"]==pins["files"][r["path"]]
    fixed={
        BASE+"guard_b_depth9.py":"5889ee82a9b8fa95e16d31f4566010ffe951c402",
        BASE+"seal_b_guard.py":"d88244aa874d4afdf1afa2163a8e31f0f64871fa",
        BASE+"continue_length_filtered.py":"8d7159c1f2f0a17d1fcd4907cfe0241e8aa442b1",
        BASE+"longcompatible_nfa.py":"a312eea46b0e49feade40729b88bbafc4f9330cf",
        BASE+"nfa_quotient.py":"986cd2a6bea52e6ff571bb39d43771286009c8ef",
        ".github/workflows/direct196-b9-guard-e764.yml":"1d5df94c0485a303b8bbb7785226b64457cadeab",
    }
    for name,pin in fixed.items():assert pins["files"][name]==pin
    worker=z.read("SOURCE/"+BASE+"guard_b_depth9.py").decode()
    assert "core.preimage_nfa=forbidden" in worker
    assert ".preimage_nfa(" not in worker
    assert 'saved["construction_complete"]=True' in worker
    assert 'saved["verification_cursor"]=i' in worker
    guard_raw=z.read("FwdW3_guard.json")
    assert sha(guard_raw)==GUARD_SHA
    assert guard_raw==z.read("SOURCE/"+BASE+"FwdW3_guard.json")
    guard=json.loads(guard_raw);allowed=check_guard(z,guard)
    source_outer=a.input_archive.read_bytes();assert sha(source_outer)==INPUT_SHA
    soz=safezip(source_outer);assert soz.namelist()==["length_filtered_results.zip"]
    source_inner=soz.read("length_filtered_results.zip")
    assert sha(source_inner)==INPUT_INNER_SHA
    sz=safezip(source_inner)
    copied={
        "source_B_STATUS.json":"B/STATUS.json",
        "source_B9_nfa.json.gz":"B/depth_9_nfa_quotient.json.gz",
        "source_B9_quotient_certificate.json.gz":"B/depth_9_nfa_quotient_certificate.json.gz",
    }
    for dest,src in copied.items():assert z.read(dest)==sz.read(src)
    old=json.loads(z.read("source_B_STATUS.json"))
    assert old["status"]=="UNKNOWN_RESOURCE_CAP"
    assert old["limits_per_family"]==LIMITS
    packed=z.read("source_B9_nfa.json.gz");assert sha(packed)==NFA_GZIP_SHA
    source_raw=gzip.decompress(packed);assert sha(source_raw)==NFA_JSON_SHA
    source=json.loads(source_raw);assert nfa(source)==(10985,36446)
    assert max(len(ds) for row in source["table"] for ds in row)==2
    assert sum(len(ds) for ds in source["table"][source["initial"]])==3
    status=json.loads(z.read("STATUS.json"))
    assert status==m["worker_status"]
    assert status["checkout"]==a.expected_head
    assert status["status"]=="UNKNOWN_RESOURCE_CAP"
    assert status["family"]=="B" and status["inverse_depth"]==9
    assert status["new_preimage_calls"]==0
    assert status["earlier_layers_repeated"] is False
    assert status["closure_recomputed"] is False
    assert status["original_limits"]==LIMITS
    assert status["source_outer_sha256"]==INPUT_SHA
    assert status["source_inner_sha256"]==INPUT_INNER_SHA
    assert status["source_nfa_gzip_sha256"]==NFA_GZIP_SHA
    assert status["source_nfa_json_sha256"]==NFA_JSON_SHA
    assert status["guard_sha256"]==GUARD_SHA
    assert status["guard_source_pins"]==guard["source_pins"]
    assert status["prior_total_seconds_charged"]==old["total_elapsed_seconds"]
    assert status["prior_layer_seconds_charged"]==(
        old["total_elapsed_seconds"]-old["filter_summary"]["elapsed_seconds"])
    assert status["prior_total_seconds_charged"]<=status["total_charged_seconds"]<120
    assert status["prior_layer_seconds_charged"]<=status["layer_charged_seconds"]<30
    assert status["stop"]==dict(reason="DFA subset cap",phase="subset construction",partial_preserved=True)

    records={}
    for r in status["artifacts"]:
        packed=z.read(r["file"]);raw=gzip.decompress(packed)
        assert len(packed)==r["gzip_bytes"] and sha(packed)==r["gzip_sha256"]
        assert len(raw)==r["json_bytes"] and sha(raw)==r["json_sha256"]
        records[r["file"]]=json.loads(raw)
    expected={
        "guard_product.json.gz","guard_unrolling_contract.json.gz",
        "guard_trimmed.json.gz","original_partial_subset_construction.json.gz",
        "guard_quotient_certificate.json.gz","guard_quotient.json.gz",
        "guard_partial_subset_construction.json.gz",
    }
    assert set(records)==expected
    assert {n for n in z.namelist() if n.endswith(".json.gz")}==expected|{
        "source_B9_nfa.json.gz","source_B9_quotient_certificate.json.gz"}
    product=records["guard_product.json.gz"]
    contract=records["guard_unrolling_contract.json.gz"]
    checked_product=product_contract(source,product,contract,allowed)
    assert status["guard_product_summary"]=={
        k:checked_product[k] for k in ("native_states","pending_states","labelled_edges")}
    trimmed=trim(product,records["guard_trimmed.json.gz"])
    quotient=records["guard_quotient.json.gz"]
    certificate=records["guard_quotient_certificate.json.gz"]
    nquotient(trimmed,quotient,certificate)
    assert len(quotient["states"])<len(trimmed["states"])
    original_cursor=subset_cap_check(
        trimmed,records["original_partial_subset_construction.json.gz"])
    reduced_cursor=subset_cap_check(
        quotient,records["guard_partial_subset_construction.json.gz"])
    ntrim,etrim=nfa(trimmed);nquot,equot=nfa(quotient)
    assert certificate["labelled_edges"]==equot
    result={
        "audit_status":"PASS_SAVED_SOURCE_AND_FINITE_CONTRACT_READBACK",
        "worker_status":status["status"],"source_commit":a.expected_head,
        "outer_zip":{"bytes":len(outer),"sha256":sha(outer),"git_blob":git(outer)},
        "inner_zip":{"bytes":len(inner),"sha256":sha(inner)},
        "manifest_sha256":sha(manifest_raw),
        "published_source_pins_sha256":sha(pins_raw),
        "archive_members":len(z.namelist()),
        "published_source_files_checked":len(m["source_files"]),
        "recorded_compressed_outputs_checked":len(records),
        "corrected_workflow_blob":fixed[".github/workflows/direct196-b9-guard-e764.yml"],
        "source_guard":{
            "keys":len(allowed),"source_pin_count":len(guard["source_pins"]),
            "ordered_tree_and_base19_marker_encoding_checked":True,
            "closure_recomputed":False},
        "original_input":{"source_nfa_states":10985,"source_nfa_edges":36446,
            "selected_inputs_byte_identical":True,
            "old_inverse_layers_or_quotient_recomputed":False},
        "guard_product":checked_product,
        "trim":{"states":ntrim,"labelled_edges":etrim,"exact_coaccessibility_checked":True,
            "nonempty_complete_guarded_nfa":bool(trimmed["finals"])},
        "exact_quotient":{"states":nquot,"labelled_edges":equot,
            "every_representative_lifts_each_labelled_edge":True,"final_uniformity_checked":True},
        "original_subset_cursor":original_cursor,
        "quotient_subset_cursor":reduced_cursor,
        "limits":LIMITS,
        "prior_total_seconds_charged":status["prior_total_seconds_charged"],
        "prior_layer_seconds_charged":status["prior_layer_seconds_charged"],
        "total_charged_seconds":status["total_charged_seconds"],
        "layer_charged_seconds":status["layer_charged_seconds"],
        "new_preimage_calls_reported":0,
        "source_bound_inverse_entry_point_forbidden":True,
        "unrolling_timeout_fallback":"Pinned final worker retains the full table plus verification cursor; this fallback was not exercised in this run.",
        "audit_operations":"Read saved edges, mappings, keys and cursors only. No transducer inverse, product automaton, subset state, quotient or prior layer was regenerated.",
        "scope":"Numerical finite-contract readback only, not a Lean kernel certificate or a runtime profiler. UNKNOWN remains the worker result for determinization. A surviving complete coaccessible NFA is computational nonemptiness evidence only; no actual196 realization, ordinary exclusion or P196 conclusion is inferred.",
    }
    a.out.parent.mkdir(parents=True,exist_ok=True)
    raw=(json.dumps(result,indent=2)+"\n").encode();a.out.write_bytes(raw)
    print(json.dumps(result,indent=2))

if __name__=="__main__":main()

