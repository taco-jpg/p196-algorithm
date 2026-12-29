#!/usr/bin/env python3
"""Independent metadata/source review. No proof, network, or object codec."""
from pathlib import Path
import argparse,hashlib,json,re

def data(v): return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def pin(v):
    if isinstance(v,str): v=v.encode()
    return dict(blob=hashlib.sha1(b"blob "+str(len(v)).encode()+b"\0"+v).hexdigest(),sha256=hashlib.sha256(v).hexdigest(),bytes=len(v))
def cut(s,a,b): return s.encode("utf-16-le")[2*a:2*b].decode("utf-16-le")
def headers(s):
    ms=list(re.finditer(r"^(?:private )?(?:theorem|def|structure|inductive)\s+(\w+)",s,re.M)); out={}
    for j,m in enumerate(ms):
        x=s[m.start():ms[j+1].start() if j+1<len(ms) else len(s)]
        out[m.group(1)]=x.split(":=",1)[0].rstrip()
    return out

def build(cfg,o,physical):
    api,cl,I=o["api"],o["closure"],o["inputs"]
    g,p,s=json.loads(I["gate"]),json.loads(I["plan"]),I["source"]
    checks=[]
    def ck(label,ok): checks.append(dict(name=label,status="PASS" if ok else "FAIL"))
    ck("independently pinned current source",pin(s)==cfg["source"]==api["source"]==g["source"])
    ck("independently pinned gate",pin(I["gate"])==cfg["gate"]==api["closed_own_gate"])
    ck("complete source",api["complete_source"]==s)
    ck("exact raw object",g["object"]==cfg["object"])
    ck("native pass",g["status"]=="PASSED")
    ck("historical interrupted014 remains unknown",g["original_gate014"]=="UNKNOWN_UNRECOVERED")
    ck("historical interrupted020 remains unknown",g["original_gate020"]=="UNKNOWN_UNRECOVERED" and api["original_gate020"]=="UNKNOWN_UNRECOVERED")
    ck("current checkpoint159 is additive",api["checkpoint_membership"]=="CP159")
    ck("exact current parent source",pin(I["parentSource"])==cfg["parent_source"])
    ck("exact current parent native gate",pin(I["parentGate"])==cfg["parent_gate"])
    ck("exact current parent peer",pin(I["parentPeer"])==cfg["parent_peer"])
    peer=json.loads(I["parentPeer"])
    ck("parent peer binds current parent",peer["source"]==cfg["parent_source"] and peer["gate"]==cfg["parent_gate"] and peer["status"]=="COMPLETE_CURRENT_SOURCE_PASS")
    ck("prior root gloss erratum retained",pin(I["parentErratum"])==cfg["parent_erratum"])
    snapshot=json.loads(I["freshInputSnapshot"])
    ck("fresh snapshot exact candidate",snapshot["status"]=="PASS" and snapshot["source"]==cfg["source"])
    ck("fresh snapshot parent count",snapshot["parents"]==len(snapshot["rows"])==cfg["expected"]["nodes"]-1)
    ck("fresh snapshot no parent proof or codec",snapshot["parent_codecs"]==snapshot["parent_proofs"]==0)
    ck("original preexecution snapshot remains preexecution",snapshot["native_gate022"]=="NOT_STARTED")
    ck("frozen snapshot manifest exact",snapshot["manifest"]==pin(I["frozenClosure"]))
    forward=json.loads(I["forwardSetReport"])
    ck("two original forward set observations retained",[r["word"] for r in forward["results"]]==[[5,1,18],[5,6,8]] and all(r["lookup"]=={"some":0} for r in forward["results"]))
    ck("original forward report identity",pin(I["forwardSetReport"])==cfg["forward_set_report"])

    ck("no parent native repetitions",g["parent_rebuilds"]==g["prior_proof_replays"]==0)
    ck("same object unchanged",g["same_object_unchanged"] and g["input_objects_unchanged"])
    ck("three native stages",[x["name"] for x in g["stages"]]==["strict-build","official-replay","imported-audit"])
    for st in g["stages"]:
        ck("native success "+st["name"],st["status"]=="passed" and st["exit_code"]==0 and not st["wall_timeout"])
    ck("strict warnings are errors","-DwarningAsError=true" in g["stages"][0]["command"])
    ck("audit warnings are errors","-DwarningAsError=true" in g["stages"][2]["command"])
    ck("compiler identity",g["compiler"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023")
    ck("checker identity",g["checker"]["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9")
    ck("checker revision",g["checker"]["commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f")
    for role,want in api["complete_input_pins"].items(): ck("input "+role,pin(I[role])==want)
    ck("all complete inputs",len(I)==len(api["complete_input_pins"])==cfg["expected"]["inputs"])
    ck("complete native plan",p==api["complete_current_native_plan"] and pin(I["plan"])==g["plan"])
    ck("driver pin",pin(I["driver"])==g["driver"])
    for role,st in zip(["strictStage","replayStage","auditStage"],g["stages"]): ck(role,json.loads(I[role])==st)
    for role,st in zip(["strictLog","replayLog","importedLog"],g["stages"]): ck(role,pin(I[role])==st["log_pin"])
    ns=re.search(r"^namespace (\S+)",s,re.M).group(1)
    names=[ns+"."+x for x in re.findall(r"^theorem\s+(\w+)",s,re.M)]
    prints=[ns+"."+x for x in re.findall(r"^#print axioms\s+(\w+)",s,re.M)]
    ck("exact public endpoints",names==prints==g["endpoints"]==api["endpoints"] and len(names)==cfg["expected"]["public_endpoints"])
    ck("complete declarations",len(api["complete_declarations"])==cfg["expected"]["declarations"])
    ck("all declarations independently scoped",[x["declaration"] for x in cfg["mathematical_dispositions"]]==list(headers(s)))
    for d in api["complete_declarations"]:
        ck("own full span "+d["name"],cut(s,d["start"],d["end"])==d["body"] and pin(d["body"])==d["span_pin"])
        ck("own span source "+d["name"],d["source"]==cfg["source"])
    code=re.sub(r"--[^\n]*","",re.sub(r"/-.*?-/","",s,flags=re.S))
    ck("no placeholders or new axioms",not re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s",code,re.M))
    allow={"propext","Classical.choice","Quot.sound"}
    for name in names: ck("allowed imported axioms "+name,name in g["imported_axioms"] and set(g["imported_axioms"][name])<=allow)
    ck("all endpoints audited",set(g["imported_axioms"])==set(names))
    ck("build and imported axioms identical",g["build_axioms"]==g["imported_axioms"])
    if "postbuildParserQualification" in I:
        pq=json.loads(I["postbuildParserQualification"])
        ck("exact original parser log",pin(I["strictLog"])==pq["original_strict_log"])
        ck("exact normalized parser log",pin(I["normalizedStrictLog"])==pq["normalized_strict_log"])
        ck("one observed profiler fragment",I["strictLog"].count(pq["before_fragment"])==pq["exact_occurrences"]==1)
        ck("only observed profiler fragment removed",I["strictLog"].replace(pq["before_fragment"],pq["after_fragment"])==I["normalizedStrictLog"])
        ck("original parser state preserved",pin(I["preParserGateState"])==pq["original_gate_state"] and json.loads(I["preParserGateState"])["status"]=="RUNNING")
        ck("strict compilation not repeated",g["strict_compilation_repeated"] is False and pq["strict_compilation_repeated"] is False)
        ck("parser repair leaves source",pq["source_changed"] is False)
        ck("all normalized expected names",pq["complete_expected_names"]==names)
    rows={r["module"]:r for r in cl["rows"]}
    frozen={r["module"]:r for r in json.loads(I["frozenClosure"])["rows"]}
    ck("distinct current nodes",len(rows)==len(cl["rows"])==cfg["expected"]["nodes"])
    ck("root pair",rows[cfg["module"]]["source"]==cfg["source"] and rows[cfg["module"]]["object"]==cfg["object"])
    parents=set(rows)-{cfg["module"]}
    ck("same frozen parent set",parents==set(frozen)-{cfg["module"]})
    for n in sorted(parents): ck("unchanged parent "+n,all(rows[n][k]==frozen[n][k] for k in ["source","object","imports"]))
    order={n:j for j,n in enumerate(cl["topological_order"])}
    ck("complete topological order",set(order)==set(rows) and len(cl["topological_order"])==len(rows))
    for n,r in rows.items():
        for dep in r["imports"]:
            if dep.startswith("P196."): ck("edge "+n+" -> "+dep,dep in order and order[dep]<order[n])
    docs=api["complete_invoked_defining_documents"]
    for n,d in docs.items(): ck("complete defining document "+n,pin(d["complete_source"])==d["source"]==rows[n]["source"])
    for d in api["complete_invoked_defining_interfaces"]:
        source=docs[d["module"]]["complete_source"]
        ck("complete inherited span "+d["module"]+"."+d["name"],cut(source,d["start"],d["end"])==d["body"] and pin(d["body"])==d["span_pin"])
    history=json.loads(I["failedHistory"]); deltas=json.loads(I["sourceDelta"])
    ck("all failure records",len(history)==cfg["expected"]["failures"])
    ck("all repair records",len(deltas)==cfg["expected"]["deltas"])
    for n,h in enumerate(history):
        ck("failed status "+str(n),h["status"]=="FAILED_STRICT")
        for role,t in h["complete_texts"].items(): ck("failed complete text "+str(n)+":"+role,pin(t)==h["pins"][role])
    for n,d in enumerate(deltas):
        ck("delta before "+str(n),pin(d["complete_before"])==d["before"])
        ck("delta after "+str(n),pin(d["complete_after"])==d["after"])
        text=d["complete_before"]
        for j,e in enumerate(d["edits"]):
            label=str(n)+":"+str(j)
            ck("delta site "+label,e["before"] in text)
            if "occurrences" in e: ck("delta occurrence count "+label,text.count(e["before"])==e["occurrences"])
            text=text.replace(e["before"],e["after"])
        ck("whole reversible delta "+str(n),text==d["complete_after"])
        ck("unchanged headers "+str(n),headers(d["complete_before"])==headers(d["complete_after"])==headers(s))
    if deltas:
        ck("original source pin",deltas[0]["before"]==cfg["original_source"])
        ck("repair chain",all(a["after"]==b["before"] for a,b in zip(deltas,deltas[1:])) and deltas[-1]["after"]==cfg["source"])
    else:
        ck("unchanged original candidate source pin",cfg["original_source"]==cfg["source"]==pin(s))
        ck("fresh attempt has no fabricated source repair",cfg["expected"]["deltas"]==0 and history==[])
    quals=[]
    for q in cfg["metadata_qualifications"]:
        d=next(x for x in api["complete_invoked_defining_interfaces"] if x["module"]==q["module"] and x["name"]==q["name"])
        clean=d["body"].split("\n\n/--",1)[0].rstrip()+"\n"
        ck("qualified header "+q["module"]+"."+q["name"],d["body"].startswith(q["correct_header"]+"\n"))
        quals.append(dict(**q,original_header=d["header"],original_span=d["body"],original_span_pin=d["span_pin"],correct_complete_declaration=clean,correct_span_pin=pin(clean),reason=cfg["qualification_reason"]))
    ck("current physical pairs",len(physical["rows"])==cfg["expected"]["nodes"])
    for r in physical["rows"]:
        want=rows[r["module"]]
        ck("physical source "+r["module"],r["source"]==want["source"])
        ck("physical object "+r["module"],r["object"]==want["object"])
        ck("stable read "+r["module"],r["stable"])
    failed=sum(c["status"]!="PASS" for c in checks)
    review=dict(schema="p196.cp159.ten-three-sixteen.root-peer.v1",reviewer="root",module=cfg["module"],source=cfg["source"],object=cfg["object"],gate=cfg["gate"],
        status=("COMPLETE_CURRENT_SOURCE_PASS_WITH_ADDITIVE_METADATA_QUALIFICATION" if quals else "COMPLETE_CURRENT_SOURCE_PASS") if not failed else "FAILED_DATA_REVIEW",
        counts=dict(data=len(checks),failed=failed,mathematical_dispositions=len(cfg["mathematical_dispositions"]),public_endpoints=len(names),metadata_qualifications=len(quals)),
        mathematical_dispositions=cfg["mathematical_dispositions"],metadata_qualifications=quals,scope=cfg["scope"])
    bindings=dict(schema="p196.cp159.ten-three-sixteen.root-peer-bindings.v1",complete_author_api=api,complete_current_closure=cl,complete_native_gate=g,complete_failure_history=history,physical=physical,configuration=cfg)
    return dict(checks=checks,review=review,bindings=bindings)

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--author",required=True);ap.add_argument("--out",required=True);ap.add_argument("--native",required=True);args=ap.parse_args()
    out=Path(args.out);out.mkdir(parents=True,exist_ok=True);cfg=json.loads((out/"configuration.json").read_text());author=Path(args.author)
    original={}; identities={}
    for n,want in cfg["input_files"].items():
        names=cfg["author_filenames"][n]
        if isinstance(names,list):
            pieces=[]
            for name,expected in zip(names,cfg["input_part_pins"][n],strict=True):
                piece=(author/name).read_bytes();assert pin(piece)==expected,name;pieces.append(piece)
            b=b"".join(pieces)
        else:b=(author/names).read_bytes()
        assert pin(b)==want,n
        original[n]=json.loads(b);identities[n]=pin(b)
    native=Path(args.native);physical=dict(schema="p196.cp159.ten-three-sixteen.physical.v1",rows=[],native_invocations=0,object_codecs=0)
    for row in original["closure"]["rows"]:
        rel=row["module"].replace(".","/"); ps=[native/"sources"/(rel+".lean"),native/"lib"/(rel+".olean")]; hashes=[]; stable=True
        for p in ps:
            a=p.stat();b=p.read_bytes();c=p.stat();hashes.append(pin(b));stable &= (a.st_size,a.st_mtime_ns)==(c.st_size,c.st_mtime_ns)
        physical["rows"].append(dict(module=row["module"],source=hashes[0],object=hashes[1],stable=stable))
    (out/"physical.json").write_bytes(data(physical))
    result=build(cfg,original,physical); again=build(cfg,original,physical)
    repro=dict(schema="p196.cp159.ten-three-sixteen.root-peer-reproduction.v1",inputs=identities,configuration=pin((out/"configuration.json").read_bytes()),helper=pin(Path(__file__).read_bytes()),physical=pin(data(physical)),outputs={},complete_byte_reproduction=[],native_invocations=0,object_codecs=0)
    for n,v in result.items():
        b=data(v);assert b==data(again[n]),n;(out/(n+".json")).write_bytes(b);repro["outputs"][n]=pin(b);repro["complete_byte_reproduction"].append(n)
    (out/"reproduction.json").write_bytes(data(repro))
    print(json.dumps(dict(status=result["review"]["status"],counts=result["review"]["counts"],outputs=repro["outputs"])))
    assert result["review"]["counts"]["failed"]==0
if __name__=="__main__":main()


