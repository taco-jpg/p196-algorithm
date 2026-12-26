#!/usr/bin/env python3
"""Independent fixed-six controller review: Python data/AST only.

Only immutable proposal/predecessor JSON inputs are read. Production main,
Lean, replay, network, provider originals, old object bodies and Git mutation
are excluded. Expected binary-copy serialization is explicitly a model.
"""
import argparse, ast, copy, hashlib, json, os, re, socket, subprocess, types
from pathlib import Path, PurePosixPath
import urllib.request

CURRENT={"bytes":10135868,"sha256":"08478465636b32c4420ce4042243aad6fff5c2a351ee4d450bbe422a694dcc81","git_blob":"98c605b1850857243d7486e12203bad3c174acb7"}
BASELINE={"bytes":8375681,"sha256":"3cd799ca4453cffe01cdff68c530db1dc07076d11bc958332258b4d4948662bc","git_blob":"e0be7bfe73ebedf459e952455788462c3851478a"}
TREE="b8108715b5073c9641f031bedf8b92d74672185c"
BASE_CANDIDATE="799911bc97ea9d428eddb8b3d1d2a620ed9ce867"
BASE_DIR="research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224"
PRIMARY="12f9b046bdc586af0f6b0376bbeae8983007a561"
ROOT_ADMISSION="196ca5ea8c3d57516b86449293795b2a29535df8"
PEER="58098c6630a3bea698ee3cc8ea657f9962cb171b"
BRANCH="research/serotine91-mirrored-boundary-six-verify-20261224"
DIRECTORY="research/checkpoints/serotine91-mirrored-boundary-six-verification-20261224"
WORKFLOW=".github/workflows/serotine91-mirrored-boundary-six.yml"
P="P196.Direct196Nongrowth."
STEMS=["ElevenFiveFourMirroredThirteenFollowing","ElevenFiveFourMirroredZeroNineBoundary","ElevenFiveFourMirroredZeroOneOneNoTwelve","ElevenFiveFourMirroredOneOneOneFourteen","ElevenFiveFourMirroredZeroOneOneNoTen","ElevenFiveFourMirroredZeroOneOneComplete"]
MODULES=[P+x for x in STEMS]; COUNTS=[2,3,2,3,2,3]
OLD=["P196.Foundations.LychrelDigitSums"]+[P+x for x in ["ElevenFiveFourMirroredInletCore","ElevenFiveFourMirroredFourNineInlet","ElevenFiveFourMirroredSevenFiveReturn","ElevenFiveFourMirroredPairedFirstExit"]]
SCOPE={"new_module_count":6,"new_endpoint_count":15,"new_native_processes":18,"old_module_count":5,"old_native_processes":0,"project_import_closure_count":11}
PACKETS=["2b0c521f538a53fd682a82cb64cc3da38a3a12bd","81f81d3691ea590ef874f634d5f014f4afa05452","9c9324735832597075b1cafac0d61316298f13dc","134f080cf1603e680d61944ec45006214304e8c8","458a32ad75472b87043a6c0bd471534b069ba9fc","0cb50233e445ab24c8fc8d574de1ff0d1a49d4c6"]
SOURCES=["70887184fa0445705cac62fc5ca9dbc5595e802a67d2c8a9525e755aac282b4a","0afebc751238946cefcb15977eef574aba0b5ff9d880d8f88efaa1fc080894d0","eaaa0df8aecea0f122dfad1cabfe6f796da403b4698c4f5450e40dcd926f82aa","586de5b8e6a68a11164d6dc6e5f1f6a75ef655f8229ee75d6b51c7a4ff5cd99d","7f0c931eba1d358784b64334ff3593b0d73a03bfb1ecf9629272e925aafde7f8","5bb9770684691e9592083de4dd3e636bf8372aca9d7b1bee00ea2a5c18ca4ae9"]
AUDITS=["b53a6d049fda45bed3970383f3e6839a8dc1fa26f104d5bd653960c1caf0d5f4","66dfb63b912a9d4cb25d17c65faaf89b35f90fe31603a8b2d7f17a8bcfabab3e","2682264add7bc313f93c09931bb54642c7228c8722c30b1334d5523efed1f00c","abdaa7ccd33f7890cc0261cb35129ee5607fd5de443923290df3831ced84331d","4459e591136ee2351df6ce80233c5ab2e0b5ccfe2c831232bbc065f6ebcc016d","4fda32c8332f6090b2aa20d5db25ca778dd3892510ae9e01f1fb255dfb61090a"]
CODE=["paired_terminal_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","accepted_generic_contexts.py","e17_context_binding.py","accepted_six_contexts.py","first_exit_context_binding.py"]

def dump(v): return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def pin(v):
    if isinstance(v,str): v=v.encode()
    assert isinstance(v,bytes)
    return {"bytes":len(v),"sha256":hashlib.sha256(v).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(v)).encode()+b"\0"+v).hexdigest()}
def shape(v): return {k:v[k] for k in ("bytes","sha256","git_blob")}
def at(v,ptr):
    for k in ptr: v=v[k]
    return v
def spans(v):
    if isinstance(v,bytes): v=v.decode()
    ls=v.splitlines(True)
    return {n.name:"".join(ls[n.lineno-1:n.end_lineno]).encode() for n in ast.parse(v).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef))}
def tree_of(entries):
    root={};trees={}
    for path,item in entries.items():
        parts=path.split("/");assert all(x not in ("",".","..") for x in parts)
        d=root
        for part in parts[:-1]:d=d.setdefault(part,{})
        assert parts[-1] not in d;d[parts[-1]]=item["git_blob"]
    def enc(d,path):
        rows=[]
        for name,v in d.items():
            isdir=isinstance(v,dict);h=enc(v,path+name+"/") if isdir else v
            rows.append(((name+("/" if isdir else "")).encode(),b"40000" if isdir else b"100644",name.encode(),h))
        raw=b"".join(mode+b" "+name+b"\0"+bytes.fromhex(h) for _,mode,name,h in sorted(rows))
        h=hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest();trees[path.rstrip("/")]=h;return h
    return enc(root,""),trees
class Review:
    def __init__(self):self.checks=[];self.rejections=[]
    def ck(self,name,ok,evidence=None):
        if not ok:raise AssertionError(name)
        row={"name":name,"result":"PASS"}
        if evidence is not None:row["evidence"]=evidence
        self.checks.append(row)
    def reject(self,name,action,expected=None,qualification="unaltered production guard"):
        try:action()
        except (ValueError,TypeError,KeyError,AssertionError) as e:
            if expected is not None and expected not in str(e):raise AssertionError(name+": unexpected rejection: "+str(e))
            self.rejections.append({"name":name,"result":"REJECTED","exception":type(e).__name__,"message":str(e),"qualification":qualification});return
        raise AssertionError(name+": invalid fixture accepted")
class Fence:
    def __enter__(self):
        self.saved=[];self.attempts=[]
        def deny(*a,**k):self.attempts.append("process/network entry");raise RuntimeError("Data review forbids native/network")
        for obj,key in [(subprocess,"Popen"),(subprocess,"run"),(subprocess,"call"),(subprocess,"check_call"),(subprocess,"check_output"),(os,"system"),(socket,"socket"),(urllib.request,"urlopen")]:
            self.saved.append((obj,key,getattr(obj,key)));setattr(obj,key,deny)
        return self
    def __exit__(self,*a):
        for obj,key,v in self.saved:setattr(obj,key,v)
def load(name,raw):
    module=types.ModuleType("independent_six_"+name.replace(".","_"));module.__file__=name
    exec(compile(ast.parse(raw,filename=name),name,"exec"),module.__dict__);return module

def review(raw,oldraw):
    r=Review();ck=r.ck
    ck("Whole current proposal",pin(raw)==CURRENT,CURRENT);ck("Whole accepted predecessor proposal",pin(oldraw)==BASELINE,BASELINE)
    p=json.loads(raw);b=json.loads(oldraw);f={n:x["content"].encode() for n,x in p["files"].items()}
    ck("Inactive schema/status",p["schema"]=="p196-mirrored-boundary-six-controller-ready-v1" and p["status"]=="AUTHOR_DATA_VALIDATED_INACTIVE_INDEPENDENT_REVIEW_REQUIRED")
    ck("Exact fixed scope",p["scope"]==SCOPE,SCOPE)
    ck("Branch/directory/workflow/primary",[p["branch"],p["directory"],p["workflow_path"],p["required_primary_parent"]]==[BRANCH,DIRECTORY,WORKFLOW,PRIMARY])
    ck("No candidate/ref/activation claim",p["publication"]=={"candidate":None,"ref_action":False,"activation":False,"review_metadata_outside_strict_payload":True})
    ck("116 current leaves",len(f)==p["payload_file_count"]==116)
    for n,item in p["files"].items():
        ck("Payload full bytes: "+n,pin(f[n])==shape(item),shape(item))
        ck("Safe regular member: "+n,item["mode"]=="100644" and item["type"]=="blob" and not n.startswith("/") and all(x not in ("",".","..") for x in n.split("/")))
    tree,trees=tree_of(p["files"])
    ck("Independent complete Git tree",tree==p["payload_tree"]==TREE)
    ck("All 42 directory identities",trees==p["trees"] and len(trees)==p["payload_tree_count"]==42)
    manifest=json.loads(f["payload_manifest.json"])
    ck("Exact manifest identity",pin(f["payload_manifest.json"])==p["manifest"])
    ck("Strict manifest membership",set(manifest["files"])==set(f)-{"payload_manifest.json"})
    ck("Manifest scope/branch/schema",manifest["schema"]=="p196-mirrored-boundary-six-payload-v1" and manifest["scope"]==SCOPE and manifest["branch"]==BRANCH)
    for n,item in manifest["files"].items():ck("Manifest immutable member: "+n,item=={k:pin(f[n])[k] for k in ("bytes","sha256")})
    for key,n in [("prepared_control","PREPARED_CONTROL.json"),("source_authorities","SOURCE_AUTHORITIES.json"),("accepted_imports","ACCEPTED_IMPORTS.json"),("expected_acceptance_context","EXPECTED_ACCEPTANCE_CONTEXT.json")]:ck("Whole binding: "+key,shape(p[key])==pin(f[n]))
    retention=json.loads(f["BASELINE_RETENTION.json"])
    ck("All 491 prior members retained",set(retention["files"])==set(b["files"]) and retention["original_payload_file_count"]==len(b["files"])==491)
    inline=0
    for n,item in b["files"].items():
        record=retention["files"][n]
        ck("Prior identity: "+n,record["pin"]==shape(item))
        ck("Prior candidate origin: "+n,record["origin"]=={"commit":BASE_CANDIDATE,"directory":BASE_DIR,"path":n})
        ck("Honest prior body qualification: "+n,record["inline_body_in_reproduction"]==("content" in item))
        if "content" in item:inline+=1;ck("Prior raw inline bytes: "+n,pin(item["content"])==shape(item))
    ck("Exactly 156 inline prior bodies; other references not freshly read",inline==156)
    delta=json.loads(f["CONTROLLER_DELTA.json"]);recipe_counts={}
    recipes=["source_authority_binding.py","paired_terminal_gate.py","prepare_paired_terminal.py","export_console_evidence.py","save_job_outcomes.py","workflow.template.yml"]
    ck("Six complete reversible recipes",list(delta["recipes"])==recipes)
    for n,recipe in delta["recipes"].items():
        old=b["files"][n]["content"];new=f[n].decode()
        ck("Whole historical body: "+n,f["history/generic3-r1/"+n]==old.encode())
        ck("Recipe source/result pins: "+n,pin(old)==recipe["original"] and pin(new)==recipe["current"])
        forward=old
        for i,e in reversed(list(enumerate(recipe["edits"]))):
            off=e["original_offset"];ck("Forward exact span %s/%d"%(n,i),forward[off:off+len(e["before"])]==e["before"]);forward=forward[:off]+e["after"]+forward[off+len(e["before"]):]
        ck("Whole forward reproduction: "+n,forward==new)
        inverse=new
        for i,e in reversed(list(enumerate(recipe["edits"]))):
            off=e["current_offset"];ck("Inverse exact span %s/%d"%(n,i),inverse[off:off+len(e["after"])]==e["after"]);inverse=inverse[:off]+e["before"]+inverse[off+len(e["after"]):]
        ck("Whole inverse reproduction: "+n,inverse==old);recipe_counts[n]=len(recipe["edits"])
    for n in ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","accepted_generic_contexts.py","e17_context_binding.py"]:ck("Whole accepted executable exact: "+n,f[n]==b["files"][n]["content"].encode())
    ck("Only two new data adapters",delta["new_data_only_adapters"]==["accepted_six_contexts.py","first_exit_context_binding.py"])
    function_inventory={}
    for n,v in f.items():
        if n.endswith(".py") and "/" not in n:compile(ast.parse(v,filename=n),n,"exec");function_inventory[n]=list(spans(v));ck("Real Python AST syntax: "+n,True)
    for item in delta["unchanged_function_spans"]:
        n,key=item["file"],item["function"];a=spans(f[n])[key];z=spans(b["files"][n]["content"])[key]
        ck("Unchanged function %s:%s"%(n,key),a==z and pin(a)==item["pin"])
    ck("78 exact inherited spans",len(delta["unchanged_function_spans"])==78)
    allowed={"paired_terminal_gate.py":{"main"},"prepare_paired_terminal.py":{"main"},"source_authority_binding.py":{"validate_sources","expected_audit"},"export_console_evidence.py":set(),"save_job_outcomes.py":{"main"}}
    for n,changes in allowed.items():
        a=spans(f[n]);z=spans(b["files"][n]["content"]);ck("No added/deleted inherited functions: "+n,set(a)==set(z));changed={k for k in a if a[k]!=z[k]};ck("Bounded function changes: "+n,changed<=changes,sorted(changed))
    ck("Outcome recorder changes only schema literal",f["save_job_outcomes.py"].decode().replace("p196-mirrored-boundary-six-original-job-outcomes-v1","p196-mirrored-paired-terminal-original-job-outcomes-v1")==b["files"]["save_job_outcomes.py"]["content"])
    start='            records.append(h.run_stage("compile",';end='            axioms = h.parse_axioms'
    a=f["paired_terminal_gate.py"].decode();z=b["files"]["paired_terminal_gate.py"]["content"];native=a[a.index(start):a.index(end)]
    ck("Exact accepted 686-byte native command block",native==z[z.index(start):z.index(end)] and pin(native)==delta["native_block"] and len(native.encode())==686)
    ck("Exact 2118-byte stage runner",pin(spans(f["successor_gate.py"])["run_stage"])==delta["run_stage"] and delta["run_stage"]["bytes"]==2118)
    for n in ["first_exit_context_binding.py","accepted_six_contexts.py"]:
        parsed=ast.parse(f[n]);imports=[x.name for node in parsed.body if isinstance(node,ast.Import) for x in node.names]
        ck("Data-only adapter imports: "+n,imports==["hashlib","json"] and not any(isinstance(x,ast.ImportFrom) for x in parsed.body))
        bad=[x for x in ast.walk(parsed) if isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id in {"open","exec","eval","compile","__import__"}]
        ck("No adapter I/O/dynamic execution primitive: "+n,not bad)
    spec=json.loads(f["input.json"]);authority=json.loads(f["SOURCE_AUTHORITIES.json"]);old=json.loads(f["ACCEPTED_IMPORTS.json"]);prior_spec=json.loads(f["PRIOR_ACCEPTED_IMPORTS.json"]);rows=spec["modules"]
    ck("Exact ordered six contracts",[x["module"] for x in rows]==MODULES and [len(x["endpoints"]) for x in rows]==COUNTS)
    ck("No later scope expansion",authority["module_order"]==MODULES and authority["endpoint_counts"]==COUNTS and len(authority["modules"])==6)
    ck("Exact semantic old order/scope",spec["semantic_old_order"]==old["semantic_order"]==OLD and spec["scope"]==SCOPE and not set(OLD)&set(MODULES))
    ck("Exact current authority pins",spec["accepted_imports"]["spec"]==pin(f["ACCEPTED_IMPORTS.json"]) and spec["source_authorities"]["spec"]==pin(f["SOURCE_AUTHORITIES.json"]))
    endpoints=[];review_ids=[]
    for i,(row,item) in enumerate(zip(rows,authority["modules"])):
        name=row["module"];ck("Current canonical row: "+name,item["module"]==name and item["canonical_row"]==row)
        for kind in ["packet","source","audit","metadata"]:ck("Exact %s body: %s"%(kind,name),pin(f[item[kind+"_file"]])==item[kind])
        ck("Previously reviewed frozen identities: "+name,item["packet"]["git_blob"]==PACKETS[i] and item["source"]["sha256"]==SOURCES[i] and item["audit"]["sha256"]==AUDITS[i])
        packet=json.loads(f[item["packet_file"]])
        for kind in ["source","audit"]:
            for ptr in item[kind+"_packet_body_pointers"]:ck("Exact %s packet pointer %s %s"%(kind,name,ptr),at(packet,ptr).encode()==f[item[kind+"_file"]])
        ck("Raw original metadata packet pointer: "+name,at(packet,item["metadata_packet_body_pointer"]).encode()==f[item["metadata_file"]])
        meta=json.loads(f[item["metadata_file"]]);ck("Metadata current source/audit identity: "+name,shape(meta["source"])==item["source"] and shape(meta["audit"])==item["audit"])
        audit=row["audit_header"]+"\n".join(row["type_examples"])+"\n"+"".join("#print axioms "+x+"\n" for x in row["endpoints"])
        ck("Complete literal audit renderer: "+name,audit.encode()==f[item["audit_file"]])
        ck("Complete batched examples and queries: "+name,row["audit_layout"]=="batched" and row["audit_query_order"]=="examples_then_queries" and len(row["type_examples"])==COUNTS[i] and len(re.findall(r"^#print axioms ",audit,re.M))==COUNTS[i])
        for ep,example in zip(row["endpoints"],row["type_examples"]):
            ck("Whole intended type retained: "+ep,ep in example and example.startswith("example") and ":= by" in example);endpoints.append({"module":name,"endpoint":ep,"type_example":example,"type_pin":pin(example)})
        for rev in item["reviews"]:
            rr=f[rev["file"]];doc=json.loads(rr);ck("Exact independent source report: "+name,pin(rr)==rev["pin"]);ck("Independent source verdict: "+name,at(doc,rev["status_pointer"])==rev["expected_status"])
            ck("Independent source identities: "+name,all(doc[k]==v for k,v in rev["identity_fields"].items()))
            checks=at(doc,rev["checks_pointer"]);findings=at(doc,rev["findings_pointer"]);fmt=rev["checks_format"]
            ck("Exact source review cardinalities: "+name,len(checks)==rev["declared_check_count"] and len(findings)==rev["declared_finding_count"])
            ck("All retained source checks pass: "+name,all(isinstance(x,str) and x for x in checks) if fmt["kind"]=="passing_check_name_strings" else all(x[fmt["field"]]==fmt["value"] for x in checks));review_ids.append(rev["pin"]["git_blob"])
    ck("15 distinct full endpoints and six distinct active source reports",len(endpoints)==len({x["endpoint"] for x in endpoints})==15 and len(review_ids)==len(set(review_ids))==6)
    context_doc=json.loads(f["FIRST_EXIT_ORIGINAL_CONTEXT.json"]);original={n:x["content"].encode() for n,x in context_doc["files"].items()}
    root=json.loads(original["ROOT_ADMISSION.json"]);peer=json.loads(original["INDEPENDENT_ORIGINAL_REVIEW.json"]);om=json.loads(original["CONSOLE_MEMBER_MANIFEST.json"])
    ck("Genuine separate Root admission196ca",pin(original["ROOT_ADMISSION.json"])["git_blob"]==ROOT_ADMISSION and root["status"]=="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT")
    ck("Original independent report remains pending-Root history",pin(original["INDEPENDENT_ORIGINAL_REVIEW.json"])["git_blob"]==PEER and peer["status"].endswith("PENDING_ROOT_ADMISSION"))
    ck("Only original index0 reused",context_doc["reuse_indices"]==[0] and context_doc["validation_only_indices"]==[1,2])
    ck("57 original texts plus three complete authorities",len(original)==60 and len(om["files"])==60)
    for n,item in context_doc["files"].items():
        ck("Embedded original/authority raw identity: "+n,pin(original[n])==shape(item))
        if n.startswith("r91-"):ck("Original manifest exact text: "+n,pin(original[n])==shape(om["files"][n]))
    ck("No old binary bodies embedded as context text",not any(n.endswith((".olean",".trace")) for n in original))
    locations={OLD[0]:("validation-sources/P196/Foundations/LychrelDigitSums.lean.txt",None),OLD[1]:("validation-sources/P196/Direct196Nongrowth/ElevenFiveFourMirroredInletCore.lean.txt",None),OLD[2]:("SUFFIX_ORIGINAL_CONTEXT.json",["files","original/r91-mirrored-physical-four-run/work/"+OLD[2].replace(".","/")+".lean","content"]),OLD[3]:("SUFFIX_ORIGINAL_CONTEXT.json",["files","original/r91-mirrored-physical-four-run/work/"+OLD[3].replace(".","/")+".lean","content"]),OLD[4]:("FIRST_EXIT_ORIGINAL_CONTEXT.json",["files","r91-mirrored-paired-terminal-run/work/"+OLD[4].replace(".","/")+".lean","content"])}
    old_sources={};source_locations={}
    for n,(filename,ptr) in locations.items():
        v=at(json.loads(f[filename]),ptr).encode() if ptr else f[filename];old_sources[n]=v;source_locations[n]={"file":filename,"pointer":ptr,"pin":pin(v)};ck("Actual old source from original text: "+n,pin(v)==shape(old["materials"][n]["material"][".lean"]))
    with Fence() as fence:
        engine=load("successor_gate.py",f["successor_gate.py"]);policy=load("lean_source.py",f["lean_source.py"])
        src=load("source_authority_binding.py",f["source_authority_binding.py"]);accepted=load("accepted_six_contexts.py",f["accepted_six_contexts.py"])
        first=load("first_exit_context_binding.py",f["first_exit_context_binding.py"]);prior=load("accepted_generic_contexts.py",f["accepted_generic_contexts.py"])
        base=load("accepted_context_binding.py",f["accepted_context_binding.py"]);e17=load("e17_context_binding.py",f["e17_context_binding.py"])
        driver=load("paired_terminal_gate.py",f["paired_terminal_gate.py"]);preparer=load("prepare_paired_terminal.py",f["prepare_paired_terminal.py"]);exporter=load("export_console_evidence.py",f["export_console_evidence.py"])
        ck("Actual production scope constants",driver.MODULES==preparer.MODULES==MODULES and driver.OLD_MODULES==preparer.OLD_MODULES==OLD and driver.BRANCH==preparer.BRANCH==BRANCH and driver.COUNTS==COUNTS)
        ck("Actual production frozen authority constants",driver.SOURCE_AUTHORITIES=={n:{k:spec["source_origins"][n][k] for k in ("packet_blob","review_blob","review_blobs")} for n in MODULES} and driver.BINDING_PINS["accepted_imports"]==pin(f["ACCEPTED_IMPORTS.json"]) and driver.BINDING_PINS["source_authorities"]==pin(f["SOURCE_AUTHORITIES.json"]))
        ck("Unchanged resource limits",engine.MEMORY==8589934592 and engine.SECONDS==1200 and engine.LIMITS=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200})
        ck("Exact standard logical axiom allowlist",engine.ALLOWED=={"propext","Classical.choice","Quot.sound"})
        source_receipt=src.validate_sources(authority,f,rows,spec["source_origins"],engine,policy)
        ck("Actual current source adapter passes full6/15/reviews6",source_receipt["module_count"]==6 and source_receipt["full_endpoint_count"]==15 and source_receipt["independent_review_record_count"]==6 and source_receipt["native_processes"]==0)
        evidence={n:f[n] for n in accepted.required_files(old)}
        validation=accepted.validate_contexts(old,evidence,engine,base,e17,prior,first)
        ck("Actual new composed context validator passes",validation["status"]=="EXACT_FIVE_ACCEPTED_IMPORT_CONTEXTS_VALIDATED_NO_NATIVE" and validation["semantic_old_modules"]==OLD and validation["native_processes"]==0)
        first_context=validation["first_exit_original_context"]
        ck("Whole original3/full4/old5 retained",first_context["original_full_endpoint_counts"]==[2,1,1] and first_context["original_text_count"]==57 and first_context["root_admission"]["git_blob"]==ROOT_ADMISSION)
        ck("Six validation-only modules not staged",len(validation["validation_only_modules"])==6 and not set(validation["validation_only_modules"])&set(OLD))
        for n in OLD[:-1]:ck("Exact prior supplier projection: "+n,old["materials"][n]==prior_spec["materials"][n] and old["dependencies"][n]==prior_spec["dependencies"][n])
        ck("FirstExit source/object from actual Root admission",old["materials"][OLD[-1]]["material"][".lean"]["git_blob"]==root["accepted_modules"][0]["source"]["git_blob"] and old["materials"][OLD[-1]]["material"][".olean"]["git_blob"]==root["accepted_modules"][0]["object"]["git_blob"])
        ck("Exact derived FirstExit dependency identity",old["dependencies"][OLD[-1]]==accepted.first_identity(first_context["accepted_import"]))
        all_sources=dict(old_sources);available=set(OLD);edges={}
        for row in rows:
            n=row["module"];v=f["sources/"+n.rsplit(".",1)[-1]+".lean.txt"];imports=policy.imports(v.decode())
            ck("Literal current imports: "+n,imports==row["imports"])
            ck("No forward or absent project dependency: "+n,set(x for x in imports if x.startswith("P196."))<=available)
            all_sources[n]=v;available.add(n)
        for n,v in all_sources.items():edges[n]=[x for x in policy.imports(v.decode()) if x.startswith("P196.")]
        todo=list(MODULES);closure=set()
        while todo:
            n=todo.pop()
            if n in closure:continue
            ck("Actual source for reachable import: "+n,n in all_sources);closure.add(n);todo.extend(edges[n])
        ck("Exact minimal six-new/five-old closure",closure==set(MODULES)|set(OLD) and len(closure)==11)
        # Construct receipt serialization without invoking a fake successful
        # production binary-copy path or monkeypatching its byte-hash function.
        entries=[{"module":n,"suffix":suffix,**shape(desc)} for n in OLD for suffix,desc in old["materials"][n]["material"].items()]
        copy_receipt={"schema":"p196-six-boundary-five-accepted-copy-receipt-v1","status":"EXACT_FIVE_ACCEPTED_SOURCE_OBJECT_IMPORTS_COPIED_NO_NATIVE","semantic_old_modules":OLD,"copied_file_count":11,"files":entries,"suffix_root_admission":validation["prior_original_context"]["suffix_context"]["root_admission"],"first_exit_root_admission":first_context["root_admission"],"native_processes":0,"dependency_compilations":0,"dependency_replays":0,"provider_original_requests":0}
        ck("Exactly5 source/object pairs plus Foundation trace",len(entries)==11 and sum(x["suffix"]==".olean" for x in entries)==5 and sum(x["suffix"]==".trace" for x in entries)==1)
        staged={};staged_text={}
        def stage(n,v=None,desc=None):
            ck("Unique staged member: "+n,n not in staged)
            if v is not None:desc=pin(v);staged_text[n]=v
            staged[n]={k:desc[k] for k in ("bytes","sha256")}
        for n in CODE:stage(n,f[n])
        for n in OLD:
            for suffix,desc in old["materials"][n]["material"].items():stage("work/"+n.replace(".","/")+suffix,old_sources[n] if suffix==".lean" else None,desc)
        for row in rows:
            stage("work/"+row["module"].replace(".","/")+".lean",all_sources[row["module"]]);stage(row["audit_path"],f[row["audit_path"]])
            ck("Driver full audit renderer: "+row["module"],driver.expected_audit(row).encode()==f[row["audit_path"]])
        for n in sorted(src.required_files(authority)):
            if not n.startswith(("sources/","audits/")):stage("provenance/"+n,f[n])
        for n in sorted(accepted.required_files(old)):stage("provenance/"+n,f[n])
        for n in ["input.json","ACCEPTED_IMPORTS.json"]:stage("provenance/"+n,f[n])
        stage("provenance/ACCEPTED_CONTEXT_VALIDATION.json",dump(validation));stage("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",dump(copy_receipt));stage("provenance/SOURCE_VALIDATION.json",dump(source_receipt))
        order=[x.as_posix() for x in sorted(PurePosixPath(n) for n in staged)]
        control={"schema":"p196-r91-mirrored-boundary-six-control-v1","status":spec["status"],"modules":rows,"dependencies":spec["dependencies"],"accepted_imports":spec["accepted_imports"],"source_authorities":spec["source_authorities"],"toolchain":spec["toolchain"],"checker_commit":spec["checker_commit"],"runtime":spec["runtime"],"source_origins":spec["source_origins"],"dependency_compilations":0,"dependency_replays":0,"files":{n:staged[n] for n in order}}
        control_raw=dump(control)
        ck("Whole93318 expected-control reproduction",control_raw==f["PREPARED_CONTROL.json"] and pin(control_raw)==p["prepared_control"],pin(control_raw))
        ck("Correct actual Python path-component order",list(json.loads(f["PREPARED_CONTROL.json"])["files"])==order and order!=sorted(order))
        ck("113 staged members exclude control itself",len(staged)==113 and "control.json" not in staged)
        missing={"work/"+n.replace(".","/")+suffix for n in OLD for suffix in old["materials"][n]["material"] if suffix!=".lean"}
        ck("Only6 original binary/trace descriptors lack bodies",len(staged_text)==107 and set(staged)-set(staged_text)==missing)
        for n,desc in control["files"].items():ck("Expected prepared member: "+n,desc==json.loads(f["PREPARED_CONTROL.json"])["files"][n])
        expected=json.loads(f["EXPECTED_ACCEPTANCE_CONTEXT.json"])
        ck("Acceptance plan remains new-native pending",expected["scope"]==SCOPE and expected["module_order"]==MODULES and expected["endpoint_counts"]==COUNTS and expected["prepared_control"]==pin(control_raw) and expected["candidate"] is None and expected["activation"] is False)
        ck("Acceptance plan whole literal contracts",expected["modules"]==rows)
        ck("Acceptance plan actual suppliers and zero old native",expected["semantic_old_modules"]==OLD and expected["dependencies"]==old["dependencies"] and expected["material"]==old["materials"] and expected["old_file_count"]==11 and expected["old_native_processes"]==0)
        def source_test(change):
            a,ff,rr,origins=copy.deepcopy(authority),dict(f),copy.deepcopy(rows),copy.deepcopy(spec["source_origins"])
            change(a,ff,rr,origins);return src.validate_sources(a,ff,rr,origins,engine,policy)
        r.reject("Changed new source bytes",lambda:source_test(lambda a,ff,rr,o:ff.__setitem__(a["modules"][0]["source_file"],ff[a["modules"][0]["source_file"]]+b"\n")))
        r.reject("Changed complete audit",lambda:source_test(lambda a,ff,rr,o:ff.__setitem__(a["modules"][1]["audit_file"],ff[a["modules"][1]["audit_file"]]+b"\n")))
        r.reject("Absent current independent review",lambda:source_test(lambda a,ff,rr,o:ff.pop(a["modules"][2]["reviews"][0]["file"])))
        r.reject("Dropped full intended type",lambda:source_test(lambda a,ff,rr,o:rr[3]["type_examples"].pop()))
        r.reject("Reordered target sequence",lambda:source_test(lambda a,ff,rr,o:rr.reverse()))
        r.reject("Wrong independent source origin",lambda:source_test(lambda a,ff,rr,o:o[MODULES[4]].__setitem__("review_blob","0"*40)))
        r.reject("Changed raw metadata",lambda:source_test(lambda a,ff,rr,o:ff.__setitem__(a["modules"][5]["metadata_file"],ff[a["modules"][5]["metadata_file"]]+b"\n")))
        def accepted_test(change):
            a,ee=copy.deepcopy(old),dict(evidence);change(a,ee);return accepted.validate_contexts(a,ee,engine,base,e17,prior,first)
        r.reject("Wrong semantic original target",lambda:accepted_test(lambda a,ee:a["semantic_order"].__setitem__(-1,P+"ElevenFiveFourMirroredTerminalRows")))
        r.reject("Missing full original FirstExit context",lambda:accepted_test(lambda a,ee:ee.pop("FIRST_EXIT_ORIGINAL_CONTEXT.json")))
        r.reject("Changed prior original context bytes",lambda:accepted_test(lambda a,ee:ee.__setitem__("SUFFIX_ORIGINAL_CONTEXT.json",ee["SUFFIX_ORIGINAL_CONTEXT.json"]+b"\n")))
        r.reject("Wrong admitted FirstExit object pin",lambda:accepted_test(lambda a,ee:a["materials"][OLD[-1]]["material"][".olean"].__setitem__("sha256","0"*64)))
        r.reject("Enabled old native count",lambda:accepted_test(lambda a,ee:a["scope"].__setitem__("current_native_processes",1)))
        r.reject("Validation-only list contains staged supplier",lambda:accepted_test(lambda a,ee:a["validation_only_modules"].append(OLD[0])))
        r.reject("Extraneous evidence file",lambda:accepted_test(lambda a,ee:ee.__setitem__("extra.json",b"{}")))
        descriptors={n:{s:{"descriptor_only_fixture":shape(v)} for s,v in old["materials"][n]["material"].items()} for n in OLD}
        r.reject("Actual production copy rejects descriptor fixture",lambda:accepted.make_copy_receipt(old,validation,descriptors),"bytes")
        fake={n:{s:old_sources[n] if s==".lean" else b"invalid original binary fixture" for s in old["materials"][n]["material"]} for n in OLD}
        r.reject("Actual production copy rejects fake binary body",lambda:accepted.make_copy_receipt(old,validation,fake),"Actual accepted bytes differ")
        r.reject("Actual production copy rejects absent suffix",lambda:accepted.make_copy_receipt(old,validation,{n:{".lean":v} for n,v in old_sources.items()}),"suffixes")
        r.reject("Source policy rejects sorry",lambda:engine.validate_source(b"import P196.Foundations.LychrelDigitSums\ntheorem x : True := by sorry\n",policy,[OLD[0]]))
        r.reject("Source policy rejects axiom",lambda:engine.validate_source(b"import P196.Foundations.LychrelDigitSums\naxiom x : True\n",policy,[OLD[0]]))
        def deep_test(filename,change,constant=None):
            c=copy.deepcopy(context_doc);saved={"CONTEXT_PIN":first.CONTEXT_PIN}
            if filename is None:change(c)
            else:
                v=json.loads(c["files"][filename]["content"]);change(v);rr=dump(v);c["files"][filename]={**c["files"][filename],**pin(rr),"content":rr.decode()}
                if constant:saved[constant]=getattr(first,constant);setattr(first,constant,pin(rr))
            rr=dump(c);first.CONTEXT_PIN=pin(rr)
            try:return first.validate_context(rr,prior_spec,validation["prior_original_context"],engine.parse_axioms,0)
            finally:
                for k,v in saved.items():setattr(first,k,v)
        qual="Deliberately changed negative fixture is re-pinned only in memory to exercise internal guards; exact production constants restored. No copied binary fixture."
        r.reject("Cannot shift original selected index",lambda:deep_test(None,lambda v:v.__setitem__("reuse_indices",[1])),"selected original module",qual)
        r.reject("Root admission cannot become pending",lambda:deep_test("ROOT_ADMISSION.json",lambda v:v.__setitem__("status","PENDING"),"ROOT_PIN"),"admission required",qual)
        r.reject("Original full4 cannot become selected full2",lambda:deep_test("ROOT_ADMISSION.json",lambda v:v["scope"].__setitem__("new_endpoint_count",2),"ROOT_PIN"),"scope",qual)
        r.reject("Original intake must remain closed",lambda:deep_test("ROOT_ADMISSION.json",lambda v:v["custody"].__setitem__("intake_closed",False),"ROOT_PIN"),"custody",qual)
        r.reject("Root full object readback must be genuine",lambda:deep_test("ROOT_ADMISSION.json",lambda v:v["root_object_readbacks"][0].__setitem__("full_readback_exact",False),"ROOT_PIN"),"whole object readback",qual)
        r.reject("Independent original status cannot be relabeled",lambda:deep_test("INDEPENDENT_ORIGINAL_REVIEW.json",lambda v:v.__setitem__("status","ACCEPTED"),"PEER_PIN"),None,qual)
        ck("All original hard pins restored after negative fixtures",first.CONTEXT_PIN==pin(f["FIRST_EXIT_ORIGINAL_CONTEXT.json"]) and first.ROOT_PIN==pin(original["ROOT_ADMISSION.json"]) and first.PEER_PIN==pin(original["INDEPENDENT_ORIGINAL_REVIEW.json"]))
        ck("Production actual-byte pin unchanged",accepted.pin(old_sources[OLD[0]])==pin(old_sources[OLD[0]]))
        ck("Zero native/network/process entries in data execution",engine.NATIVE_PROCESSES==0 and not fence.attempts)
        export_paths=[n for n,cap in exporter.ALLOWLIST]
        ck("Unique fixed exporter allowlist and bounded chunks",len(export_paths)==len(set(export_paths)) and exporter.CHUNK_BYTES==32768 and exporter.MAX_TOTAL_RAW_BYTES==24*1024*1024 and exporter.MAX_CONSOLE_BYTES==36*1024*1024)
        ck("Exactly6 new objects exported",{n for n in export_paths if n.endswith(".olean")}=={"r91-mirrored-boundary-six-run/work/"+n.replace(".","/")+".olean" for n in MODULES})
        ck("No old source/object/trace console bodies",not any(n.endswith(oldname.replace(".","/")+suffix) for n in export_paths for oldname in OLD for suffix in (".lean",".olean",".trace")))
        for i,n in enumerate(MODULES):
            prefix="r91-mirrored-boundary-six-run/modules/%02d-"%i+n.rsplit(".",1)[-1]+"/"
            need={prefix+x for x in ["ImportedAudit.lean","result.json","evidence/control.json","evidence/dependency-reuse.json","evidence/compile.json","evidence/compile.log","evidence/replay.json","evidence/replay.log","evidence/audit.json","evidence/audit.log"]}
            ck("Whole new success/failure evidence export: "+n,need<=set(export_paths))
    workflow=p["workflow"]["content"];template=f["workflow.template.yml"].decode()
    ck("Exact installed workflow identity/path",p["workflow"]["path"]==WORKFLOW and pin(workflow)==shape(p["workflow"]))
    ck("Whole installed workflow exact template render",template.replace("__PAYLOAD_MANIFEST_SHA256__",p["manifest"]["sha256"]).replace("__PREPARED_CONTROL_SHA256__",p["prepared_control"]["sha256"])==workflow)
    for text,label in [("contents: read\n  actions: read","read-only Git permissions"),("shell: bash","explicit bash"),("cancel-in-progress: false","original run not canceled"),("timeout-minutes: 360","bounded job time"),("actions/artifacts/17786433755/zip","accepted runtime artifact"),('sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883',"exact narrow runtime destination"),("persist-credentials: false","no persisted credentials"),("if-no-files-found: warn","failure artifact retained")]:ck("Workflow: "+label,text in workflow)
    ck("Three always-run evidence preservation steps",workflow.count("if: always()") ==3)
    ck("Owned push only, no dispatch", "workflow_dispatch" not in workflow and "branches: ["+BRANCH+"]" in workflow)
    ck("All expected-control/manifest invocations pinned",workflow.count(p["manifest"]["sha256"])==1 and workflow.count(p["prepared_control"]["sha256"])==3)
    ck("One new native invocation and one data-only preflight",workflow.count(' --output "$RUNNER_TEMP/r91-mirrored-boundary-six-run"')==1 and workflow.count("--prepare-only")==1)
    ck("New external review not inserted inside payload",not any(n.startswith(("INDEPENDENT_CONTROLLER","ROOT_BINDING")) for n in f))
    findings=[
      "Scope is exactly six reviewed sources, fifteen complete endpoint audits and eighteen new native stages. Later finite-rank and actual-wrapper sources are excluded.",
      "All116 current payload bodies and42 Git directories are independently reconstructed; candidate, ref and activation are not asserted by this review.",
      "All491 predecessor identities remain retained at the genuine accepted candidate. Its156 inline bodies are checked; referenced historical bodies are not falsely reported as freshly fetched.",
      "Six complete forward/inverse recipes reproduce whole current files. The bounded main/source-format changes and78 inherited function spans are checked independently.",
      "The686-byte native command block,2118-byte stage runner, accepted runtime hydrator, source policy and previous context adapters remain byte-identical.",
      "Real Python AST and actual data validators ran behind a process/network execution fence. Production main, Lean, checker and object replay were never called.",
      "Every current source, full audit, original metadata body and packet pointer is bound to its genuine independent source review. Existing mathematical review is reused, not relabeled as new native verification.",
      "The source adapter handles the two actual retained metadata formats while checking exact metadata bytes, source/audit pins, complete endpoint records and expanded audit rendering.",
      "Literal project imports give exactly six targets plus Foundation, InletCore, FourNineInlet, SevenFiveReturn and admitted PairedFirstExit. Every new dependency is available earlier in the fixed order.",
      "QNine, MirroredNext, EightOne, E17 and the two other original terminal targets remain validation-only; their context is preserved without semantic staging or replay.",
      "The new FirstExit adapter binds actual Root196ca and independent original58098,57 original text files, all three original module contexts and all four original endpoint contracts.",
      "Distinct UTF-8 prepared and ASCII-escaped run control bytes remain individually pinned with equal JSON values. Module results bind the original prepared-control hash.",
      "All nine original successful stage records/log pins, same-object identities, full types, axiom sets, runtime and original old-five/prefix context are validated by the new adapter.",
      "FirstExit source/object material is selected from the genuine separate Root admission and its recorded actual full binary readback; this review does not fetch an old binary body.",
      "Expected copy-receipt serialization is constructed independently from admitted descriptors. The production copy validator is not patched to accept descriptor objects and explicitly rejects them.",
      "All five old source bodies are recovered from included exact original text. The five objects and one Foundation trace remain absent here and mandatory for hosted actual-byte copy checks.",
      "The whole93318-byte control is reproduced from actual data validation and Python Path-component ordering. Its113 pre-control members include107 actual texts and6 explicitly qualified binary/trace descriptors.",
      "Selection of original index0 does not narrow the original three/full4/old5 acceptance context; the other original targets retain their validation-only status.",
      "Executed rejection tests cover source/audit/review changes, missing endpoint metadata, target order, wrong old material, missing original evidence, enabled old native and fake copied bytes.",
      "Additional negative fixtures re-pin only deliberate in-memory mutations to reach internal admission/scope/readback guards. Exact production constants are restored; frozen bytes never change.",
      "The isolated workflow keeps read-only permissions, explicit bash, unchanged runtime destination, a single new native invocation and8GiB/1200s/one-thread/warningAsError stage limits.",
      "A bounded literal console allowlist preserves all six new objects and complete source/audit/stage evidence, excludes old bodies, and runs alongside always-on failure/outcome/archive preservation.",
      "This verdict covers controller/data correctness. Native source acceptance, actual old-binary copying, candidate binding, activation and original provider intake remain separate Root-owned operations."
    ]
    return {"schema":"p196-independent-mirrored-boundary-six-controller-review-v1","status":"PASS_INDEPENDENT_CONTROLLER_DATA_REVIEW_NATIVE_NOT_EXECUTED","reviewer":"/root/verification_route","controller_author":"/root/support_witness_lean","proposal":CURRENT,"baseline":BASELINE,"scope":SCOPE,"branch":BRANCH,"directory":DIRECTORY,"required_primary_parent":PRIMARY,"payload":{"file_count":116,"tree":TREE,"tree_count":42},"prepared_control":pin(control_raw),"workflow":shape(p["workflow"]),"source_authorities":[{"module":x["module"],"packet":x["packet"],"source":x["source"],"audit":x["audit"],"reviews":[v["pin"] for v in x["reviews"]]} for x in authority["modules"]],"full_endpoint_table":endpoints,"semantic_old_modules":OLD,"validation_only_modules":old["validation_only_modules"],"literal_import_edges":edges,"old_source_locations":source_locations,"source_validation":source_receipt,"accepted_context_validation":validation,"expected_copy_receipt":{"qualification":"Serialization model only; no positive binary-copy execution claimed.","value":copy_receipt},"prepared_file_pins":control["files"],"recipe_counts":recipe_counts,"function_inventory":function_inventory,"checks":r.checks,"check_count":len(r.checks),"rejection_cases":r.rejections,"rejection_count":len(r.rejections),"findings":findings,"finding_count":len(findings),"execution":{"real_python_ast_and_data_validators":True,"production_main_calls":0,"native_processes":0,"old_binary_or_trace_reads":0,"positive_binary_copy_fixtures":0,"provider_original_requests":0,"checker_network_requests":0,"candidate_or_ref_mutations":0,"frozen_payload_mutations":0}}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proposal",type=Path,required=True);parser.add_argument("--baseline",type=Path,required=True);parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args();report=review(args.proposal.read_bytes(),args.baseline.read_bytes());raw=dump(report)
    args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_bytes(raw)
    print(json.dumps({"status":report["status"],"checks":report["check_count"],"rejections":report["rejection_count"],"findings":report["finding_count"],"report":pin(raw)},sort_keys=True))

if __name__=="__main__":main()
