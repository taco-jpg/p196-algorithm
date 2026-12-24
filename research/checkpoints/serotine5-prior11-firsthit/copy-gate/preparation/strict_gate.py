#!/usr/bin/env python3
"""Fixed canonical-copy gate: twelve accepted imports, three new modules, five endpoints."""
import argparse,hashlib,importlib.util,io,json,os,re,resource,signal,stat,subprocess,sys,tarfile,time
from pathlib import Path,PurePosixPath
SOURCE_COMMIT=os.environ["GITHUB_SHA"]
TOOLCHAIN="leanprover/lean4:v4.19.0"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
ARCHIVE_SHA="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
POLICY_SHA="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
AX=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
ALLOWED={"propext","Classical.choice","Quot.sound"}
CANDIDATES=json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.CanonicalCopyRow","source":"research/ci/serotine5_rank_certificate/prior11/sources/P196/Actual196NongrowthAdjacency/CanonicalCopyRow.lean.txt","sha256":"868711514591b11a4bd7e5e99103fafdd7ab9c05b8f20a943e84f2a867673480","bytes":2979,"audit":{"path":"audits/CanonicalCopyRow.lean","sha256":"d24a3f5a62b27d27b56e2407197ca4e67fc824ce624ad44819f3aa337a5127b0","bytes":870},"endpoints":["P196.Actual196NongrowthAdjacency.CanonicalCopyRow.canonical_copyDigits"]},{"module":"P196.Actual196NongrowthAdjacency.CanonicalCopyCarry","source":"research/ci/serotine5_rank_certificate/prior11/sources/P196/Actual196NongrowthAdjacency/CanonicalCopyCarry.lean.txt","sha256":"f36f561a601cdd75276c15c063665a2c5cce7afd4b13532512b98de2a233e090","bytes":4830,"audit":{"path":"audits/CanonicalCopyCarry.lean","sha256":"aefbb0455e4448c64a83de87d8699af912cc0ab708c62beeccf80a919f1a6d31","bytes":1628},"endpoints":["P196.Actual196NongrowthAdjacency.CanonicalCopyCarry.column_copies","P196.Actual196NongrowthAdjacency.CanonicalCopyCarry.carry_copies"]},{"module":"P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport","source":"research/ci/serotine5_rank_certificate/prior11/sources/P196/Actual196NongrowthAdjacency/CanonicalSeparatedCopyTransport.lean.txt","sha256":"da04c84aa680b37dc8d413e764c64be367a21e5e0249fd395c0e7a5ff505540b","bytes":3420,"audit":{"path":"audits/CanonicalSeparatedCopyTransport.lean","sha256":"c835eeee486321ceadf99ec0a7f24a01fa755dd976ea1c5016ae19d8555d69e0","bytes":1601},"endpoints":["P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport.reverse_mul_ten_pow_add_one","P196.Actual196NongrowthAdjacency.CanonicalSeparatedCopyTransport.first_hit_mul_ten_pow_add_one_of_canonical"]}]''')
def need(ok,message):
    if not ok: raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def unique(pairs):
    out={}
    for k,v in pairs:
        need(k not in out,"Repeated JSON key");out[k]=v
    return out
def js(raw): return json.loads(raw.decode("utf-8"),object_pairs_hook=unique)
def safe(name):
    need(isinstance(name,str) and bool(name),"Empty path")
    p=PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe path")
    return name
def read(path):
    path=Path(os.path.abspath(path))
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Symlink input")
    st=path.stat();need(stat.S_ISREG(st.st_mode) and st.st_size<=256*1024**2,"Invalid input file")
    raw=path.read_bytes();need(len(raw)==st.st_size,"Input changed");return raw
def pin(raw,row):
    need(type(row["bytes"]) is int and len(raw)==row["bytes"],"Byte count mismatch")
    need(re.fullmatch(r"[0-9a-f]{64}",row["sha256"]) is not None and sha(raw)==row["sha256"],"SHA256 mismatch")
    return raw
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(raw)
def save(path,value):
    tmp=path.with_name(path.name+".pending");tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");os.replace(tmp,path)
def pointer(value,path):
    need(isinstance(path,str) and (path=="" or path.startswith("/")),"Invalid JSON pointer")
    for k in path[1:].split("/") if path else []:
        k=k.replace("~1","/").replace("~0","~")
        if isinstance(value,list):
            need(re.fullmatch(r"0|[1-9][0-9]*",k) is not None,"Invalid array index");value=value[int(k)]
        else:value=value[k]
    return value
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def native(command,cwd,env,log):
    start=time.monotonic();timeout=False
    with log.open("xb") as f:
        p=subprocess.Popen(command,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,
                           start_new_session=True,preexec_fn=limits)
        try:p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timeout=True
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
        finally:
            try:os.killpg(p.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:p.wait(timeout=5)
            except subprocess.TimeoutExpired:pass
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            p.wait()
    gone=False
    for _ in range(100):
        try:os.killpg(p.pid,0)
        except ProcessLookupError:gone=True;break
        time.sleep(.01)
    raw=read(log)
    return {"command":command,"cwd":str(cwd),"LEAN_PATH":env["LEAN_PATH"],"LEAN_NUM_THREADS":"1",
            "memory_bytes":8*1024**3,"cpu_seconds":1200,"wall_seconds":1200,"exit_code":p.returncode,
            "cpu_affinity":[min(os.sched_getaffinity(0))],
            "timed_out":timeout,"parent_reaped":True,"process_group_gone":gone,"seconds":time.monotonic()-start,
            "log":log.name,"log_sha256":sha(raw),"log_bytes":len(raw),
            "status":"PASS" if p.returncode==0 and not timeout and gone else "FAIL"}

FOUNDATION="P196.Foundations.LychrelDigitSums"
GENERIC="P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport"
GENERIC_RECEIPT="5c1357cbe16ca80989d6a856b02c2377d7a341c4"
GENERIC_HELPER_SHA="79d96b9536c404f4e463e1580b2c675a51da81c97d4f7dcf3aa62e9589a26458"
OLD_SOURCE_COMMIT="92af573a93dc23479019fd189ca711318fb086a1"
OLD_REPORT_SHA="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
OLD_CLOSURE_INPUTS_SHA="7bf39a53295223acd5dcea0919489e57e50f161817c7d28cfe96cda46f37e8c1"
OLD_VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
OLD_MODULES=json.loads(r'''{"P196.Foundations.LychrelDigitSums":{"source_sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","source_bytes":218799,"accepted_key":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7","imports":["Std"]},"P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits":{"source_sha256":"e83d9f1015c1c2192665f14557c27978b9dcb003d72db981242b072bd45237cb","source_bytes":13011,"accepted_key":"3ac10098545ebe516db280643eb8457db46a48266989e574b55f2cdd7442f840","imports":["P196.Foundations.LychrelDigitSums"]},"P196.X07GuardBridge.Digits":{"source_sha256":"78dce8b76e9de7e3802b9721928ff9cbda59b101834cdd52c3cd8fcce1b2476b","source_bytes":4274,"accepted_key":"9f1ec1842663b2e55a9c69bbbf568ebb22ae01b8b792de9775c2717b40870145","imports":["P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits"]},"P196.Drafts.Agent108ModularAutonomy.AutonomyDefs":{"source_sha256":"edb75ef9ac626499ba318fd2304905e382f7b48dbd0bf242bda0c18da1b9bb4d","source_bytes":960,"accepted_key":"06f53bf977e786d314c627c74b01e0bcf37125433f7ca113158ea0ea02b00e09","imports":["P196.Foundations.LychrelDigitSums"]},"P196.Drafts.Agent108ModularAutonomy.LeadingWitness":{"source_sha256":"1e1470acaaf5b380912f1be5a78e5a02031b2a488dc9d99d41d2c45dce1f0aa8","source_bytes":5524,"accepted_key":"1d7f24182b0159412de5bec4082f7e5a3dd56a55dc24638c3ba9413b97e76c20","imports":["P196.Drafts.Agent108ModularAutonomy.AutonomyDefs"]},"P196.X07GuardBridge.Padding":{"source_sha256":"e9116e7a8f64fce49cad2eee03e6acd5464057c037cc9ccd1b77ec5db30176f7","source_bytes":2281,"accepted_key":"19655701a6889d8c2120343159ced1db50bc233b72fec0c6c39e3c635c102eb7","imports":["P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits","P196.Drafts.Agent108ModularAutonomy.LeadingWitness"]},"P196.X07GuardBridge.Basic":{"source_sha256":"cc7f5054028492d9ca4ff70f06f18d921ada7efe85170667d47183e9d83c3ed0","source_bytes":4587,"accepted_key":"e2bcd13bce22c9a924e9a306dd93a15baa0d28a921cf833c16fdebd44b8512dd","imports":["P196.X07GuardBridge.Digits","P196.X07GuardBridge.Padding"]},"P196.X07GuardBridge.Guard":{"source_sha256":"5004262dc5bf0d0f2257d1ea7193df4b5b6d5eb7db1626c27900c5a9c4663b23","source_bytes":5103,"accepted_key":"bd63bf715f527964dedec69252561a5661124e921dd213814912fffdad214e7f","imports":["P196.X07GuardBridge.Basic"]},"P196.X07GuardBridge.Complement":{"source_sha256":"a5d621fe6782ad855929bd03abedaa81ced182d75912ddc90713db29a108acd5","source_bytes":3125,"accepted_key":"7f08da7de9e6860223330b29c6ed1be1bc3c0d4c60a11f8f690200598b787df8","imports":["P196.Foundations.LychrelDigitSums"]},"P196.X07GuardBridge.Exit":{"source_sha256":"6526f93597369cc74beaac14aa02d8dbe3eb9d14a181469e82005cb895d5d77a","source_bytes":6185,"accepted_key":"279ac29163ef362862c67c3c90560ca273346052596c2b1d37610a0494a68a3d","imports":["P196.X07GuardBridge.Basic","P196.X07GuardBridge.Complement"]},"P196.PaperX07Rigidity.Padded":{"source_sha256":"3ba44cc4a1b5f051a4467c53050e5b3595b6c07345c17093985f547d787d887f","source_bytes":8615,"accepted_key":"7720269e90bd9b99eea57793b43ad6caaa5a195993a1c5999b5f40a039599c93","imports":["P196.X07GuardBridge.Guard","P196.X07GuardBridge.Exit"]}}''')
FOUNDATION_TRACE="9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"
FOUNDATION_OBJECT="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
GENERIC_SOURCE="ba74c9ad7c0a85867d7d24156cf9fc43120c8e450afa4b5f347db5f2e2405b7e"
GENERIC_OBJECT="0749f56f1470f77b799f833dc7b1029a81725d5320e893e49250edb095adebea"
GENERIC_AUDIT="66e1bf8f9bc77d20ed2d38e6d191f0f6a1c4b4c54627033c7533185d4ecba471"
EXPECTED_SOURCES={m:r["source_sha256"] for m,r in OLD_MODULES.items()}
EXPECTED_SOURCES[GENERIC]=GENERIC_SOURCE
EXPECTED_DIRECT_IMPORTS={m:r["imports"] for m,r in OLD_MODULES.items()}
EXPECTED_DIRECT_IMPORTS[GENERIC]=[FOUNDATION]

def historical_report(raw):
    need(sha(raw)==OLD_REPORT_SHA,"Exact original report required")
    doc=js(raw)
    need(doc["status"]=="passed" and doc["source_commit"]==OLD_SOURCE_COMMIT and
         doc["errors"]==[] and doc["toolchain"]==TOOLCHAIN,"Original report acceptance mismatch")
    need(doc["verification_script_sha256"]==OLD_VERIFIER_SHA and
         doc["verification_support_sha256"]["lean_source.py"]==POLICY_SHA,"Original policy binding mismatch")
    need(all(doc["phases"][p]["status"]=="passed" for p in ("rules","build","kernel_replay","axioms")) and
         doc["phases"]["kernel_replay"]["incomplete_count"]==0 and
         set(doc["allowed_axioms"])==ALLOWED,"Original proof phases incomplete")
    for module,expected in OLD_MODULES.items():
        need(doc["source_modules_sha256"][module]==expected["source_sha256"] and
             doc["phases"]["kernel_replay"]["accepted_module_keys"][module]==expected["accepted_key"],
             "Original module/source/key mismatch: "+module)
    return doc

def historical_copy_receipt(raw,expected_inputs_sha):
    need(isinstance(expected_inputs_sha,str) and re.fullmatch(r"[0-9a-f]{64}",expected_inputs_sha) is not None,
         "Actual exporter input identity required")
    doc=js(raw)
    need(doc["schema"]=="p196-original-cache-export-result-v1" and
         doc["status"]=="ORIGINAL_ACCEPTED_CLOSURE_COPIED" and doc["accepted_transport"] is True and
         doc["original_source_commit"]==OLD_SOURCE_COMMIT and doc["inputs_sha256"]==expected_inputs_sha and
         doc["errors"]==[],"Original cache-copy receipt mismatch")
    need(doc["proof_invocations"]==doc["compiler_invocations"]==doc["checker_invocations"]==0 and
         doc["cache_records_fabricated"] is False and doc["cache_ledger_unchanged"] is True,
         "Old proof action or fabricated cache record")
    need(set(doc["accepted_modules"])==set(OLD_MODULES),"Original cache-copy scope mismatch")
    for module,expected in OLD_MODULES.items():
        row=doc["accepted_modules"][module]
        need(row["source"]["sha256"]==expected["source_sha256"] and
             row["source"]["bytes"]==expected["source_bytes"] and
             row["accepted_key"]==expected["accepted_key"] and row["imports"]==expected["imports"] and
             row["original_report_sha256"]==OLD_REPORT_SHA and row["original_source_commit"]==OLD_SOURCE_COMMIT,
             "Copied original module identity mismatch")
    return doc

def generic_receipt(raw,binding):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    need(blob==GENERIC_RECEIPT,"Exact full generic producer receipt required")
    pin(raw,binding["original_primary"]);doc=js(raw)
    for field,value in binding["original_top_level_assertions"].items():
        need(type(doc[field]) is type(value) and doc[field]==value,"Generic original top-level binding mismatch")
    need(doc["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
         doc["source_commit"]=="4952393957165e1c882c190f874db55feed2acee" and
         doc["native_proof_invocations"]==6 and len(doc["records"])==6 and
         doc["expected_endpoint_count"]==4 and len(doc["axioms"])==4 and
         doc["old_dependency_builds"]==doc["old_dependency_replays"]==0 and doc["errors"]==[],
         "Generic original producer acceptance mismatch")
    need(doc["imports"]==binding["original_broader_import_context"],
         "Original broader import receipt was rewritten")
    need(binding["actual_direct_imports"]==[FOUNDATION] and
         doc["imports"][FOUNDATION]==binding["required_shared_foundation"],
         "Generic actual Foundation dependency mismatch")
    rows=binding["original_record_pointers"]
    need([r["pointer"] for r in rows]==["/records/0","/records/1","/records/2"] and
         [r["stage"] for r in rows]==["compile","replay","audit"],"Generic original record selection")
    for expected in rows:
        rec=pointer(doc,expected["pointer"])
        need(rec==expected["record"] and rec["module"]==GENERIC and rec["stage"]==expected["stage"] and
             rec["status"]=="PASS" and rec["exit_code"]==0 and rec["timed_out"] is False and
             rec["parent_reaped"] is True and rec["process_group_gone"] is True,
             "Generic original stage evidence mismatch")
        need(rec["source_sha256"]==GENERIC_SOURCE and rec["object_sha256"]==GENERIC_OBJECT and
             rec["object_bytes"]==67952 and rec["audit_source_sha256"]==GENERIC_AUDIT,
             "Generic original source/object/audit binding mismatch")
        need(rec["input_object_sha256"]==(None if rec["stage"]=="compile" else GENERIC_OBJECT),
             "Generic original same-object binding mismatch")
    target=doc["accepted_targets"][GENERIC]
    endpoints={GENERIC+"."+n for n in ("orbit_mul_of_reverse_product",
        "palindrome_iff_of_reverse_product","first_hit_iff_of_reverse_product")}
    need(target==binding["accepted_target"] and set(target["axioms"])==endpoints and
         all(doc["axioms"].get(ep)==values and set(values)<=ALLOWED for ep,values in target["axioms"].items()),
         "Generic original imported endpoint audit mismatch")
    return doc

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("packet","source-root","carrier-root","output"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--expected-inputs",required=True)
    parser.add_argument("--prepare-only",action="store_true")
    for name in ("lean","checker","runtime-receipt"):parser.add_argument("--"+name,type=Path)
    parser.add_argument("--expected-runtime-receipt")
    a=parser.parse_args()
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,Path(os.path.abspath(v)))
    out=a.output
    need(not out.exists() and not out.is_symlink() and all(not p.is_symlink() for p in out.parents) and
         all(not out.is_relative_to(p) for p in (a.packet,a.source_root,a.carrier_root)),"Fresh external output required")
    out.mkdir(parents=True);frozen={};carriers={}
    result={"status":"INPUT_BINDING","source_commit":SOURCE_COMMIT,"expected_endpoint_count":5,
            "old_dependency_builds":0,"old_dependency_replays":0,"native_proof_invocations":0,
            "records":[],"axioms":{},"accepted_targets":{},"errors":[],
            "scope":"Canonical copied rows, exact carry cuts, and separated-copy first-hit transport; nine new native stages only. Twelve reachable accepted imports are never built or replayed. P196 remains undecided."}
    try:
        def remember(path,raw):frozen[path]=sha(raw);return raw
        def snapshot():
            for path,digest in frozen.items():need(sha(read(path))==digest,"Bound file changed: "+str(path))
        raw=remember(a.packet/"inputs.json",read(a.packet/"inputs.json"))
        need(sha(raw)==a.expected_inputs,"Input manifest identity mismatch");control=js(raw)
        need(control["schema"]=="p196-copy-gate-inputs-v1" and len(control["import_manifests"])==1,"Input scope mismatch")
        need(control["preparation_status"]=="READY","PREPARATION_HOLD: original accepted carrier pins are incomplete")
        need(control["expected_new_modules"]==3 and control["expected_new_endpoints"]==5 and
             control["expected_new_native_stages"]==9 and control["expected_passive_imports"]==12,
             "Fixed three-module/five-endpoint scope changed")
        need(set(control["carriers"])=={"padded","generic"},"Exact two archival carriers required")
        need(control["historical_closure_inputs_sha256"]==OLD_CLOSURE_INPUTS_SHA,
             "Frozen original source/key closure changed")
        result["inputs_sha256"]=sha(raw);result["controller_sha256"]=sha(read(Path(__file__)))
        need(set(control["control_files"])=={"strict_gate.py","runtime_setup.sh","lean_source.py"},
             "Exact controller/runtime/policy bindings required")
        need(Path(__file__).resolve()==(a.packet/"strict_gate.py").resolve(),"Controller path mismatch")
        for name,binding in control["control_files"].items():
            path=a.packet/safe(name);remember(path,pin(read(path),binding))
        need(control["import_manifests"][0]["path"]=="accepted_inputs.json","Accepted manifest path mismatch")
        result["control_files"]=control["control_files"]
        write(out/"controls/inputs.json",raw);write(out/"controls/strict_gate.py",read(Path(__file__)))
        policy_path=a.packet/"lean_source.py";policy_raw=remember(policy_path,read(policy_path))
        need(sha(policy_raw)==POLICY_SHA,"Unchanged shared source policy required")
        write(out/"controls/lean_source.py",policy_raw)
        spec=importlib.util.spec_from_file_location("prior11_source_policy",policy_path)
        policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
        total=0
        for name,row in control["carriers"].items():
            safe(name);archive=pin(read(a.carrier_root/safe(row["path"])),row)
            tar=tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz");inventory={}
            for item in tar:
                key=item.name
                while key.startswith("./"):key=key[2:]
                if item.isdir():key=key.rstrip("/")
                if not key and item.isdir():continue
                safe(key);need(key not in inventory and (item.isdir() or item.isfile()),"Unsafe/repeated tar member")
                total+=item.size;need(total<=512*1024**2 and len(inventory)<10000,"Carrier expansion limit")
                inventory[key]=item
            carriers[name]=(tar,inventory)
        evidence_written={}
        def input_file(row):
            if "path" in row:
                need("carrier" not in row and "member" not in row,"Ambiguous file reference")
                path=a.packet/safe(row["path"]);return pin(remember(path,read(path)),row)
            tar,inventory=carriers[row["carrier"]];item=inventory[safe(row["member"])]
            need(item.isfile(),"Referenced member is not regular")
            return pin(tar.extractfile(item).read(256*1024**2+1),row)
        helper_path=a.packet/safe(control["generic_binding"]["path"])
        helper_raw=pin(remember(helper_path,read(helper_path)),control["generic_binding"])
        need(sha(helper_raw)==GENERIC_HELPER_SHA,"Exact generic original-binding helper required")
        binding=js(helper_raw)
        write(out/"controls/generic_original_binding.json",helper_raw)
        old_report_raw=input_file(control["padded_original_report"])
        historical_report(old_report_raw)
        old_copy_raw=input_file(control["padded_copy_receipt"])
        old_copy=historical_copy_receipt(old_copy_raw,control["padded_export_inputs_sha256"])
        old_ledger_raw=input_file(control["padded_cache_ledger"]);old_ledger=js(old_ledger_raw)
        need(isinstance(old_ledger,dict),"Original cache ledger must be an object")
        for module,expected in OLD_MODULES.items():
            need(old_ledger.get(module)==expected["accepted_key"],"Original cache ledger key mismatch")
        for eraw in (old_report_raw,old_copy_raw,old_ledger_raw):
            ep=out/"evidence"/(sha(eraw)+".json")
            if ep not in evidence_written:write(ep,eraw);evidence_written[ep]=True
        generic_files={}
        for member,expected in binding["files"].items():
            eraw=input_file({"carrier":"generic","member":member,**expected})
            generic_files[member]=eraw;write(out/"original-generic"/safe(member),eraw)
        generic_manifest=input_file({"carrier":"generic","member":"manifest.json",**binding["carrier_member_manifest"]})
        write(out/"original-generic/manifest.json",generic_manifest)
        need({n for n,i in carriers["generic"][1].items() if i.isfile()}==
             set(binding["files"])|{"manifest.json"},"Generic carrier member set changed")
        generic_doc=generic_receipt(generic_files["proof/result.json"],binding)
        need(js(generic_files["runtime/runtime-receipt.json"])["workflow_commit"]==
             generic_doc["source_commit"],"Generic original runtime source mismatch")
        generic_audit=generic_files["audits/BoundedReverseProductTransport.lean"].decode("utf-8")
        generic_endpoints=[GENERIC+"."+n for n in ("orbit_mul_of_reverse_product",
            "palindrome_iff_of_reverse_product","first_hit_iff_of_reverse_product")]
        need(re.findall(r"(?m)^#print axioms (\S+)\s*$",generic_audit)==generic_endpoints and
             generic_audit.count("#check (")==3 and list(policy.imports(generic_audit))==[GENERIC],
             "Generic original literal type audit changed")
        generic_axioms={}
        for ep,values in AX.findall(generic_files["proof/BoundedReverseProductTransport-audit.log"].decode().replace("\n "," ")):
            need(ep not in generic_axioms,"Repeated original generic axiom endpoint")
            generic_axioms[ep]=[v.strip() for v in values.split(",") if v.strip()]
        need(generic_axioms==binding["accepted_target"]["axioms"] and
             all(set(v)<=ALLOWED for v in generic_axioms.values()),"Generic original imported audit evidence changed")
        need(re.findall(r"(?m)^replaying\s+(\S+)\s*$",
             generic_files["proof/BoundedReverseProductTransport-replay.log"].decode())==[GENERIC],
             "Generic original official replay marker mismatch")
        imported={}
        for entry in control["import_manifests"]:
            path=a.packet/safe(entry["path"]);raw=pin(remember(path,read(path)),entry)
            write(out/"controls"/safe(entry["path"]),raw);manifest=js(raw)
            need(manifest["schema"]=="p196-copy-accepted-imports-v1" and manifest["preparation_status"]=="READY" and
                 len(manifest["modules"])==12,"Invalid or incomplete import manifest")
            for row in manifest["modules"]:
                module=row["module"];need(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module) is not None,"Invalid module")
                stem=module.replace(".","/")
                need(row["source"]["member"].endswith(stem+".lean") and row["object"]["member"].endswith(stem+".olean"),
                     "Module filename mismatch")
                source,obj=input_file(row["source"]),input_file(row["object"])
                trace=input_file(row["trace"]) if "trace" in row else None
                if trace is not None:
                    need(sha(TOOLCHAIN.encode()+obj+trace)==row["accepted_key"],"Original accepted key mismatch")
                need(row.get("evidence"),"Original acceptance evidence required");assertion_values=[]
                for evidence in row["evidence"]:
                    eraw=input_file(evidence["file"]);document=js(eraw)
                    need(evidence["assertions"],"Empty evidence assertions")
                    for check in evidence["assertions"]:
                        value=pointer(document,check["pointer"])
                        need(type(value) is type(check["equals"]) and value==check["equals"],"Acceptance assertion mismatch")
                        assertion_values.append(value)
                    ep=out/"evidence"/(sha(eraw)+".json")
                    if ep not in evidence_written:write(ep,eraw);evidence_written[ep]=True
                identity=(sha(source),sha(obj),sha(trace) if trace is not None else None)
                if module in imported:need(imported[module]["identity"]==identity,"Conflicting accepted import")
                else:imported[module]={"source":source,"object":obj,"trace":trace,
                                      "identity":identity,"accepted_key":row.get("accepted_key")}
        need(set(imported)==set(EXPECTED_SOURCES),"Exactly the twelve reachable accepted imports are required")
        for module,expected in EXPECTED_SOURCES.items():
            item=imported[module]
            need(item["identity"][0]==expected,"Frozen accepted source changed")
            need(list(policy.imports(item["source"].decode("utf-8")))==EXPECTED_DIRECT_IMPORTS[module],
                 "Accepted direct import map changed")
            if module in OLD_MODULES:
                old=old_copy["accepted_modules"][module]
                need(item["trace"] is not None and item["accepted_key"]==OLD_MODULES[module]["accepted_key"],
                     "Missing original object/trace acceptance key")
                need(item["identity"]==(old["source"]["sha256"],old["object"]["sha256"],old["trace"]["sha256"]) and
                     len(item["source"])==old["source"]["bytes"] and len(item["object"])==old["object"]["bytes"] and
                     len(item["trace"])==old["trace"]["bytes"],"Original copied tuple changed")
            else:
                need(item["identity"]==(GENERIC_SOURCE,GENERIC_OBJECT,None) and
                     len(item["object"])==67952 and item["accepted_key"] is None,
                     "Generic object changed or synthetic cache record supplied")
        need(imported[FOUNDATION]["identity"][1:]==(FOUNDATION_OBJECT,FOUNDATION_TRACE) and
             imported[FOUNDATION]["accepted_key"]==OLD_MODULES[FOUNDATION]["accepted_key"],
             "Shared Foundation source/object/trace/key changed")
        result["original_report_sha256"]=OLD_REPORT_SHA
        result["historical_copy_receipt_sha256"]=sha(old_copy_raw)
        result["original_cache_ledger_sha256"]=sha(old_ledger_raw)
        result["generic_receipt_git_blob"]=GENERIC_RECEIPT
        result["generic_original_broader_imports"]=binding["original_broader_import_context"]
        result["passive_import_count"]=12
        new={}
        for row in CANDIDATES:
            need(row["module"] not in imported,"Candidate cannot be reused as an accepted import")
            path=a.source_root/safe(row["source"]);src=pin(remember(path,read(path)),row)
            path=a.packet/safe(row["audit"]["path"]);audit=pin(remember(path,read(path)),row["audit"])
            for text in (src.decode("utf-8"),audit.decode("utf-8")):
                clean=policy.strip(text)
                need(not list(policy.banned_matches(clean)) and not list(policy.meta_matches(clean)),"Source-policy violation")
            need(re.findall(r"(?m)^#print axioms (\S+)\s*$",audit.decode())==row["endpoints"],"Audit endpoint mismatch")
            need(audit.decode().count("#check (")==len(row["endpoints"]),"Expected type count mismatch")
            need(list(policy.imports(audit.decode("utf-8")))==[row["module"]],"Audit must import exactly its target")
            new[row["module"]]={"source":src,"audit":audit}
        available=set(imported)
        for row in CANDIDATES:
            deps=list(policy.imports(new[row["module"]]["source"].decode("utf-8")))
            need(all(not d.startswith("P196.") or d in available for d in deps),
                 "New targets are not in dependency order")
            available.add(row["module"])
        sources={n:r["source"] for n,r in imported.items()};sources.update({n:r["source"] for n,r in new.items()})
        work=out/"work";work.mkdir();external=set()
        for module,src in sources.items():
            for dep in policy.imports(src.decode("utf-8")):
                if dep.startswith("P196."):need(dep in sources,"Unbound P196 import: "+dep)
                else:
                    need(dep.split(".")[0] in {"Init","Std","Lean","Lake"},"Unexpected external import");external.add(dep)
            dest=work/(module.replace(".","/")+".lean");write(dest,src);remember(dest,src)
            if module in imported:
                for suffix,raw in ((".olean",imported[module]["object"]),(".trace",imported[module]["trace"])):
                    if raw is not None:
                        path=work/(module.replace(".","/")+suffix);write(path,raw);remember(path,raw)
        for row in CANDIDATES:
            path=out/safe(row["audit"]["path"]);write(path,new[row["module"]]["audit"]);remember(path,new[row["module"]]["audit"])
        result["imports"]={n:{"source_sha256":r["identity"][0],"object_sha256":r["identity"][1],
                              "trace_sha256":r["identity"][2],"accepted_key":r["accepted_key"]} for n,r in sorted(imported.items())}
        result["status"]="PREFLIGHT_INPUTS_BOUND";save(out/"result.json",result)
        if a.prepare_only:snapshot();return 0

        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt)),"Pinned runtime required")
        rr=remember(a.runtime_receipt,read(a.runtime_receipt))
        need(sha(rr)==a.expected_runtime_receipt,"Runtime receipt identity mismatch");rt=js(rr)
        need(rt["schema"]=="p196-hosted-pinned-runtime-v1" and rt["workflow_commit"]==SOURCE_COMMIT,
             "Runtime workflow binding mismatch")
        need(rt["install_provenance"]["release_tag"]=="v4.19.0" and
             rt["install_provenance"]["source_git_commit"]=="6caaee842e9495688c1567e78c0e68dbb96942aa" and
             rt["install_provenance"]["archive_bytes"]==343842845 and
             rt["install_provenance"]["actual_lean_version"]==
               "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
             "Official release metadata mismatch")
        lean_raw,checker_raw=read(a.lean),read(a.checker)
        need(sha(lean_raw)==LEAN_SHA==rt["lean_binary"]["sha256"],"Compiler identity mismatch")
        need(sha(checker_raw)==rt["checker_binary"]["sha256"] and rt["checker_source_commit"]==CHECKER_COMMIT and
             rt["install_provenance"]["archive_sha256"]==ARCHIVE_SHA,"Official runtime provenance mismatch")
        need(Path(rt["lean_binary"]["path"])==a.lean and Path(rt["checker_binary"]["path"])==a.checker,"Runtime path mismatch")
        remember(a.lean,lean_raw);remember(a.checker,checker_raw);toolchain=a.lean.parent.parent
        need(not (toolchain/"lib/lean/P196").exists(),"Runtime P196 shadowing")
        for dep in external:
            need((toolchain/"lib/lean"/(dep.replace(".","/")+".olean")).is_file(),"Missing external runtime import: "+dep)
        write(out/"controls/runtime-receipt.json",rr);result["runtime_receipt_sha256"]=sha(rr)
        env={k:os.environ[k] for k in ("HOME","USER","LANG","TMPDIR") if k in os.environ}
        env.update(PATH=str(toolchain/"bin")+os.pathsep+os.defpath,LEAN_PATH=str(work),LEAN_SYSROOT=str(toolchain),LEAN_NUM_THREADS="1")
        for row in CANDIDATES:
            module=row["module"];src=work/(module.replace(".","/")+".lean");obj=src.with_suffix(".olean")
            audit=out/safe(row["audit"]["path"])
            for stage in ("compile","replay","audit"):
                snapshot();need(stage!="compile" or not obj.exists(),"Candidate object must be fresh")
                command=([str(a.lean),"-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1","-o",str(obj),str(src)] if stage=="compile" else
                         [str(a.checker),"-v",module] if stage=="replay" else
                         [str(a.lean),"-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1",str(audit)])
                before=sha(read(obj)) if obj.exists() else None
                log=out/(module.rsplit(".",1)[1]+"-"+stage+".log")
                result["status"]="RUNNING_"+stage.upper();result["pending"]={"module":module,"command":command,"log":log.name}
                save(out/"result.json",result)
                rec=native(command,work,env,log)
                rec.update(module=module,stage=stage,source_sha256=row["sha256"],
                           audit_source_sha256=row["audit"]["sha256"],input_object_sha256=before)
                result["native_proof_invocations"]+=1
                if obj.exists():rec.update(object_sha256=sha(read(obj)),object_bytes=obj.stat().st_size)
                result["records"].append(rec);save(out/"result.json",result);snapshot()
                need(rec["status"]=="PASS","Native stage failed: "+module+":"+stage)
                need(obj.is_file(),"Missing candidate object")
                if stage=="compile":remember(obj,read(obj))
                else:need(rec["object_sha256"]==before,"Candidate object changed")
                text=read(log).decode("utf-8")
                if stage=="replay":
                    need(re.findall(r"(?m)^replaying\s+(\S+)\s*$",text)==[module],"Official replay marker mismatch")
                if stage=="audit":
                    found={}
                    for ep,axioms in AX.findall(text.replace("\n "," ")):
                        need(ep not in found,"Repeated axiom result")
                        found[ep]=[x.strip() for x in axioms.split(",") if x.strip()]
                    need(set(found)==set(row["endpoints"]),"Missing or extra imported axiom result")
                    need(all(set(v)<=ALLOWED for v in found.values()),"Unapproved axiom")
                    result["axioms"].update(found)
                    result["accepted_targets"][module]={
                        "source_sha256":row["sha256"],"object_sha256":rec["object_sha256"],
                        "object_bytes":rec["object_bytes"],"audit_source_sha256":row["audit"]["sha256"],
                        "axioms":found,"status":"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"}
                save(out/"result.json",result)
        snapshot();need(result["native_proof_invocations"]==9 and len(result["axioms"])==5 and
                        set(result["accepted_targets"])=={r["module"] for r in CANDIDATES},"Incomplete gate scope")
        result.pop("pending",None);result["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
        save(out/"result.json",result);return 0
    except BaseException as error:
        result["status"]="FAILED";result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result);print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True);return 1
    finally:
        for tar,_ in carriers.values():tar.close()
if __name__=="__main__":raise SystemExit(main())
