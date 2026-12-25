#!/usr/bin/env python3
"""Validate only original Completion38 artifact evidence; never execute proof tools."""
import argparse,hashlib,json,os,re,stat,time,zipfile
from pathlib import Path,PurePosixPath
BINDINGS_SHA="07e93ae3874859e38a1457ed92da81ca7b8d07a58c99323abf94cc0b6f9ce99c"
HERE=Path(__file__).resolve().parent
ALLOWED_AXIOMS={"propext","Classical.choice","Quot.sound"}
HEX=re.compile(r"^[0-9a-f]{64}$")
MODULE=re.compile(r"^P196(?:\.[A-Za-z0-9_]+)+$")
CHUNK=1024*1024

def digest(raw): return hashlib.sha256(raw).hexdigest()
def encoded(value): return (json.dumps(value,sort_keys=True,indent=2)+"\n").encode()
def require(ok,message):
    if not ok: raise ValueError(message)
def unique_object(pairs):
    out={}
    for key,value in pairs:
        require(key not in out,"Duplicate JSON key: "+key);out[key]=value
    return out
def decoded(raw):
    return json.loads(raw,object_pairs_hook=unique_object,
        parse_constant=lambda value:(_ for _ in ()).throw(ValueError("Nonfinite JSON value")))
def valid_hash(value): return isinstance(value,str) and HEX.fullmatch(value) is not None
def safe_name(name):
    require(isinstance(name,str) and name and "\\" not in name and "\0" not in name,"Invalid relative path")
    p=PurePosixPath(name)
    require(not p.is_absolute() and p.as_posix()==name and all(x not in ("",".","..") for x in p.parts)
        and ":" not in p.parts[0],"Unsafe relative path: "+name)
    return p
def absolute_name(name):
    require(isinstance(name,str) and "\\" not in name and "\0" not in name,"Invalid recorded absolute path")
    p=PurePosixPath(name)
    require(p.is_absolute() and p.as_posix()==name and ".." not in p.parts,"Noncanonical recorded path")
    return p
def local_path(name,existing=True):
    p=Path(name).absolute()
    require(p.anchor=="/" and ".." not in p.parts,"Noncanonical local path")
    for q in [p,*p.parents]: require(not q.is_symlink(),"Symlink local path")
    if existing: require(p.is_file(),"Expected local regular file: "+str(p))
    return p
def local_bytes(path,wanted=None,limit=16*1024*1024):
    p=local_path(path);require(p.stat().st_size<=limit,"Local metadata exceeds bound")
    raw=p.read_bytes()
    if wanted is not None: require(valid_hash(wanted) and digest(raw)==wanted,"Local metadata hash differs: "+str(p))
    return raw
def file_hash(path):
    h=hashlib.sha256()
    with local_path(path).open("rb") as stream:
        for raw in iter(lambda:stream.read(CHUNK),b""): h.update(raw)
    return h.hexdigest()
def parse_axioms(text):
    result={name:[a.strip() for a in values.split(",") if a.strip()]
        for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",text): result[name]=[]
    return result
def project(rows):
    return [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]} for r in rows]

class Audit:
    def __init__(self,out):
        self.out=out;self.checks=[];self.started=time.monotonic();self.archive=None
    def check(self,label,ok):
        self.checks.append({"id":label,"passed":bool(ok)})
        require(ok,label)
    def put(self,name,raw):
        p=self.out/safe_name(name);p.parent.mkdir(parents=True,exist_ok=True)
        with p.open("xb") as stream: stream.write(raw)
        require(digest(p.read_bytes())==digest(raw),"Output readback mismatch")
    def report(self,name,value): self.put(name,encoded(value))
    def flush_checks(self):
        self.report("checks.json",{"checks":self.checks,
            "archive_member_pins":self.archive.pins if self.archive else {},
            "selected_member_bytes_read":self.archive.streamed if self.archive else 0})

class OriginalZip:
    def __init__(self,path,bounds,audit):
        self.path=path;self.bounds=bounds;self.audit=audit;self.z=zipfile.ZipFile(path)
        self.pins={};self.cache={};self.streamed=0
        rows=self.z.infolist();audit.check("bounded ZIP member count",len(rows)<=bounds["max_members"])
        names=[x.filename for x in rows];audit.check("unique ZIP names",len(names)==len(set(names)))
        total=0;self.files={}
        for x in rows:
            directory=x.is_dir();name=x.filename[:-1] if directory else x.filename
            safe_name(name);mode=x.external_attr>>16
            require(not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR),"Nonregular ZIP payload")
            require(not x.flag_bits&1 and x.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"Encrypted/unsupported ZIP member")
            require(x.file_size>=0 and x.compress_size>=0,"Invalid ZIP size")
            total+=x.file_size
            if not directory: self.files[x.filename]=x
        audit.check("bounded ZIP uncompressed total",total<=bounds["max_total_uncompressed_bytes"])
        self.inventory={"members":len(rows),"regular_files":len(self.files),"uncompressed_bytes":total}
    def has(self,name): safe_name(name);return name in self.files
    def _consume(self,name,wanted,keep):
        safe_name(name);require(name in self.files,"Missing original member: "+name)
        if wanted is not None: require(valid_hash(wanted),"Invalid expected hash")
        if name in self.pins and (not keep or name in self.cache):
            pin=self.pins[name];require(wanted is None or pin["sha256"]==wanted,"Cached pin differs")
            return self.cache[name] if keep else pin
        info=self.files[name]
        limit=self.bounds["max_selected_text_bytes"] if keep else self.bounds["max_selected_member_bytes"]
        require(info.file_size<=limit,"Selected member exceeds declared reader bound: "+name)
        h=hashlib.sha256();chunks=[];count=0
        with self.z.open(info) as stream:
            for raw in iter(lambda:stream.read(CHUNK),b""):
                count+=len(raw);self.streamed+=len(raw)
                require(self.streamed<=self.bounds["max_streamed_bytes"],"Selected read budget exceeded")
                h.update(raw)
                if keep: chunks.append(raw)
        require(count==info.file_size,"Selected member length mismatch")
        pin={"sha256":h.hexdigest(),"bytes":count,"crc32":info.CRC}
        require(wanted is None or pin["sha256"]==wanted,"Original member hash differs: "+name)
        self.pins[name]=pin
        if keep: self.cache[name]=b"".join(chunks);return self.cache[name]
        return pin
    def read(self,name,wanted=None): return self._consume(name,wanted,True)
    def verify(self,name,wanted): return self._consume(name,wanted,False)
    def obj(self,name,wanted=None): return decoded(self.read(name,wanted))
    def close(self): self.z.close()

def check_context(c,b,a):
    a.check("root collection schema",c["schema"]=="p196-completion38-original-collection-context/v1"
        and c["status"]=="ROOT_COLLECTED_ORIGINAL38_EVIDENCE" and c["collector"]=="root")
    a.check("repository",c["repository"]==b["repository"])
    r=c["run"];j=c["job"];artifact=c["artifact"]
    a.check("one original run/head/attempt",r["id"]==b["run_id"] and r["run_attempt"]==b["attempt"]
        and r["head_sha"]==b["head_sha"] and r["head_branch"]==b["branch"]
        and r["event"]=="push" and r["path"]==b["workflow_path"] and r["status"]=="completed"
        and isinstance(r["conclusion"],str) and bool(r["conclusion"]))
    a.check("completed original job",type(j["id"]) is int and j["id"]>0 and j["run_id"]==b["run_id"]
        and j["status"]=="completed" and isinstance(j["conclusion"],str) and bool(j["conclusion"]))
    a.check("original artifact identity",type(artifact["id"]) is int and artifact["id"]>0
        and artifact["name"]==b["artifact_name"] and type(artifact["size_in_bytes"]) is int
        and artifact["size_in_bytes"]>0 and valid_hash(artifact["sha256"]))
    ar=artifact["workflow_run"]
    a.check("artifact is from original head",ar["id"]==b["run_id"] and ar["head_sha"]==b["head_sha"]
        and ar["head_branch"]==b["branch"])
    a.check("Root original log/index pins",valid_hash(c["original_job_log_sha256"]) and valid_hash(c["receipt_index_sha256"]))
    a.check("Root original record pins",set(c["original_records"])=={"gate_sha256","intake_sha256","plan_sha256"}
        and all(valid_hash(x) for x in c["original_records"].values()))

def validate_frames(z,index,frames_dir,c,b,a):
    a.check("receipt-index identity",index["schema"]=="p196-original38-framed-receipts/v1"
        and index["run_id"]==b["run_id"] and index["job_id"]==c["job"]["id"]
        and index["attempt"]==b["attempt"] and index["head_sha"]==b["head_sha"]
        and index["original_job_log_sha256"]==c["original_job_log_sha256"])
    rows=index["frames"];names=[x["name"] for x in rows]
    a.check("unique original receipt frames",len(names)==len(set(names)) and len(rows)<=200)
    expected=set()
    leaves=["recovery_receipt.json","reuse_prepare_status.json","prepare_status.json","intake.json","new_target_gate/receipt.json"]
    for root in ["restored_original509","new_proof_gate"]:
        for leaf in leaves:
            if z.has(root+"/"+leaf): expected.add(root+"/"+leaf)
        prefix=root+"/lean/verification/"
        for name in z.files:
            if name.startswith(prefix) and re.fullmatch(r"[^/]+/[^/]+/receipt\.json",name[len(prefix):]):
                expected.add(name)
    a.check("complete exact workflow-framed receipt set",set(names)==expected)
    for row in rows:
        safe_name(row["file"]);safe_name(row["name"])
        raw=local_bytes(frames_dir/row["file"],row["sha256"])
        a.check("framed bytes "+row["name"],type(row["bytes"]) is int and len(raw)==row["bytes"])
        a.check("stdout/original ZIP equality "+row["name"],z.read(row["name"],row["sha256"])==raw)
        a.put("evidence/full_receipts/"+row["name"],raw)
    return set(names)

def validate_restoration(z,i,old,config,a,b):
    base="new_proof_gate/evidence/restoration/"
    rb=z.read(base+"recovery_receipt.json",i["restoration_receipt_sha256"]);r=decoded(rb)
    a.check("original and copied restoration receipt",rb==z.read("restored_original509/recovery_receipt.json",digest(rb)))
    a.check("three-object restoration status",r["schema"]=="p196-native37-original-object-restoration/v1"
        and r["status"]=="RESTORED_EXACT_ORIGINAL_NATIVE37_OBJECTS"
        and r["contract_sha256"]==config["recovery_contract_sha256"]
        and r["helper_sha256"]==config["restoration_helper_sha256"]
        and r["core509_sha256"]==config["core509_sha256"]
        and r["acceptance_report_sha256"]==config["acceptance_report_sha256"]
        and r["original_gate_sha256"]==config["original37"]["gate_sha256"])
    a.check("restoration accounting is not acceptance",r["accepted_source_compilations"]==r["accepted_source_compilation_attempts"]==3
        and r["official_replays"]==r["new_acceptances"]==r["new_endpoint_audit_processes"]==r["prior506_compilations"]==0
        and r["prior506_unchanged"] is True and r["original_acceptance_revalidated_by_this_run"] is False)
    a.check("restoration previous closure",r["prior506"]=={"files":1012,"pairs":506,"bytes":285454177,"archive_reads":1})
    a.check("restoration original runtime pin",r["runtime"]=={
        "manifest_sha256":"5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0",
        "entries":5116,"implicit_directories":["checker","checker/.lake"],"regular_bytes":1829387837})
    targets=r["targets"];a.check("exact restoration order",[x["module"] for x in targets]==[x["module"] for x in old[506:]])
    logpins={}
    for row,record in zip(old[506:],targets):
        source="/dev/shm/p196-exact506-completion37/lean/"+row["source_relative"]
        obj="/dev/shm/p196-exact506-completion37/lean/"+row["object_relative"]
        log="recovery_logs/"+row["module"]+".compile.log"
        a.check("restored original object "+row["module"],record["status"]=="MATCHED_ORIGINAL_OBJECT"
            and record["exit_code"]==0 and record["error_class"] is None and record["source_unchanged"] is True
            and record["source_sha256"]==row["source_sha256"]
            and record["expected_object_sha256"]==record["observed_object_sha256"]==row["object_sha256"]
            and record["command"]==[b["tools"]["lean"],"-j1","-o",obj,source]
            and record["cwd"]=="/dev/shm/p196-exact506-completion37/lean" and record["log"]==log
            and record["official_replays"]==record["new_endpoint_audit_processes"]==record["new_acceptance"]==0)
        lograw=z.read(base+log,record["log_sha256"])
        a.check("restoration log copy "+row["module"],lograw==z.read("restored_original509/"+log,record["log_sha256"]))
        logpins[log]=record["log_sha256"]
    a.check("intake restoration log set",i["recovery_compile_log_sha256"]==logpins)
    mr=z.read(base+"restored_payload_manifest.json",i["restored_payload_manifest_sha256"]);m=decoded(mr)
    a.check("payload manifest copies",mr==z.read("restored_original509/restored_payload_manifest.json",digest(mr))
        and digest(mr)==r["restored_payload_manifest_sha256"])
    expected={"lean/"+x[k+"_relative"]:x[k+"_sha256"] for x in old for k in ["source","object"]}
    a.check("exact restored509 map",m["schema"]=="p196-recovered509-original-byte-payload/v1"
        and m["core509_sha256"]==config["core509_sha256"] and m["accepted_count"]==509
        and m["file_count"]==len(m["files"])==len(expected)==1018 and set(m["files"])==set(expected)
        and all(m["files"][n]["sha256"]==h and type(m["files"][n]["bytes"]) is int and m["files"][n]["bytes"]>0 for n,h in expected.items()))
    a.check("restored total byte accounting",m["total_bytes"]==sum(x["bytes"] for x in m["files"].values())
        ==r["payload_bytes"]==i["restored_payload_bytes"] and r["payload_files"]==i["restored_payload_files"]==1018)
    return m

def validate(args,b,a,c,index):
    archive=local_path(args.artifact)
    a.check("original ZIP exact byte count",archive.stat().st_size==c["artifact"]["size_in_bytes"])
    before=archive.stat();a.check("original ZIP exact hash",file_hash(archive)==c["artifact"]["sha256"])
    z=OriginalZip(archive,b["io_bounds"],a);a.archive=z
    frames=validate_frames(z,index,Path(args.receipts).absolute(),c,b,a)
    pinned={name:z.read(name,wanted) for name,wanted in b["pins"].items()}
    manifest=decoded(pinned["published_sources/manifest.json"]);registry=decoded(pinned["published_sources/registry.json"])["Completion38"]
    core=decoded(pinned["published_intake/accepted509_core.json"])
    old=decoded(pinned["published_intake/restored509_rows.json"]);config=decoded(pinned["published_intake/cohort_binding.json"])
    targets=manifest["targets"];names=[r["module"] for r in targets];endpoints=[e for r in targets for e in r["endpoints"]]
    a.check("exact inherited509 ordered tuple core",len(old)==len({r["module"] for r in old})==509 and project(old)==core["pairs"])
    a.check("fixed manifest scope",manifest["accepted_count"]==509 and manifest["new_module_count"]==len(targets)==41
        and manifest["endpoint_audit_count"]==len(endpoints)==len(set(endpoints))==97
        and manifest["accepted509_core_sha256"]==b["pins"]["published_intake/accepted509_core.json"])
    a.check("fixed registry",registry["modules"]==names and registry["endpoints"]==endpoints
        and registry["endpoint_modules"]=={e:r["module"] for r in targets for e in r["endpoints"]})
    have={r["module"] for r in old};a.check("selected disjoint from accepted",not have.intersection(names) and len(set(names))==41)
    rp=c["original_records"];gr=z.read("new_proof_gate/new_target_gate/receipt.json",rp["gate_sha256"]);g=decoded(gr)
    ir=z.read("new_proof_gate/intake.json",rp["intake_sha256"]);i=decoded(ir)
    pr=z.read("new_proof_gate/plan.json",rp["plan_sha256"]);p=decoded(pr)
    work=absolute_name(p["work"]);root=work/"lean"
    a.check("actual original isolated work path",work.name=="p196_exact509_completion38" and p["root"]==str(root))
    def member(path):
        q=absolute_name(path)
        try: relative=q.relative_to(work).as_posix()
        except ValueError: raise ValueError("Recorded path escapes original new-gate work")
        safe_name(relative);return "new_proof_gate/"+relative
    fixed=b["plan_fixed"]
    a.check("all fixed plan bindings",all(p[k]==v for k,v in fixed.items())
        and set(p)==set(fixed)|{"work","root","created_utc","intake_receipt_sha256","accepted","new_targets","tools"})
    a.check("exact plan source rows and inherited rows",p["new_targets"]==targets and p["accepted"]==old
        and p["intake_receipt_sha256"]==digest(ir) and p["tools"]==b["tools"])
    a.check("intake schema and immutable bindings",i["schema"]=="p196-exact509-restored-directory-reuse-intake/v1"
        and i["status"]=="EXACT509_REUSED_ZERO_PROOF_EXECUTION_IN_PREPARE"
        and i["controller_sha256"]==b["pins"]["published_intake/intake_reuse509.py"]
        and i["cohort_binding_sha256"]==b["pins"]["published_intake/cohort_binding.json"]
        and i["observed_core_sha256"]==b["pins"]["published_intake/accepted509_core.json"]
        and i["accepted_manifest_sha256"]==b["pins"]["published_intake/restored509_rows.json"]
        and i["reused_pair_count"]==509 and i["limits"]==fixed["limits"]
        and i["prior_gate_receipt_sha256"]==fixed["prior_gate_receipt_sha256"])
    a.check("intake does not execute prior or new proofs",all(i[k]==0 for k in [
        "accepted_source_compilations","accepted_object_replays","new_source_compilations","new_object_replays",
        "endpoint_audits_executed","archive_reads"]) and i["new_mathematical_credit"] is False
        and i["prior_restoration_accepted_source_compilations"]==3
        and i["prior_restoration_official_replays"]==i["prior_restoration_new_acceptances"]==0)
    a.check("intake tool bindings",i["lean_sha256"]==b["tools"]["lean_sha256"]
        and i["checker_sha256"]==b["tools"]["checker_sha256"] and i["trusted_build_sha256"]==fixed["trusted_build_sha256"])
    a.check("published accepted manifest copied exactly",z.read("new_proof_gate/accepted509.json",i["accepted_manifest_sha256"])==pinned["published_intake/restored509_rows.json"])
    prep=z.obj("new_proof_gate/prepare_status.json")
    a.check("prepared plan receipt",prep["status"]=="PREPARED_NO_PROOF_EXECUTION"
        and prep["plan_sha256"]==digest(pr) and prep["intake_receipt_sha256"]==digest(ir)
        and prep["exact_reused_pairs"]==509 and prep["accepted_to_compile"]==prep["accepted_replays"]==0
        and prep["new_modules"]==41 and prep["new_endpoints"]==97)
    static=z.obj("runtime_and_workflow_records/p196_completion38_static_validation.json")
    a.check("original blocking static gate",static["status"]=="PASS_PINNED_SOURCE_CONTROLLER_DATA_ONLY"
        and static["control_sha256"]==b["pins"]["published_controls/control_manifest.json"]
        and static["source_modules"]==41 and static["endpoint_audits"]==97
        and all(static[k]==0 for k in ["compiler_calls","checker_calls","runtime_executions","accepted_object_reads","artifact_downloads","intake_calls"]))
    restored=validate_restoration(z,i,old,config,a,b)
    accepted=list(old);new=[];object_index=[];outcomes=[];verified_objects=set()
    for row in old:
        a.check("canonical inherited paths "+row["module"],MODULE.fullmatch(row["module"]) is not None
            and row["source_relative"]==row["module"].replace(".","/")+".lean"
            and row["object_relative"]==row["module"].replace(".","/")+".olean")
        pair={"module":row["module"]}
        for kind in ["source","object"]:
            relative="lean/"+row[kind+"_relative"];name="new_proof_gate/"+relative
            pin=z.verify(name,row[kind+"_sha256"])
            a.check("inherited exact "+kind+" "+row["module"],pin["bytes"]==restored["files"][relative]["bytes"])
            pair[kind]={"member":name,**pin}
        object_index.append(pair);verified_objects.add(pair["object"]["member"])
    available=set(have)
    for row in targets:
        a.check("selected source topology "+row["module"],MODULE.fullmatch(row["module"]) is not None
            and row["target_source_path"]==row["module"].replace(".","/")+".lean"
            and all(not d.startswith("P196.") or d in available for d in row["imports"]))
        source=z.read("published_sources/"+str(safe_name(row["source_path"])),row["source_sha256"])
        a.check("complete selected source "+row["module"],len(source)==row["source_utf8_bytes"]
            and z.read("new_proof_gate/lean/"+row["target_source_path"],row["source_sha256"])==source)
        available.add(row["module"])
    records=g["targets"];statuses={"PASSED","FAILED_NOT_ACCEPTED","BLOCKED_MISSING_ACCEPTED_IMPORTS","INCOMPLETE"}
    a.check("gate identity and prior bindings",g["schema"]=="p196-new-cohort-independent-target-gate/v1"
        and g["plan_sha256"]==digest(pr) and g["intake_receipt_sha256"]==digest(ir)
        and g["prior_gate_receipt_sha256"]==fixed["prior_gate_receipt_sha256"]
        and g["requested_new_modules"]==names and g["requested_endpoint_audits"]==97
        and g["accepted_dependency_compilations_in_this_gate"]==g["accepted_dependency_replays"]==0)
    a.check("gate supported original terminal/partial state",g["status"] in {
        "PASSED","FAILED_INDIVIDUAL_RESULTS_PRESERVED","ABORTED_NOT_WHOLE_GATE_ACCEPTED","INCOMPLETE"})
    a.check("gate records are an ordered source prefix",len(records)<=41
        and [x["module"] for x in records]==names[:len(records)] and all(x["status"] in statuses for x in records))
    for position,row in enumerate(targets):
        name=row["module"];path=name.replace(".","/");obj="new_proof_gate/lean/"+path+".olean"
        record=records[position] if position<len(records) else None
        status=record["status"] if record else "NOT_REACHED"
        outcome={"module":name,"status":status,"accepted":False,"original_gate_record":record}
        missing=[d for d in row["imports"] if d.startswith("P196.") and d not in have]
        prefix="new_proof_gate/lean/verification/"+name.replace(".","_")+"/"
        attempts=[n for n in z.files if n.startswith(prefix) and re.fullmatch(r"[^/]+/receipt\.json",n[len(prefix):])]
        a.check("at most one original target attempt "+name,len(attempts)<=1)
        if record:
            a.check("gate target source/endpoints "+name,record["source_sha256"]==row["source_sha256"] and record["endpoints"]==row["endpoints"])
        if status=="NOT_REACHED":
            a.check("unreached has no accepted object or attempt "+name,not z.has(obj) and not attempts)
            outcomes.append(outcome);continue
        if status=="BLOCKED_MISSING_ACCEPTED_IMPORTS":
            a.check("genuine blocked dependencies "+name,bool(missing) and record["missing_imports"]==missing
                and "builder_receipt" not in record and not attempts and not z.has(obj))
            outcomes.append(outcome);continue
        if status in ("PASSED","FAILED_NOT_ACCEPTED"):
            a.check("attempt imports already accepted "+name,not missing)
        built=None;compile_raw=None;builder_member=None
        if "builder_receipt" in record or attempts:
            if "builder_receipt" in record:
                builder_member=member(record["builder_receipt"]);builder_sha=record["builder_receipt_sha256"]
            else:
                a.check("unbound receipt only on interrupted record "+name,status=="INCOMPLETE")
                builder_member=attempts[0];builder_sha=None
                outcome["unbound_interrupted_receipt"]=builder_member
            a.check("original builder receipt path "+name,attempts==[builder_member] and builder_member in frames)
            rb=z.read(builder_member,builder_sha);built=decoded(rb)
            a.check("builder identity/tools "+name,built["module"]==name and built["source_sha256"]==row["source_sha256"]
                and built["source"]==str(root/(path+".lean")) and built["lean_sha256"]==b["tools"]["lean_sha256"]
                and built["checker_sha256"]==b["tools"]["checker_sha256"])
            snapshot=member(built["source_snapshot"])
            a.check("original source snapshot path "+name,snapshot==builder_member.rsplit("/",1)[0]+"/source.lean")
            z.read(snapshot,row["source_sha256"])
            stepnames=[x["name"] for x in built["steps"]]
            a.check("actual builder step prefix "+name,stepnames in [[],["compile"],["compile","official_kernel_replay"]])
            for step in built["steps"]:
                log=member(step["log"]);expected_log=builder_member.rsplit("/",1)[0]+"/"+step["name"]+".log"
                a.check("builder log path "+name+" "+step["name"],log==expected_log)
                raw=z.read(log,step["log_sha256"])
                command=[b["tools"]["lean"],"-j1","-o",str(root/(path+".olean")),str(root/(path+".lean"))] if step["name"]=="compile" else [b["tools"]["checker"],name]
                a.check("exact original command "+name+" "+step["name"],step["command"]==command)
                a.put("evidence/targets/"+name+"/"+step["name"]+".log",raw)
                if step["name"]=="compile": compile_raw=raw
            a.put("evidence/targets/"+name+"/source.lean",z.read(snapshot,row["source_sha256"]))
            outcome["builder_receipt_sha256"]=digest(rb)
        else:
            a.check("successful target has full builder evidence "+name,status!="PASSED")
        if status=="PASSED":
            a.check("original successful compile/replay "+name,built is not None and built["passed"] is True
                and built["source_unchanged"] is True and built["axiom_audit_passed"] is True
                and [x["name"] for x in built["steps"]]==["compile","official_kernel_replay"]
                and all(x["exit_code"]==0 for x in built["steps"])
                and built["olean_sha256"]==record["object_sha256"])
            compile_axioms=parse_axioms(compile_raw.decode("utf-8"))
            a.check("exact compile axiom inventory "+name,compile_axioms==built["axioms"]
                and set(compile_axioms)==set(row["endpoints"])
                and all(set(values)<=ALLOWED_AXIOMS for values in compile_axioms.values()))
            audit=record["imported_endpoint_audit"];audit_source=str(work/"new_target_gate"/(name.replace(".","_")+"_audit.lean"))
            a.check("original imported audit command "+name,audit["command"]==[b["tools"]["lean"],"-j1",audit_source]
                and audit["exit_code"]==0 and audit["error_class"] is None)
            expected=("import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            a.check("exact imported audit source "+name,z.read(member(audit_source),digest(expected))==expected)
            a.check("imported log path "+name,audit["log"]==str(PurePosixPath(audit_source).with_suffix(".log")))
            audit_raw=z.read(member(audit["log"]),audit["log_sha256"]);observed=parse_axioms(audit_raw.decode("utf-8"))
            a.check("original imported audit inventory "+name,observed==record["imported_endpoint_axioms"]==compile_axioms
                and set(observed)==set(row["endpoints"]) and all(set(values)<=ALLOWED_AXIOMS for values in observed.values()))
            pin=z.verify(obj,record["object_sha256"]);a.check("nonempty passed object "+name,pin["bytes"]>0)
            accepted_row={"module":name,"source_relative":path+".lean","object_relative":path+".olean",
                "source_sha256":row["source_sha256"],"object_sha256":record["object_sha256"],"imports":row["imports"],
                "source_path":"original38/"+path+".lean","object_status":"EXACT_ORIGINAL_HOSTED38_PASSED_OBJECT",
                "recovery_action":"ORIGINAL_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION",
                "original_acceptance":{"kind":"hosted38_individual_pass","run_id":b["run_id"],"job_id":c["job"]["id"],
                    "gate_receipt_sha256":digest(gr),"builder_receipt_sha256":record["builder_receipt_sha256"],
                    "imported_audit_log_sha256":audit["log_sha256"],"endpoints":row["endpoints"],"axioms":observed,
                    "source_provenance":row["provenance"]},
                "source_origins":["completion38:"+row["provenance"]["kind"]]}
            accepted.append(accepted_row);new.append(accepted_row);have.add(name);verified_objects.add(obj)
            object_index.append({"module":name,"source":{"member":"new_proof_gate/lean/"+path+".lean",**z.pins["new_proof_gate/lean/"+path+".lean"]},"object":{"member":obj,**pin}})
            outcome.update(accepted=True,object_sha256=record["object_sha256"],endpoint_audits=len(observed))
            a.put("evidence/targets/"+name+"/imported_audit.log",audit_raw)
            a.put("evidence/targets/"+name+"/imported_audit.lean",expected)
        else:
            if "imported_endpoint_audit" in record:
                audit=record["imported_endpoint_audit"]
                audit_source=str(work/"new_target_gate"/(name.replace(".","_")+"_audit.lean"))
                a.check("failed/interrupted imported audit path "+name,
                    audit["command"]==[b["tools"]["lean"],"-j1",audit_source]
                    and audit["log"]==str(PurePosixPath(audit_source).with_suffix(".log")))
                expected=("import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
                audit_source_raw=z.read(member(audit_source),digest(expected))
                audit_raw=z.read(member(audit["log"]),audit["log_sha256"])
                a.put("evidence/targets/"+name+"/imported_audit.lean",audit_source_raw)
                a.put("evidence/targets/"+name+"/imported_audit.log",audit_raw)
                outcome["unaccepted_imported_audit_log_sha256"]=audit["log_sha256"]
            if status=="FAILED_NOT_ACCEPTED": a.check("failed object excluded from active closure "+name,not z.has(obj))
            if record.get("quarantined_object"):
                q=record["quarantined_object"];qp=member(q["path"])
                a.check("quarantine path and nonacceptance "+name,qp=="new_proof_gate/new_target_gate/quarantine/"+name.replace(".","_")+".olean" and q["accepted"] is False)
                pin=z.verify(qp,q["sha256"]);a.check("quarantine byte count "+name,pin["bytes"]==q["bytes"])
                outcome["quarantined_object"]={"member":qp,**pin,"accepted":False}
            if status=="INCOMPLETE" and z.has(obj):
                pin=z.verify(obj,None);outcome["partial_unaccepted_object"]={"member":obj,**pin,"accepted":False}
        outcomes.append(outcome)
    actual_objects={n for n in z.files if n.startswith("new_proof_gate/lean/") and n.endswith(".olean")}
    partial={x["partial_unaccepted_object"]["member"] for x in outcomes if "partial_unaccepted_object" in x}
    a.check("no unknown active object payloads",actual_objects==verified_objects|partial)
    failed=[x["module"] for x in outcomes if x["status"]=="FAILED_NOT_ACCEPTED"]
    blocked=[x["module"] for x in outcomes if x["status"]=="BLOCKED_MISSING_ACCEPTED_IMPORTS"]
    audits=sum(len(x["original_acceptance"]["endpoints"]) for x in new)
    if g["status"] in ("PASSED","FAILED_INDIVIDUAL_RESULTS_PRESERVED"):
        a.check("finished full gate summary",len(records)==41 and "finished_utc" in g
            and g["accepted_object_pairs_unchanged"]==509 and g["new_objects_checked"]==len(new)
            and g["endpoint_audits_checked"]==audits and g["failed_modules"]==failed and g["blocked_modules"]==blocked
            and all(x["status"]!="INCOMPLETE" for x in outcomes))
        a.check("whole-gate result is exact", (g["status"]=="PASSED")== (len(new)==41 and audits==97))
    a.check("exact ordered accepted extension",accepted[:509]==old and len(accepted)==len(have)==509+len(new))
    after=archive.stat()
    a.check("original archive not mutated during validation",(before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==
        (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns))
    count=len(accepted);newcore={"schema":f"p196-exact{count}-core-from-hosted38/v1",
        "previous_accepted_count":509,"previous_core_sha256":b["pins"]["published_intake/accepted509_core.json"],
        "individual_passes":len(new),"individual_endpoint_audits":audits,"whole_original_gate_passed":g["status"]=="PASSED",
        "original_gate_receipt_sha256":digest(gr),"original_intake_sha256":digest(ir),"original_plan_sha256":digest(pr),
        "original_controller_commit":b["head_sha"],"execution_context":"HOSTED_ORIGINAL38",
        "original_run_id":b["run_id"],"original_job_id":c["job"]["id"],"original_attempt":1,
        "original_artifact_id":c["artifact"]["id"],"original_artifact_sha256":c["artifact"]["sha256"],"pairs":project(accepted)}
    a.report("accepted_core.json",newcore);a.report("accepted_manifest.json",accepted);a.report("accepted_new.json",new)
    a.report("outcomes.json",{"whole_gate_status":g["status"],"selected":41,"passed":len(new),"failed":len(failed),"blocked":len(blocked),
        "incomplete":sum(x["status"]=="INCOMPLETE" for x in outcomes),"not_reached":sum(x["status"]=="NOT_REACHED" for x in outcomes),"targets":outcomes})
    a.report("accepted_source_object_index.json",{"artifact":c["artifact"],"accepted_count":count,"pairs":object_index})
    a.put("evidence/plan.json",pr);a.put("evidence/accepted509.json",pinned["published_intake/restored509_rows.json"])
    a.report("artifact_inventory_summary.json",z.inventory)
    report={"schema":"p196-original38-independent-individual-acceptance/v1","status":"PASS",
        "run_id":b["run_id"],"job_id":c["job"]["id"],"head_sha":b["head_sha"],"artifact_id":c["artifact"]["id"],
        "original_artifact_sha256":c["artifact"]["sha256"],"validator_sha256":digest(local_bytes(HERE/"validate_original38.py")),
        "bindings_sha256":BINDINGS_SHA,"context_sha256":args.context_sha256,"receipt_index_sha256":c["receipt_index_sha256"],
        "previous_pairs_unchanged":509,"new_passes":len(new),
        "new_endpoint_audits":audits,"accepted_count":count,"failed":len(failed),"blocked":len(blocked),
        "whole_original_gate_passed":g["status"]=="PASSED","original_gate_status":g["status"],
        "accepted_core_sha256":digest(encoded(newcore)),"accepted_manifest_sha256":digest(encoded(accepted)),
        "check_count":len(a.checks),"original_stdout_frames_compared":len(frames),"source_compilations":0,"object_replays":0,
        "endpoint_audits_executed":0,"project_python_imports":0,"network_calls":0,"original_job_log_refetched":False,
        "archive_open_count":1,"historical_receipts_reaudited":False,"restoration_is_not_new_acceptance":True,
        "new_mathematical_acceptance_is_original_execution_only":True,"elapsed_seconds":time.monotonic()-a.started}
    return report

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for flag in ["artifact","context","context-sha256","receipts","output"]: p.add_argument("--"+flag,required=True)
    args=p.parse_args();b=decoded(local_bytes(HERE/"bindings.json",BINDINGS_SHA))
    context_path=local_path(args.context);archive=local_path(args.artifact);receipts=Path(args.receipts).absolute()
    require(receipts.anchor=="/" and ".." not in receipts.parts,"Noncanonical receipt directory")
    for q in [receipts,*receipts.parents]: require(not q.is_symlink(),"Symlink receipt directory")
    require(receipts.is_dir(),"Missing Root receipt directory")
    output=local_path(args.output,existing=False)
    require(not output.exists(),"Fresh output directory required")
    for source in [context_path,archive,receipts,HERE]:
        require(output!=source and output not in source.parents and source not in output.parents,"Output overlaps evidence inputs")
    raw=local_bytes(context_path,args.context_sha256);c=decoded(raw)
    output.mkdir(parents=True,exist_ok=False);a=Audit(output)
    try:
        check_context(c,b,a)
        iraw=local_bytes(receipts/"receipt_index.json",c["receipt_index_sha256"]);index=decoded(iraw)
        a.put("context.json",raw);a.put("receipt_index.json",iraw)
        result=validate(args,b,a,c,index)
        a.flush_checks();a.report("review.json",result);print(json.dumps(result,sort_keys=True))
    except BaseException as exc:
        if not (output/"checks.json").exists(): a.flush_checks()
        failure={"schema":"p196-original38-independent-individual-acceptance/v1","status":"FAILED_NO_ACCEPTANCE_AUTHORIZATION",
            "error_class":type(exc).__name__,"error":str(exc)[:1500],"check_count":len(a.checks),
            "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,"network_calls":0}
        if not (output/"failure.json").exists(): a.report("failure.json",failure)
        raise
    finally:
        if a.archive: a.archive.close()

if __name__=="__main__": main()
