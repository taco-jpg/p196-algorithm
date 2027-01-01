#!/usr/bin/env python3
"""Resume one retained inspection archive through bounded immutable parts; no original reacquisition."""
from pathlib import Path
import argparse,base64,copy,hashlib,importlib.util,io,json,os,re,resource,signal,sys,time,urllib.parse,zipfile,zlib

CONFIG_PIN = {"bytes":12569,"sha256":"366e4635aaeb5f1f1a60febf292f4b6d28f21a86946aea4ad821c9c367a8b368","git_blob":"cebd73aafd7500d5137699a90e1f2fa1942fb42e"}
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
OLD=ROOT/".github/public-p196-row-format-custody"
RAW_PART_BYTES=786432
DIRECT_BYTES=131072
MAX_PART_BYTES=1048577
MAX_POST_BYTES=1048640
EVIDENCE=None
DELIVERIES={}
BUDGET=None

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def need(condition,message):
    if not condition:raise ValueError(message)

def load_literal():
    path=OLD/"archive_inspection.py"
    expected={"bytes":35785,"sha256":"a215c387e5daba59b6ddabd2196fd01560ef8494cea4f37eb582055d95fdd124","git_blob":"cc519564d1d6c965945765f056c1f4201a3db908"}
    need(path.is_file() and not path.is_symlink() and path.resolve()==path.absolute()
         and pin(path.read_bytes())==expected,"Whole literal original custody adapter")
    spec=importlib.util.spec_from_file_location("retained_resume_literal_C",path)
    value=importlib.util.module_from_spec(spec);sys.modules[spec.name]=value;spec.loader.exec_module(value)
    return value

C=load_literal()
M,O,G=C.M,C.O,C.G

def encoded(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=True,allow_nan=False)+"\n").encode("ascii")

def whole(path,wanted=None,maximum=100663296):
    return C.whole(path,wanted,maximum)

def local_files():
    return {name:pin(whole(HERE/name)) for name in ("resume_retained.py","test_resume_retained.py","configuration.json")}

def original_config(cfg):
    raw=whole(OLD/"configuration.json",cfg["original_configuration"])
    need(pin(raw)==C.CONFIG_PIN,"Literal original profile, not a retargeted acceptance profile")
    return M.strict(raw)

def root_scope(raw,wanted,cfg,files,now,env,event):
    need(M.identity(wanted) and pin(raw)==wanted,"Separately pinned genuine Root resume INPUT")
    x=M.strict(raw)
    fields={"schema","status","configuration","files","latest_derivative","historical_failure",
            "not_before","expires","activation","latest_derivative_ZIP_requests","original_inspection_ZIP_requests",
            "original_LOG_requests","whole_original_zip_create_requests","automatic_retry","ref_updates",
            "native_acceptance","formatting_authority"}
    need(type(x) is dict and set(x)==fields
         and x["schema"]=="p196.retained-format-custody.Root-INPUT.v1"
         and x["status"]=="ROOT_AUTHORIZED_SINGLE_RETAINED_DERIVATIVE_RESUME"
         and encoded(x["configuration"])==encoded(CONFIG_PIN) and encoded(x["files"])==encoded(files)
         and encoded(x["latest_derivative"])==encoded(cfg["latest_derivative"])
         and encoded(x["historical_failure"])==encoded(cfg["historical_failure"]),"Exact finite derivative-only selection")
    for key,n in (("latest_derivative_ZIP_requests",1),("original_inspection_ZIP_requests",0),
                  ("original_LOG_requests",0),("whole_original_zip_create_requests",0),("ref_updates",0)):
        need(type(x[key]) is int and x[key]==n,"Strict finite request and mutation counts")
    need(x["automatic_retry"] is False and x["native_acceptance"] is False and x["formatting_authority"] is None,
         "No retry, native or formatting authority")
    begin,end=G.timestamp(x["not_before"]),G.timestamp(x["expires"])
    need(begin<=now<end and 0<end-begin<=28800,"Finite current Root lease")
    a=x["activation"]
    need(type(a) is dict and set(a)=={"ref","workflow_path","workflow_name","job","actor","actor_id","parent"}
         and type(a["parent"]) is dict and set(a["parent"])=={"commit","tree"}
         and all(type(a["parent"][k]) is str and re.fullmatch("[0-9a-f]{40}",a["parent"][k]) for k in ("commit","tree"))
         and type(a["actor"]) is str and 0<len(a["actor"])<=100
         and type(a["actor_id"]) is str and re.fullmatch("[1-9][0-9]{0,19}",a["actor_id"]),
         "Exact activation parent and actor")
    need(a["ref"]==cfg["branch"] and a["workflow_path"]==cfg["workflow_path"]
         and a["workflow_name"]==cfg["workflow"] and a["job"]==cfg["job"],"Exact new resume workflow only")
    ec={k:cfg[k] for k in ("repository","repository_id","repository_owner_id")}
    ec["original"]={"head":cfg["latest_derivative"]["head"],"run_id":cfg["latest_derivative"]["run"]}
    return x,G.event_scope(x,ec,env,event)

def once(key):
    need(key in M.J["derivative_requests"] and M.J["derivative_requests"][key]==0,
         "One latest-derivative request, with no retry")
    M.J["derivative_requests"][key]=1
    if key=="ZIP":M.J["latest_derivative_ZIP_requests"]=1
    M.persist_journal()

def derivative_metadata(values,cfg):
    view={k:cfg[k] for k in ("repository","repository_id","branch")}
    view["original"]=cfg["latest_derivative"]
    return C.original_metadata(values["run"],values["job"],values["artifact"],view)

def acquire_latest(cfg):
    selected=cfg["latest_derivative"];raws={};values={}
    for key,path in (("run","/actions/runs/"+str(selected["run"])),("job","/actions/jobs/"+str(selected["job"])),
                     ("artifact","/actions/artifacts/"+str(selected["artifact"]))):
        once(key);_,raw=O.api_json(path,"derivative-"+key);raws[key]=raw;values[key]=M.strict(raw)
    derivative_metadata(values,cfg)
    once("ZIP")
    raw,location=O.request(O.API+"/actions/artifacts/"+str(selected["artifact"])+"/zip",
                           selected["bytes"],auth=True,redirect=True)
    if location is not None:
        G.signed_url(location)
        need(M.J["signed_download_requests"]==0,"Single derivative signed-storage request")
        M.J["signed_download_requests"]=1;M.J["signed_download_host"]=urllib.parse.urlsplit(location).hostname
        M.persist_journal()
        raw,redirect=O.request(location,selected["bytes"],auth=False)
        need(redirect is None,"No derivative redirect chain")
    need(len(raw)==selected["bytes"] and hashlib.sha256(raw).hexdigest()==selected["sha256"],
         "Whole exact latest derivative ZIP")
    O.save("latest-derivative.zip",raw)
    return raw,raws

def decode_wrapper(raw,spec,limits):
    need(type(raw) is bytes and len(raw)==spec["bytes"]
         and hashlib.sha256(raw).hexdigest()==spec["sha256"],"Exact whole wrapper digest")
    if spec.get("git_blob") is not None:need(pin(raw)["git_blob"]==spec["git_blob"],"Whole wrapper Git identity")
    expected=spec["members"];files={};inventory=[];expanded=0
    need(type(expected) is dict and len(expected)==spec["regular_files"],"Exact configured wrapper domain")
    O.MAX_MEMBER=limits["local_file_bytes"]
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        need(0<len(infos)<=192 and all(i.orig_filename==i.filename for i in infos),
             "Finite wrapper directory without truncated filenames")
        names=[O.ordinary_member(i) for i in infos]
        need(len(names)==len(set(names)),"No duplicate wrapper members")
        regular={i.filename for i in infos if not i.is_dir()}
        need(regular==set(expected),"Exact complete wrapper regular-file domain")
        prefixes={"/".join(name.split("/")[:n])+"/" for name in regular for n in range(1,len(name.split("/")))}
        for info in infos:
            name=info.filename
            need(all(32<=ord(c)<127 for c in name) and len(name)<=limits["member_path_bytes"]
                 and len(name.rstrip("/").split("/"))<=limits["max_member_depth"],"Bounded plain wrapper path")
            need(not info.is_dir() or name in prefixes and name.rstrip("/") not in regular,
                 "Only required wrapper directories without file collisions")
            bits=name.rstrip("/").split("/")
            need(not any("/".join(bits[:n]) in regular for n in range(1,len(bits))),"No wrapper file parent")
            expanded+=info.file_size
            need(expanded<=limits["expanded_bytes"],"Finite full wrapper expansion")
            if info.is_dir():
                inventory.append({"path":name,"directory":True,"bytes":0,"crc32":info.CRC});continue
            wanted=expected[name]
            need(type(wanted["maximum_bytes"]) is int and 0<=info.file_size<=wanted["maximum_bytes"],
                 "Finite role-specific wrapper member")
            chunks=[];amount=0;crc=0
            with archive.open(info,"r") as stream:
                while True:
                    block=stream.read(1048576)
                    if not block:break
                    amount+=len(block);need(amount<=info.file_size,"Exact wrapper member length")
                    chunks.append(block);crc=zlib.crc32(block,crc)
            body=b"".join(chunks);identity=pin(body)
            need(amount==info.file_size and crc&0xffffffff==info.CRC,"Complete wrapper CRC read")
            if wanted["identity"] is not None:
                need(M.identity(wanted["identity"]) and identity==wanted["identity"],"Exact wrapper member identity")
            if wanted["crc32"] is not None:need(wanted["crc32"]==info.CRC,"Exact retained wrapper CRC")
            files[name]=body
            inventory.append({"path":name,"directory":False,"identity":identity,"crc32":info.CRC})
    need(set(files)==set(expected),"No omitted wrapper file")
    return files,inventory,expanded

def failure_records(failure_raw,journal_raw,cfg):
    need(pin(failure_raw)==cfg["historical_failure"]["record"]
         and pin(journal_raw)==cfg["historical_failure"]["journal"],"Literal failed write and journal")
    failure=M.strict(failure_raw);journal=M.strict(journal_raw)
    need(encoded(failure["journal"])==encoded(journal)
         and failure["schema"]=="p196.public-row-format.custody-failure.v1"
         and failure["status"]=="FAILED_OR_INCOMPLETE"
         and failure["error_type"]=="RuntimeError" and failure["error"]=="Exact repository API request failed"
         and failure["published"]=={} and failure["Root_formatting_authority"] is None
         and failure["native_acceptance"] is False and type(failure["ref_updates"]) is int and failure["ref_updates"]==0,
         "Preserved original failure, without an inferred HTTP cause")
    pending=journal["pending_immutable_write"]
    need(set(pending)=={"identity","role","state"} and pending["identity"]==cfg["original_archive"]
         and pending["role"]=="archive/original.zip" and pending["state"]=="INTENT_NO_RETRY"
         and type(journal["immutable_blob_create_intents"]) is int and journal["immutable_blob_create_intents"]==1
         and type(journal["immutable_blob_readbacks"]) is int and journal["immutable_blob_readbacks"]==0
         and encoded(journal["original_requests"])==encoded({"ZIP":1,"artifact":1,"job":1,"run":1}),
         "Historical uncertain whole CREATE is never replayed")
    return failure,journal,pending

def validate_history(outer,inner,inner_inventory,old_cfg,cfg):
    paths=cfg["retained_paths"]
    failure_raw=inner[paths["failure"]];journal_raw=inner[paths["journal"]]
    failure,journal,pending=failure_records(failure_raw,journal_raw,cfg)
    need(outer["selected/failure.json"]==failure_raw and outer["selected/request-journal.json"]==journal_raw,
         "Exact diagnostic copies of both original failure records")
    diagnosis=M.strict(outer["failure-inspection.json"])
    need(diagnosis["schema"]=="p196.Root.retained-custody-failure-inspection.v1"
         and diagnosis["status"]=="PASS_COMPLETE_FAILURE_WRAPPER"
         and diagnosis["provider"]==cfg["diagnostic_provider"]
         and diagnosis["wrapper"]=={k:cfg["inner_wrapper"][k] for k in ("bytes","sha256","git_blob")}
         and diagnosis["wrapper_artifact"]==cfg["historical_failure"]["artifact"]
         and diagnosis["original_archive_retained"]==cfg["original_archive"]
         and encoded(diagnosis["inventory"])==encoded(inner_inventory)
         and encoded(diagnosis["journal"])==encoded(M.strict(outer["request-journal.json"]))
         and diagnosis["formatting_authority"] is None and diagnosis["native_acceptance"] is False,
         "Whole nested wrapper provenance and complete original inventory")
    for key,raw in ((paths["failure"],failure_raw),(paths["journal"],journal_raw)):
        row=diagnosis["selected"][key]
        need(set(row)=={"identity","complete_utf8"} and row["identity"]==pin(raw)
             and row["complete_utf8"].encode("utf-8")==raw,"Literal selected diagnostic text")
    h=cfg["historical_failure"]
    records={key:M.strict(outer["providers/wrapper-"+key+".json"]) for key in ("run","job","artifact")}
    run,job,artifact=records["run"],records["job"],records["artifact"]
    for obj,key in ((run,"id"),(run,"run_attempt"),(job,"id"),(job,"run_id"),(job,"run_attempt"),
                    (artifact,"id"),(artifact,"size_in_bytes")):
        need(type(obj.get(key)) is int,"Strict retained metadata integer")
    need(run["id"]==h["run"] and run["run_attempt"]==1 and run["head_sha"]==h["head"]
         and run["status"]=="completed" and run["conclusion"]=="failure"
         and run["path"]==old_cfg["workflow_path"] and run["name"]==old_cfg["workflow"]
         and run["repository"]["id"]==cfg["repository_id"] and run["repository"]["full_name"]==cfg["repository"],
         "Exact retained failed original custody run")
    need(job["id"]==h["job"] and job["run_id"]==h["run"] and job["run_attempt"]==1
         and job["name"]=="custody" and job["head_sha"]==h["head"]
         and job["status"]=="completed" and job["conclusion"]=="failure","Exact retained failed custody job")
    wr=artifact["workflow_run"]
    need(artifact["id"]==h["artifact"] and artifact["name"]==h["artifact_name"] and artifact["expired"] is False
         and artifact["size_in_bytes"]==cfg["inner_wrapper"]["bytes"]
         and artifact["digest"]=="sha256:"+cfg["inner_wrapper"]["sha256"]
         and type(wr.get("id")) is int and wr["id"]==h["run"] and wr["head_sha"]==h["head"]
         and wr["repository_id"]==wr["head_repository_id"]==cfg["repository_id"],
         "Retained failed-custody wrapper metadata")
    original={key:M.strict(inner[paths["original_provider_prefix"]+key+".json"]) for key in ("run","job","artifact")}
    C.original_metadata(original["run"],original["job"],original["artifact"],old_cfg)
    old_files=C.local_files(whole(OLD/"configuration.json",C.CONFIG_PIN))
    prior_cfg=M.strict(whole(ROOT/".github/public-p196-full-domain-custody/custody.json"))
    M.validate_custody_cases(inner[paths["prior12"]],prior_cfg)
    C.validate_new_cases(inner[paths["old20"]],old_files,cfg["historical_provider"])
    need(inner[paths["prior12"]]==inner["p196-row-format-custody-job/prior12.json"]
         and inner[paths["old20"]]==inner["p196-row-format-custody-job/cases.json"],
         "Both complete historical case copies literal")
    grant=M.strict(inner[paths["old_root_input"]])
    need(grant["configuration"]==C.CONFIG_PIN and grant["files"]==old_files
         and grant["original"]==old_cfg["original"] and grant["status"]=="ROOT_AUTHORIZED_SINGLE_ORIGINAL_FORMAT_ARCHIVE_CUSTODY"
         and grant["native_acceptance"] is False and grant["formatting_authority"] is None,
         "Historical grant retained as data, without renewed authority")
    need(pin(inner[paths["original_zip"]])==cfg["original_archive"],"Retained whole original ZIP byte identity")
    return {"status":"PASS_EXACT_HISTORICAL_FAILURE_AND32_CASES","failure":pin(failure_raw),"journal":pin(journal_raw),
            "prior12":pin(inner[paths["prior12"]]),"prior20":pin(inner[paths["old20"]]),
            "historical_pending_write":pending,"historical_actual_cases":32,
            "uncertain_write_retried":False,"HTTP_failure_cause":None,"native_acceptance":False}

def planned_row(role,maximum,transport,identity=None):
    need(type(role) is str and role and not role.startswith("/") and "\\" not in role
         and all(x not in ("",".","..") for x in role.split("/")),"Exact finite delivery role")
    need(type(maximum) is int and 0<=maximum<=100663296 and transport in ("utf8","base64"),
         "Unchanged physical raw report bound")
    if identity is not None:need(M.identity(identity) and identity["bytes"]<=maximum,"Exact planned whole identity")
    if transport=="utf8":need(maximum<=DIRECT_BYTES,"Only small direct UTF-8 records")
    count=1 if transport=="utf8" else max(1,(maximum+RAW_PART_BYTES-1)//RAW_PART_BYTES)
    return {"maximum_bytes":maximum,"transport":transport,"identity":identity,"maximum_posts":count}

def configuration_budget(cfg,old_cfg):
    """Conservative complete role domain, including bounded unknown provider and fresh-case sizes."""
    rows={}
    def add(role,size,parts=False):
        need(role not in rows,"No duplicate declared publication role")
        transport="base64" if parts or size>DIRECT_BYTES else "utf8"
        rows[role]=planned_row(role,size,transport)
    for role,size in (("archives/latest-derivative.zip",cfg["latest_derivative"]["bytes"]),
                      ("archives/retained-failure-wrapper.zip",cfg["inner_wrapper"]["bytes"]),
                      ("archives/original-inspection.zip",cfg["original_archive"]["bytes"])):
        add(role,size,True)
    for name,row in cfg["outer_wrapper"]["members"].items():
        if name!="retained-failure-wrapper.zip":add("outer-members/"+name,row["maximum_bytes"])
    for name,row in cfg["inner_wrapper"]["members"].items():
        if name!=cfg["retained_paths"]["original_zip"]:add("inner-members/"+name,row["maximum_bytes"])
    for row in old_cfg["report_members"].values():add("original-members/"+row["path"],row["identity"]["bytes"])
    for name,identity in old_cfg["supporting_members"].items():add("original-members/"+name,identity["bytes"])
    spec=old_cfg["pair_payload"];position=0
    for n in range(spec["part_count"]):
        size=min(spec["part_bytes"],spec["whole"]["bytes"]-position);position+=size
        add("original-members/"+spec["part_directory"]+"/%04d.bin"%n,size,True)
    need(position==spec["whole"]["bytes"] and spec["part_count"]==25,"All25 original pair parts declared")
    for name in ("run","job","artifact"):add("providers/latest-"+name+".json",131072)
    add("inputs/Root-INPUT.json",131072);add("inputs/configuration.json",131072)
    for name in ("literal12.json","literal20.json","resume24.json"):add("inputs/"+name,1048576)
    for role,row in cfg["publication_reserves"].items():
        need(role not in rows,"Disjoint finite output reserves")
        rows[role]=planned_row(role,row["maximum_bytes"],row["transport"])
    total=sum(row["maximum_posts"] for row in rows.values())
    need(total<=cfg["limits"]["max_blob_writes"]==768
         and sum(row["maximum_bytes"] for row in rows.values())<=cfg["limits"]["local_total_bytes"],
         "Complete configured upper bounds fit unchanged write and evidence caps")
    return {"roles":rows,"successful_publication_upper_bound":total}

def publication_plan(payloads,reserves,limits):
    need(type(payloads) is dict and type(reserves) is dict and not set(payloads)&set(reserves),"Disjoint complete publication domain")
    rows={}
    for role,entry in payloads.items():
        need(set(entry)=={"body","transport"} and type(entry["body"]) is bytes,"Whole measured publication input")
        rows[role]=planned_row(role,len(entry["body"]),entry["transport"],pin(entry["body"]))
    for role,entry in reserves.items():
        need(set(entry)=={"maximum_bytes","transport"},"Finite complete output reserve")
        rows[role]=planned_row(role,entry["maximum_bytes"],entry["transport"])
    total=sum(row["maximum_posts"] for row in rows.values())
    need(type(limits["max_blob_writes"]) is int and limits["max_blob_writes"]==768
         and total<=limits["max_blob_writes"],"Complete worst-case publication fits unchanged768 writes")
    need(sum(row["maximum_bytes"] for row in rows.values())<=limits["local_total_bytes"],
         "Complete planned raw evidence fits unchanged2GiB")
    return {"schema":"p196.retained-format-custody.publication-budget.v1","roles":rows,
            "successful_publication_upper_bound":total,"maximum_blob_writes":768,
            "raw_part_bytes":RAW_PART_BYTES,"maximum_base64_part_bytes":MAX_PART_BYTES,
            "maximum_POST_body_bytes":MAX_POST_BYTES,"alias_deduplication_needed":False,
            "original_whole_CREATE_retried":False,"native_acceptance":False}

def bounded_post(role,raw):
    need(BUDGET is not None and type(raw) is bytes and len(raw)<=MAX_PART_BYTES,
         "Precomputed bounded publication only")
    raw.decode("utf-8","strict")
    need(len(O.encoded({"content":raw.decode("utf-8"),"encoding":"utf-8"}))<=MAX_POST_BYTES,
         "Finite complete JSON POST body")
    need(M.J["pending_immutable_write"] is None
         and M.J["immutable_blob_create_intents"]<BUDGET["successful_publication_upper_bound"],
         "No pending write retry and no unbudgeted publication")
    return M.post_verified(role,raw)

def deliver(role,raw):
    need(BUDGET is not None and role in BUDGET["roles"] and role not in DELIVERIES,"Once-only budgeted whole delivery")
    row=BUDGET["roles"][role];identity=pin(raw)
    need(type(raw) is bytes and len(raw)<=row["maximum_bytes"]
         and (row["identity"] is None or identity==row["identity"]),"Exact or bounded complete delivery")
    if row["transport"]=="utf8":
        saved=bounded_post(role,raw)
        result={"whole":identity,"whole_hosted":True,"encoding":"utf-8","direct":saved,
                "whole_readback":True,"complete_byte_inverse":True}
    else:
        parts=[];rebuilt=0;sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0")
        for number,start in enumerate(range(0,max(1,len(raw)),RAW_PART_BYTES)):
            block=raw[start:start+RAW_PART_BYTES];encoded_part=base64.b64encode(block)+b"\n"
            need(len(encoded_part)<=MAX_PART_BYTES and base64.b64decode(encoded_part[:-1],validate=True)==block,
                 "Complete bounded base64 part inverse")
            part_role="parts/"+role+"/%04d.base64.txt"%number
            saved=bounded_post(part_role,encoded_part)
            parts.append({"offset":start,"end":start+len(block),"raw_identity":pin(block),
                          "base64_utf8":saved,"role":part_role,"whole_readback":True})
            rebuilt+=len(block);sha.update(block);git.update(block)
        need(rebuilt==len(raw) and {"bytes":rebuilt,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}==identity
             and len(parts)<=row["maximum_posts"],"Full ordered raw byte inverse")
        result={"whole":identity,"whole_hosted":False,"encoding":"base64; one terminal LF per UTF-8 part",
                "raw_part_bytes":RAW_PART_BYTES,"parts":parts,"complete_byte_inverse":True}
    DELIVERIES[role]=result
    return result

def reconstruct_delivery(record,read):
    """Pure read-side inverse used by owned cases and documented for Root recovery."""
    need(type(record) is dict and M.identity(record.get("whole")) and record.get("complete_byte_inverse") is True,
         "Exact delivery envelope")
    if record.get("whole_hosted") is True:
        need(set(record)=={"whole","whole_hosted","encoding","direct","whole_readback","complete_byte_inverse"}
             and record.get("encoding")=="utf-8" and record.get("direct")==record["whole"]
             and record.get("whole_readback") is True,"Exact direct whole delivery")
        body=read(record["direct"]);need(pin(body)==record["whole"],"Whole direct identity");return body
    need(set(record)=={"whole","whole_hosted","encoding","raw_part_bytes","parts","complete_byte_inverse"}
         and record.get("whole_hosted") is False
         and record.get("encoding")=="base64; one terminal LF per UTF-8 part"
         and record.get("raw_part_bytes")==RAW_PART_BYTES and type(record.get("parts")) is list
         and len(record["parts"])==max(1,(record["whole"]["bytes"]+RAW_PART_BYTES-1)//RAW_PART_BYTES),
         "Explicit parts-only whole identity")
    chunks=[];position=0;roles=set();prefix=None
    for number,part in enumerate(record["parts"]):
        need(type(part) is dict and set(part)=={"offset","end","raw_identity","base64_utf8","role","whole_readback"},
             "Exact complete part fields")
        role=part["role"];suffix="/%04d.base64.txt"%number
        need(type(role) is str and role.startswith("parts/") and role.endswith(suffix) and role not in roles
             and all(x not in ("",".","..") for x in role.split("/")) and "\\" not in role,
             "Exact unique ordered part role")
        base=role[:-len(suffix)]
        need(prefix is None or prefix==base,"One exact delivery part namespace")
        prefix=base;roles.add(role)
        need(type(part["offset"]) is int and type(part["end"]) is int and part["offset"]==position
             and M.identity(part["raw_identity"]) and M.identity(part["base64_utf8"])
             and part["whole_readback"] is True,"Strict contiguous delivered part")
        text=read(part["base64_utf8"])
        need(pin(text)==part["base64_utf8"] and len(text)<=MAX_PART_BYTES and text.endswith(b"\n")
             and text.count(b"\n")==1,"Whole bounded base64 part")
        block=base64.b64decode(text[:-1],validate=True)
        need(base64.b64encode(block)+b"\n"==text and pin(block)==part["raw_identity"]
             and len(block)==min(RAW_PART_BYTES,record["whole"]["bytes"]-position)
             and part["end"]==position+len(block),"Exact canonical base64 and raw part")
        chunks.append(block);position+=len(block)
    body=b"".join(chunks)
    need(position==record["whole"]["bytes"] and pin(body)==record["whole"],"Complete delivered raw whole identity")
    return body

def validate_resume_cases(raw,files,provider):
    row=M.strict(raw)
    names=sorted(re.findall(r"^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):",
                           whole(HERE/"test_resume_retained.py").decode("utf-8"),re.M))
    need(type(row) is dict and row.get("schema")=="p196.retained-format-custody.owned-cases.v1"
         and row.get("status")=="PASS" and type(row.get("testsRun")) is int and row["testsRun"]==len(names)==24
         and row.get("case_names")==row.get("started")==row.get("passed")==names
         and all(row.get(k)==[] for k in ("failures","errors","skipped","expectedFailures","unexpectedSuccesses"))
         and row.get("source_files_before")==files==row.get("source_files_after")
         and row.get("provider")==provider and type(row.get("endpoint_requests")) is int and row["endpoint_requests"]==0
         and row.get("native_execution") is False,"All24 exact current cases without skips or endpoint activity")
    return row

def payloads_for_delivery(archives,outer,inner,selected,metadata,inputs,cfg):
    rows={}
    def add(role,raw,parts=False):
        need(role not in rows and type(raw) is bytes,"Unique complete retained payload")
        transport="base64" if parts or len(raw)>DIRECT_BYTES else "utf8"
        if transport=="utf8":raw.decode("utf-8","strict")
        rows[role]={"body":raw,"transport":transport}
    for role,raw in archives.items():add(role,raw,True)
    for name,raw in outer.items():
        if name!="retained-failure-wrapper.zip":add("outer-members/"+name,raw)
    for name,raw in inner.items():
        if name!=cfg["retained_paths"]["original_zip"]:add("inner-members/"+name,raw)
    for name,raw in selected.items():
        add("original-members/"+name,raw,name.startswith(cfg["pair_directory"]+"/"))
    for name,raw in metadata.items():add("providers/latest-"+name+".json",raw)
    for name,raw in inputs.items():add("inputs/"+name,raw)
    return rows

def main():
    global EVIDENCE,BUDGET
    parser=argparse.ArgumentParser()
    for name in ("root-input","root-input-pin","prior-cases","original-cases","resume-cases","evidence"):
        parser.add_argument("--"+name,required=True)
    args=parser.parse_args()
    cfg_raw=whole(HERE/"configuration.json",CONFIG_PIN);cfg=M.strict(cfg_raw)
    need(cfg["schema"]=="p196.retained-format-custody.configuration.v1"
         and cfg["Root_INPUT"] is None and cfg["Root_formatting_authority"] is None
         and cfg["production_DATA"] is None and cfg["current_owner_admission"] is None
         and cfg["native_acceptance"] is False and cfg["ref_updates"]==0,"Inert exact resume profile")
    old_cfg=original_config(cfg);limits=cfg["limits"]
    for key,name in ((resource.RLIMIT_CPU,"cpu_seconds"),(resource.RLIMIT_AS,"address_space_bytes"),
                     (resource.RLIMIT_STACK,"stack_bytes"),(resource.RLIMIT_FSIZE,"local_file_bytes")):
        need(limits[name]==old_cfg["limits"][name],"Literal existing resource guard")
        resource.setrlimit(key,(limits[name],limits[name]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    need(limits["local_total_bytes"]==old_cfg["limits"]["local_total_bytes"]==2147483648
         and limits["max_blob_writes"]==old_cfg["limits"]["max_blob_writes"]==768
         and limits["max_blob_bytes"]==old_cfg["limits"]["max_blob_bytes"]==100663296
         and limits["wall_seconds"]==old_cfg["limits"]["wall_seconds"]==1800,"Unchanged finite custody caps")
    deadline=time.monotonic()+limits["wall_seconds"]
    def expire(signum,frame):raise TimeoutError("Retained custody finite wall")
    signal.signal(signal.SIGALRM,expire);signal.alarm(limits["wall_seconds"])
    declared_budget=configuration_budget(cfg,old_cfg)
    controls=C.verify_controls(old_cfg);old_files=C.local_files(whole(OLD/"configuration.json",C.CONFIG_PIN));files=local_files()
    root_raw=whole(Path(args.root_input).absolute(),M.strict(args.root_input_pin),131072)
    event=M.strict(whole(Path(os.environ["GITHUB_EVENT_PATH"]).absolute(),maximum=1048576))
    grant,provider=root_scope(root_raw,M.strict(args.root_input_pin),cfg,files,time.time(),dict(os.environ),event)
    prior_raw=whole(Path(args.prior_cases).absolute(),maximum=1048576)
    original_cases_raw=whole(Path(args.original_cases).absolute(),maximum=1048576)
    resume_cases_raw=whole(Path(args.resume_cases).absolute(),maximum=1048576)
    prior_cfg=M.strict(whole(ROOT/".github/public-p196-full-domain-custody/custody.json"))
    M.validate_custody_cases(prior_raw,prior_cfg)
    C.validate_new_cases(original_cases_raw,old_files,provider)
    validate_resume_cases(resume_cases_raw,files,provider)
    temporary=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    EVIDENCE=Path(args.evidence).absolute()
    need(EVIDENCE.resolve()==EVIDENCE and EVIDENCE.parent==temporary and not EVIDENCE.exists(),
         "Fresh external retained-resume evidence directory")
    EVIDENCE.mkdir(mode=0o700)
    C.EVIDENCE=M.EVIDENCE=O.EVIDENCE=EVIDENCE;M.CONFIG=cfg
    M.PUBLISHED.clear();M.BY_BLOB.clear();O.CREATED={};DELIVERIES.clear()
    M.J={"derivative_requests":{"run":0,"job":0,"artifact":0,"ZIP":0},"latest_derivative_ZIP_requests":0,
         "signed_download_requests":0,"original_inspection_ZIP_requests":0,"original_LOG_requests":0,
         "original_artifact_endpoint_requests":0,"original_native_product_ZIP_requests":0,
         "whole_original_zip_create_requests":0,"bridge_immutable_Git_reads":0,
         "immutable_blob_create_intents":0,"immutable_blob_readbacks":0,"pending_immutable_write":None,
         "remote_ref_writes":0,"native_acceptance":False,"historical_pending_write":cfg["historical_failure"]["journal"]}
    O.JOURNAL=M.J;M.persist_journal()
    inputs={"Root-INPUT.json":root_raw,"configuration.json":cfg_raw,"literal12.json":prior_raw,
            "literal20.json":original_cases_raw,"resume24.json":resume_cases_raw}
    for name,body in inputs.items():O.save("inputs/"+name,body)
    latest_raw,metadata_raws=acquire_latest(cfg)
    outer,outer_inventory,outer_expanded=decode_wrapper(latest_raw,cfg["outer_wrapper"],limits)
    inner_raw=outer["retained-failure-wrapper.zip"];O.save("retained-failure-wrapper.zip",inner_raw)
    inner,inner_inventory,inner_expanded=decode_wrapper(inner_raw,cfg["inner_wrapper"],limits)
    original_raw=inner[cfg["retained_paths"]["original_zip"]]
    need(pin(original_raw)==cfg["original_archive"],"Exact original bytes recovered without an endpoint")
    O.save("retained-original.zip",original_raw)
    history=validate_history(outer,inner,inner_inventory,old_cfg,cfg)
    selected,inventory,expanded=C.decode_original_archive(original_raw,old_cfg)
    need(outer_expanded+inner_expanded+expanded<=limits["expanded_bytes"],"Complete three-archive expansion within2GiB")
    selected_pins=C.verify_member_pins(selected,old_cfg)
    need(len(selected)==42 and len([r for r in inventory if not r["directory"]])==2085,"Literal complete original domain")
    logical,parsed_pairs,original_parts=C.reconstruct_pairs(selected,old_cfg);del parsed_pairs
    semantics=C.verify_pair_semantics(selected["inspection/before-map.json"],
              selected["proposal/row-format-proposal.json"],selected["inspection/row-format-inspection.json"],logical,
              {"moves":17121,"edits":9197,"new_files":931})
    del logical
    collector=C.replay_literal_collector(selected,old_cfg,deadline)
    need(C.verify_controls(old_cfg)==controls and C.local_files(whole(OLD/"configuration.json",C.CONFIG_PIN))==old_files
         and local_files()==files,"Every original and resume control unchanged")
    archives={"archives/latest-derivative.zip":latest_raw,"archives/retained-failure-wrapper.zip":inner_raw,
              "archives/original-inspection.zip":original_raw}
    payloads=payloads_for_delivery(archives,outer,inner,selected,metadata_raws,inputs,cfg)
    BUDGET=publication_plan(payloads,cfg["publication_reserves"],limits)
    need(set(BUDGET["roles"])==set(declared_budget["roles"])
         and BUDGET["successful_publication_upper_bound"]<=declared_budget["successful_publication_upper_bound"],
         "Measured complete publication remains within the pre-network declared bound")
    budget_raw=encoded(BUDGET);O.save("publication-budget.json",budget_raw)
    deliver("publication-budget.json",budget_raw)
    for role in sorted(payloads):deliver(role,payloads[role]["body"])

    inventory_value={"schema":"p196.retained-format-custody.complete-inventory.v1",
                     "latest":{"whole":pin(latest_raw),"members":outer_inventory,"expanded_bytes":outer_expanded},
                     "wrapper":{"whole":pin(inner_raw),"members":inner_inventory,"expanded_bytes":inner_expanded},
                     "original":{"whole":pin(original_raw),"members":inventory,"expanded_bytes":expanded},
                     "all_member_CRCs_read":True,"selected_original_members":selected_pins,
                     "original25_part_identities":original_parts,"original_logical_pairs":old_cfg["pair_payload"]["whole"],
                     "whole_original_archive_hosted":False,"native_acceptance":False}
    need(outer_expanded+inner_expanded+expanded<=limits["expanded_bytes"],"Complete three-archive expansion within2GiB")
    for role,value in (("complete-inventory.json",inventory_value),("historical-validation.json",history)):
        raw=encoded(value);O.save(role,raw);deliver(role,raw)
    assessment={"schema":"p196.retained-format-custody.assessment.v1",
                "status":"PASS_RETAINED_ORIGINAL_PAIR_SEMANTICS_AND_CUSTODY",
                "historical_failure":history,"semantics":semantics,"collector":collector,
                "current_local_cases":{"literal12":pin(prior_raw),"literal20":pin(original_cases_raw),
                                       "resume24":pin(resume_cases_raw),"total":56},
                "whole_original_byte_inverse":True,"all_original2085_CRCs_read":True,
                "current_owner_admission":None,"Root_formatting_authority":None,
                "production_derivation_complete":False,"native_acceptance":False}
    assessment_raw=encoded(assessment);O.save("assessment.json",assessment_raw);deliver("assessment.json",assessment_raw)
    postproposal={name:DELIVERIES["original-members/"+row["path"]] for name,row in old_cfg["report_members"].items()}
    postproposal["Root_closed_custody_acknowledgment.json"]=None
    catalogue={"schema":"p196.retained-format-custody.lossless-delivery.v1","status":"COMPLETE_CURRENT_LISTED_RAW_DELIVERIES",
               "raw_part_bytes":RAW_PART_BYTES,"maximum_base64_part_bytes":MAX_PART_BYTES,
               "deliveries":copy.deepcopy(DELIVERIES),"postproposal_records":postproposal,
               "ninth_record_obligation":"Root must independently close this custody and author its own acknowledgment; none is fabricated or read from an archive.",
               "all_three_archives_parts_only":True,"all_original25_parts_lossless":True,
               "Root_formatting_authority":None,"native_acceptance":False}
    catalogue_raw=encoded(catalogue);O.save("delivery-catalogue.json",catalogue_raw)
    catalogue_delivery=deliver("delivery-catalogue.json",catalogue_raw)
    need(M.J["derivative_requests"]=={"run":1,"job":1,"artifact":1,"ZIP":1}
         and M.J["latest_derivative_ZIP_requests"]==1
         and all(M.J[key]==0 for key in ("original_inspection_ZIP_requests","original_LOG_requests",
                 "original_artifact_endpoint_requests","original_native_product_ZIP_requests",
                 "whole_original_zip_create_requests","remote_ref_writes"))
         and M.J["pending_immutable_write"] is None,"Exactly one derivative and no original or ref operation")
    actual_bytes=C.limited_local_total(old_cfg)
    receipt={"schema":"p196.retained-format-custody.receipt.v1","status":assessment["status"],
             "configuration":CONFIG_PIN,"Root_resume_authorization":M.strict(args.root_input_pin),
             "provider":provider,"latest_derivative":cfg["latest_derivative"],"source_files":files,
             "literal_custody_files":old_files,"literal_controls":controls,
             "historical_failure":cfg["historical_failure"],"historical_pending_write":history["historical_pending_write"],
             "old_uncertain_whole_CREATE_retried":False,"original_archive":pin(original_raw),
             "whole_original_archive_hosted":False,"catalogue":catalogue_delivery,
             "complete_inventory":DELIVERIES["complete-inventory.json"],"assessment":DELIVERIES["assessment.json"],
             "budget":DELIVERIES["publication-budget.json"],"budget_upper_bound":BUDGET["successful_publication_upper_bound"],
             "all2085_original_CRCs_read":True,"whole_original_byte_inverse":True,"literal_collector_reproduced":True,
             "original25_pair_parts":old_cfg["pair_payload"],"local_bytes_before_receipt":actual_bytes,
             "journal_before_receipt":copy.deepcopy(M.J),"Root_closed_custody_acknowledgment":None,
             "Root_formatting_authority":None,"production_DATA":None,"current_owner_admission":None,
             "native_acceptance":False,"ref_updates":0}
    receipt_raw=encoded(receipt);O.save("custody.json",receipt_raw);receipt_delivery=deliver("custody.json",receipt_raw)
    M.persist_journal();journal_raw=whole(EVIDENCE/"request-journal.json")
    O.save("request-journal-final-snapshot.json",journal_raw)
    journal_delivery=deliver("request-journal-final-snapshot.json",journal_raw);M.persist_journal()
    need(set(DELIVERIES)==set(BUDGET["roles"])-{"custody-failure.json"}
         and M.J["pending_immutable_write"] is None,"Every successful planned role delivered")
    need(C.verify_controls(old_cfg)==controls and C.local_files(whole(OLD/"configuration.json",C.CONFIG_PIN))==old_files
         and local_files()==files,"Whole final source and control correspondence")
    C.limited_local_total(old_cfg)
    result={"status":assessment["status"],"receipt":receipt_delivery,"catalogue":catalogue_delivery,
            "assessment":DELIVERIES["assessment.json"],"inventory":DELIVERIES["complete-inventory.json"],
            "journal_snapshot":journal_delivery,"publication_budget":DELIVERIES["publication-budget.json"],
            "original_archive":pin(original_raw),"whole_original_archive_hosted":False,
            "logical_pair":old_cfg["pair_payload"]["whole"],
            "postproposal_originals":{name:row["identity"] for name,row in old_cfg["report_members"].items()},
            "successful_publication_upper_bound":BUDGET["successful_publication_upper_bound"],
            "immutable_blob_creates":M.J["immutable_blob_create_intents"],"immutable_blob_readbacks":M.J["immutable_blob_readbacks"],
            "latest_derivative_ZIP_requests":1,"original_inspection_ZIP_requests":0,
            "historical_uncertain_CREATE_retried":False,"current_cases":56,"historical_cases":32,
            "Root_closed_custody_acknowledgment":None,"Root_formatting_authority":None,"native_acceptance":False,"ref_updates":0}
    need(len(encoded(result))<=32768,"Complete bounded recovery identity summary")
    print("P196_RETAINED_FORMAT_CUSTODY "+encoded(result).decode("ascii").strip(),flush=True)
    return 0

if __name__=="__main__":
    try:raise SystemExit(main())
    except SystemExit:raise
    except BaseException as error:
        if EVIDENCE is not None and EVIDENCE.exists():
            failure={"schema":"p196.retained-format-custody.failure.v1","status":"FAILED_OR_INCOMPLETE",
                     "error_type":type(error).__name__,"error":str(error)[:2048],"journal":copy.deepcopy(M.J),
                     "completed_delivery_roles":sorted(DELIVERIES),"Root_formatting_authority":None,
                     "native_acceptance":False,"ref_updates":0}
            raw=encoded(failure);(EVIDENCE/"failure.json").write_bytes(raw)
            if BUDGET is not None and not isinstance(error,(TimeoutError,KeyboardInterrupt)) and M.J.get("pending_immutable_write") is None:
                try:
                    record=deliver("custody-failure.json",raw)
                    print("P196_RETAINED_CUSTODY_FAILURE "+encoded(record).decode("ascii").strip(),flush=True)
                except BaseException:pass
        print("P196_RETAINED_CUSTODY_FAILED "+type(error).__name__,file=sys.stderr,flush=True)
        raise SystemExit(1)
    finally:signal.alarm(0)
