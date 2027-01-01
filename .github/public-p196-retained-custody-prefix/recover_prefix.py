#!/usr/bin/env python3
"""Recover retained execution-prefixed evidence without old endpoint or whole-container retry."""
from pathlib import Path
import argparse,copy,hashlib,importlib.util,io,json,os,re,resource,signal,sys,time,urllib.parse,zipfile
CONFIG_PIN = {"bytes":11580,"sha256":"41fd37d363edddbbe79c0543b4ebe43afcfa25293d515f8465180133a2aea6c3","git_blob":"65e3163250b600299c5ae91cd8ddb7549390500a"}
PRIOR_PIN = {"bytes":42473,"sha256":"af28d23f011f6b599b3395c82e2f9861a62071546b364bc5b648120c7d6b6475","git_blob":"22ceab4da49d12a4d00b16c896074533c8bc933e"}
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
PRIOR=ROOT/".github/public-p196-retained-custody-resume"
EVIDENCE=None

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def need(value,message):
    if not value:raise ValueError(message)

def load_prior():
    path=PRIOR/"resume_retained.py"
    need(path.is_file() and not path.is_symlink() and path.resolve()==path.absolute()
         and pin(path.read_bytes())==PRIOR_PIN,"Whole literal prior resume adapter")
    spec=importlib.util.spec_from_file_location("prefix_literal_resume",path)
    value=importlib.util.module_from_spec(spec);sys.modules[spec.name]=value;spec.loader.exec_module(value)
    return value

R=load_prior()
C,M,O,G=R.C,R.M,R.O,R.G
encoded,whole=R.encoded,R.whole

def local_files():
    return {name:pin(whole(HERE/name)) for name in ("recover_prefix.py","test_recover_prefix.py","configuration.json")}

def prior_config(cfg):
    raw=whole(PRIOR/"configuration.json",cfg["prior_configuration"])
    need(pin(raw)==R.CONFIG_PIN,"Literal prior resume profile")
    return M.strict(raw)

def decode_prefixed_original(raw,old_cfg,prefix):
    need(type(prefix) is str and prefix=="execution/","Exactly one original upload prefix")
    logical=C.selected_member_paths(old_cfg)
    need(len(logical)==42 and all(not name.startswith(prefix) for name in logical),
         "Exact42 unprefixed original selectors")
    translated=copy.deepcopy(old_cfg)
    for row in translated["report_members"].values():row["path"]=prefix+row["path"]
    translated["supporting_members"]={prefix+name:value for name,value in translated["supporting_members"].items()}
    translated["pair_payload"]["descriptor_path"]=prefix+translated["pair_payload"]["descriptor_path"]
    translated["pair_payload"]["part_directory"]=prefix+translated["pair_payload"]["part_directory"]
    mapping={name:prefix+name for name in sorted(logical)}
    need(C.selected_member_paths(translated)==set(mapping.values()),"Exact reversible selector image")
    selected,inventory,expanded=C.decode_original_archive(raw,translated)
    need(set(selected)==set(mapping.values()),"Every actual execution-prefixed member present")
    restored={name:selected[physical] for name,physical in mapping.items()}
    need(set(restored)==logical and {mapping[k]:v for k,v in restored.items()}==selected,
         "Whole logical/physical byte inverse")
    inverse=copy.deepcopy(translated)
    for row in inverse["report_members"].values():row["path"]=row["path"][len(prefix):]
    inverse["supporting_members"]={name[len(prefix):]:value for name,value in inverse["supporting_members"].items()}
    inverse["pair_payload"]["descriptor_path"]=inverse["pair_payload"]["descriptor_path"][len(prefix):]
    inverse["pair_payload"]["part_directory"]=inverse["pair_payload"]["part_directory"][len(prefix):]
    need(encoded(inverse)==encoded(old_cfg),"All other original configuration fields literal")
    record={"schema":"p196.retained-format-prefix.archive-path-map.v1","prefix":prefix,
            "source_configuration":pin(encoded(old_cfg)),"decoder_configuration":pin(encoded(translated)),
            "rows":[{"logical":name,"physical":mapping[name],"identity":pin(restored[name])} for name in sorted(logical)],
            "count":42,"configuration_inverse":True,"every_selected_byte_literal":True,
            "physical_inventory_preserved":True,"native_acceptance":False,"Root_formatting_authority":None}
    return restored,inventory,expanded,record

def retain_transport_parts(raw,spec,directory,part_bytes):
    need(type(raw) is bytes and type(part_bytes) is int and part_bytes==4194304
         and type(spec["bytes"]) is int and 0<len(raw)==spec["bytes"]<=2147483648
         and hashlib.sha256(raw).hexdigest()==spec["sha256"],"Exact bounded in-memory transport ZIP")
    directory=Path(directory)
    need(not directory.exists() and not directory.is_symlink(),"Fresh transport part directory")
    directory.mkdir(mode=0o700)
    pieces=[];sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0")
    for start in range(0,len(raw),part_bytes):
        block=raw[start:start+part_bytes];path=directory/("%04d.bin"%len(pieces))
        with path.open("xb") as out:out.write(block);out.flush();os.fsync(out.fileno())
        observed=whole(path,pin(block),part_bytes)
        sha.update(observed);git.update(observed)
        pieces.append({"file":path.name,"offset":start,"identity":pin(observed)})
    identity={"bytes":sum(x["identity"]["bytes"] for x in pieces),"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
    need(identity==pin(raw) and all(x["identity"]["bytes"]<=part_bytes for x in pieces),"Whole local transport inverse")
    return {"schema":"p196.retained-format-prefix.local-transport-parts.v1","whole":identity,
            "part_bytes":part_bytes,"parts":pieces,"complete_byte_inverse":True,
            "public_Git_whole_container_delivery":False}

def root_scope(raw,wanted,cfg,files,now,env,event):
    need(M.identity(wanted) and pin(raw)==wanted,"Separately pinned genuine Root prefix INPUT")
    x=M.strict(raw)
    fields={"schema","status","configuration","files","latest_derivative","historical_failure","previous_failure",
            "archive_member_prefix","transport_policy","not_before","expires","activation",
            "latest_derivative_ZIP_requests","original_inspection_ZIP_requests","original_LOG_requests",
            "whole_original_zip_create_requests","automatic_retry","ref_updates","native_acceptance","formatting_authority"}
    need(type(x) is dict and set(x)==fields and x["schema"]=="p196.retained-format-prefix.Root-INPUT.v1"
         and x["status"]=="ROOT_AUTHORIZED_SINGLE_RETAINED_PREFIX_RECOVERY"
         and encoded(x["configuration"])==encoded(CONFIG_PIN) and encoded(x["files"])==encoded(files)
         and encoded(x["latest_derivative"])==encoded(cfg["latest_derivative"])
         and encoded(x["historical_failure"])==encoded(cfg["historical_failure"])
         and encoded(x["previous_failure"])==encoded(cfg["previous_failure"])
         and x["archive_member_prefix"]==cfg["archive_member_prefix"]=="execution/"
         and encoded(x["transport_policy"])==encoded(cfg["latest_transport"]),"Exact finite prefix recovery selection")
    for key,n in (("latest_derivative_ZIP_requests",1),("original_inspection_ZIP_requests",0),
                  ("original_LOG_requests",0),("whole_original_zip_create_requests",0),("ref_updates",0)):
        need(type(x[key]) is int and x[key]==n,"Strict finite request count")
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
         and a["workflow_name"]==cfg["workflow"] and a["job"]==cfg["job"],"Exact prefix workflow only")
    ec={k:cfg[k] for k in ("repository","repository_id","repository_owner_id")}
    ec["original"]={"head":cfg["latest_derivative"]["head"],"run_id":cfg["latest_derivative"]["run"]}
    return x,G.event_scope(x,ec,env,event)

def derivative_metadata(values,cfg):
    s=cfg["latest_derivative"];run,job,artifact=values["run"],values["job"],values["artifact"]
    for obj,key in ((run,"id"),(run,"run_attempt"),(job,"id"),(job,"run_id"),(job,"run_attempt"),
                    (artifact,"id"),(artifact,"size_in_bytes")):need(type(obj.get(key)) is int,"Strict derivative metadata integer")
    need(run["id"]==s["run"] and run["run_attempt"]==s["attempt"] and run.get("head_sha")==s["head"]
         and run.get("event")=="push" and run.get("head_branch")==cfg["branch"].removeprefix("refs/heads/")
         and run.get("name")==s["workflow"] and run.get("path")==s["workflow_path"]
         and run.get("status")=="completed" and run.get("conclusion")==s["conclusion"]=="failure",
         "Exact completed failed derivative run")
    need(run.get("repository",{}).get("id")==cfg["repository_id"]
         and run["repository"].get("full_name")==cfg["repository"],"Exact derivative repository")
    need(job["id"]==s["job"] and job["run_id"]==s["run"] and job["run_attempt"]==s["attempt"]
         and job.get("head_sha")==s["head"] and job.get("name")==s["job_name"]
         and job.get("status")=="completed" and job.get("conclusion")=="failure","Exact failed derivative job")
    need(artifact["id"]==s["artifact"] and artifact.get("name")==s["name"] and artifact.get("expired") is False
         and artifact["size_in_bytes"]==s["bytes"] and artifact.get("digest")=="sha256:"+s["sha256"],
         "Exact selected retained wrapper")
    wr=artifact.get("workflow_run",{})
    need(type(wr.get("id")) is int and wr["id"]==s["run"] and wr.get("head_sha")==s["head"]
         and type(wr.get("repository_id")) is int and wr["repository_id"]==cfg["repository_id"]
         and type(wr.get("head_repository_id")) is int and wr["head_repository_id"]==cfg["repository_id"],
         "Exact failed derivative artifact producer")
    return {"status":"PASS_EXACT_FAILED_DERIVATIVE_IDENTITY","run":s["run"],"job":s["job"],
            "head":s["head"],"artifact":s["artifact"],"conclusion":"failure","native_acceptance":False}

def acquire_latest(cfg):
    selected=cfg["latest_derivative"];raws={};values={}
    for key,path in (("run","/actions/runs/"+str(selected["run"])),("job","/actions/jobs/"+str(selected["job"])),
                     ("artifact","/actions/artifacts/"+str(selected["artifact"]))):
        R.once(key);_,body=O.api_json(path,"prefix-derivative-"+key);raws[key]=body;values[key]=M.strict(body)
    derivative_metadata(values,cfg)
    R.once("ZIP")
    raw,location=O.request(O.API+"/actions/artifacts/"+str(selected["artifact"])+"/zip",
                          selected["bytes"],auth=True,redirect=True)
    if location is not None:
        G.signed_url(location)
        need(M.J["signed_download_requests"]==0,"One derivative signed-storage request")
        M.J["signed_download_requests"]=1;M.J["signed_download_host"]=urllib.parse.urlsplit(location).hostname
        M.persist_journal()
        raw,redirect=O.request(location,selected["bytes"],auth=False)
        need(redirect is None,"No derivative redirect chain")
    need(len(raw)==selected["bytes"] and hashlib.sha256(raw).hexdigest()==selected["sha256"],
         "Exact complete large derivative ZIP")
    local=retain_transport_parts(raw,selected,EVIDENCE/"transport-wrapper.parts",
                                 cfg["latest_transport"]["local_raw_part_bytes"])
    O.save("transport-wrapper-local-parts.json",encoded(local))
    return raw,raws,local

def previous_resume_failure(members,cfg,previous,controls):
    base="p196-retained-format-resume/";job="p196-retained-resume-job/";s=cfg["previous_failure"]
    failure_raw=members[base+"failure.json"];journal_raw=members[base+"request-journal.json"]
    need(pin(failure_raw)==s["record"] and pin(journal_raw)==s["journal"],"Exact previous failure and journal")
    failure=M.strict(failure_raw);journal=M.strict(journal_raw)
    need(set(failure)=={"schema","status","error_type","error","journal","completed_delivery_roles",
                        "Root_formatting_authority","native_acceptance","ref_updates"}
         and failure["schema"]=="p196.retained-format-custody.failure.v1"
         and failure["status"]=="FAILED_OR_INCOMPLETE" and failure["error_type"]=="ValueError"
         and failure["error"]=="Complete selected member paths" and failure["completed_delivery_roles"]==[]
         and encoded(failure["journal"])==encoded(journal) and failure["Root_formatting_authority"] is None
         and failure["native_acceptance"] is False and type(failure["ref_updates"]) is int and failure["ref_updates"]==0,
         "Exact prior path refusal without a publication")
    need(journal["derivative_requests"]=={"run":1,"job":1,"artifact":1,"ZIP":1}
         and type(journal["latest_derivative_ZIP_requests"]) is int and journal["latest_derivative_ZIP_requests"]==1
         and type(journal["signed_download_requests"]) is int and journal["signed_download_requests"] in (0,1),
         "Prior selected derivative acquired once with at most one signed response")
    for key in ("original_inspection_ZIP_requests","original_LOG_requests","original_artifact_endpoint_requests",
                "original_native_product_ZIP_requests","whole_original_zip_create_requests","bridge_immutable_Git_reads",
                "immutable_blob_create_intents","immutable_blob_readbacks","remote_ref_writes"):
        need(type(journal[key]) is int and journal[key]==0,"Prior exact zero count "+key)
    need(journal["pending_immutable_write"] is None and journal["native_acceptance"] is False
         and journal["historical_pending_write"]==previous["historical_failure"]["journal"],
         "No new uncertain write and original uncertainty retained")
    need(pin(members[base+"inputs/configuration.json"])==cfg["prior_configuration"]
         and pin(members[base+"inputs/Root-INPUT.json"])==s["Root_INPUT"],"Whole historical profile and Root input")
    grant=M.strict(members[base+"inputs/Root-INPUT.json"])
    prior_files=R.local_files();old_files=C.local_files(whole(R.OLD/"configuration.json",C.CONFIG_PIN))
    need(grant["configuration"]==cfg["prior_configuration"] and grant["files"]==prior_files
         and grant["latest_derivative"]==previous["latest_derivative"]
         and grant["historical_failure"]==previous["historical_failure"]
         and grant["status"]=="ROOT_AUTHORIZED_SINGLE_RETAINED_DERIVATIVE_RESUME"
         and grant["native_acceptance"] is False and grant["formatting_authority"] is None,
         "Historical Root authorization is retained data only")
    for in_name,job_name in (("literal12.json","prior12.json"),("literal20.json","cases.json"),("resume24.json","resume24.json")):
        need(members[base+"inputs/"+in_name]==members[job+job_name],"Literal historical case copy "+in_name)
    prior_cfg=M.strict(whole(ROOT/".github/public-p196-full-domain-custody/custody.json"))
    M.validate_custody_cases(members[job+"prior12.json"],prior_cfg)
    C.validate_new_cases(members[job+"cases.json"],old_files,s["provider"])
    R.validate_resume_cases(members[job+"resume24.json"],prior_files,s["provider"])
    source=M.strict(members[job+"source-preflight.json"]);expected=dict(prior_files);expected["Root-INPUT.json"]=s["Root_INPUT"]
    need(source["status"]=="PASS_COMPLETE_PINNED_SOURCE_SYNTAX" and source["new_files"]==expected
         and source["literal_controls"]==controls and source["unchanged_original_files"]==old_files
         and type(source["original_endpoint_requests"]) is int and source["original_endpoint_requests"]==0
         and source["native_execution"] is False,"Whole prior source preflight and literal90 controls")
    metadata={key:M.strict(members[base+"providers/derivative-"+key+".json"]) for key in ("run","job","artifact")}
    R.derivative_metadata(metadata,previous)
    return {"status":"PASS_EXACT_PREVIOUS_PATH_FAILURE_AND56_CASES","record":pin(failure_raw),
            "journal":pin(journal_raw),"case_reports":{n:pin(members[job+n]) for n in ("prior12.json","cases.json","resume24.json")},
            "historical_cases":56,"prior_new_publications":0,"original_reacquisition":False,
            "native_acceptance":False,"Root_formatting_authority":None}

def configuration_budget(cfg,previous,old_cfg):
    base=R.configuration_budget(previous,old_cfg);rows=copy.deepcopy(base["roles"])
    rows["archives/retained-diagnostic-wrapper.zip"]=rows.pop("archives/latest-derivative.zip")
    for name,row in cfg["latest_wrapper"]["members"].items():
        if not name.endswith(("/latest-derivative.zip","/retained-failure-wrapper.zip","/retained-original.zip")):
            role="previous-resume-members/"+name
            need(role not in rows,"Disjoint latest wrapper member")
            rows[role]=R.planned_row(role,row["maximum_bytes"],"base64" if row["maximum_bytes"]>R.DIRECT_BYTES else "utf8")
    for name in ("run","job","artifact"):
        role="providers/prefix-derivative-"+name+".json";rows[role]=R.planned_row(role,131072,"utf8")
    rows["inputs/prefix-cases.json"]=R.planned_row("inputs/prefix-cases.json",1048576,"base64")
    for role,row in cfg["publication_reserves"].items():
        if role in rows:
            need(rows[role]==R.planned_row(role,row["maximum_bytes"],row["transport"]),"Literal prior publication reserve")
        else:rows[role]=R.planned_row(role,row["maximum_bytes"],row["transport"])
    posts=sum(row["maximum_posts"] for row in rows.values());total=sum(row["maximum_bytes"] for row in rows.values())
    need(posts<=cfg["limits"]["max_blob_writes"]==768 and total<=cfg["limits"]["local_total_bytes"]==2147483648,
         "Complete conservative finite publication bound")
    need(not any("transport-wrapper.zip" in role for role in rows),"No oversized whole new transport publication")
    return {"roles":rows,"successful_publication_upper_bound":posts,"maximum_raw_bytes":total,
            "latest_wrapper_container_delivery":False}

def validate_prefix_cases(raw,files,provider):
    value=M.strict(raw)
    names=sorted(re.findall(r"^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):",
                           whole(HERE/"test_recover_prefix.py").decode("utf-8"),re.M))
    need(value.get("schema")=="p196.retained-format-prefix.owned-cases.v1" and value.get("status")=="PASS"
         and type(value.get("testsRun")) is int and value["testsRun"]==len(names)==20
         and value.get("case_names")==value.get("started")==value.get("passed")==names
         and all(value.get(k)==[] for k in ("failures","errors","skipped","expectedFailures","unexpectedSuccesses"))
         and value.get("source_files_before")==files==value.get("source_files_after")
         and value.get("provider")==provider and type(value.get("endpoint_requests")) is int
         and value["endpoint_requests"]==0 and value.get("native_execution") is False,
         "All20 exact current prefix cases without skip or endpoint")
    return value

def main():
    global EVIDENCE
    parser=argparse.ArgumentParser()
    for name in ("root-input","root-input-pin","prior-cases","original-cases","resume-cases","prefix-cases","evidence"):
        parser.add_argument("--"+name,required=True)
    args=parser.parse_args()
    cfg_raw=whole(HERE/"configuration.json",CONFIG_PIN);cfg=M.strict(cfg_raw)
    need(cfg["schema"]=="p196.retained-format-prefix.configuration.v1" and cfg["Root_INPUT"] is None
         and cfg["Root_formatting_authority"] is None and cfg["production_DATA"] is None
         and cfg["current_owner_admission"] is None and cfg["native_acceptance"] is False
         and type(cfg["ref_updates"]) is int and cfg["ref_updates"]==0,"Inert exact recovery profile")
    previous=prior_config(cfg);old_cfg=R.original_config(previous);limits=cfg["limits"]
    need(encoded(limits)==encoded(previous["limits"])==encoded(old_cfg["limits"]),"Every prior resource limit literal")
    for key,name in ((resource.RLIMIT_CPU,"cpu_seconds"),(resource.RLIMIT_AS,"address_space_bytes"),
                     (resource.RLIMIT_STACK,"stack_bytes"),(resource.RLIMIT_FSIZE,"local_file_bytes")):
        resource.setrlimit(key,(limits[name],limits[name]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    need(limits["local_total_bytes"]==2147483648 and limits["local_file_bytes"]==100663296
         and limits["max_blob_writes"]==768 and limits["max_blob_bytes"]==100663296
         and limits["wall_seconds"]==1800,"Unchanged2GiB96MiB768write1800second guards")
    deadline=time.monotonic()+limits["wall_seconds"]
    def expire(signum,frame):raise TimeoutError("Prefix recovery finite wall")
    signal.signal(signal.SIGALRM,expire);signal.alarm(limits["wall_seconds"])
    declared=configuration_budget(cfg,previous,old_cfg)
    controls=C.verify_controls(old_cfg);old_files=C.local_files(whole(R.OLD/"configuration.json",C.CONFIG_PIN))
    prior_files=R.local_files();files=local_files()
    root_raw=whole(Path(args.root_input).absolute(),M.strict(args.root_input_pin),131072)
    event=M.strict(whole(Path(os.environ["GITHUB_EVENT_PATH"]).absolute(),maximum=1048576))
    grant,provider=root_scope(root_raw,M.strict(args.root_input_pin),cfg,files,time.time(),dict(os.environ),event)
    prior_raw=whole(Path(args.prior_cases).absolute(),maximum=1048576)
    original_cases_raw=whole(Path(args.original_cases).absolute(),maximum=1048576)
    resume_cases_raw=whole(Path(args.resume_cases).absolute(),maximum=1048576)
    prefix_cases_raw=whole(Path(args.prefix_cases).absolute(),maximum=1048576)
    prior_cfg=M.strict(whole(ROOT/".github/public-p196-full-domain-custody/custody.json"))
    M.validate_custody_cases(prior_raw,prior_cfg);C.validate_new_cases(original_cases_raw,old_files,provider)
    R.validate_resume_cases(resume_cases_raw,prior_files,provider);validate_prefix_cases(prefix_cases_raw,files,provider)
    temporary=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True);EVIDENCE=Path(args.evidence).absolute()
    need(EVIDENCE.resolve()==EVIDENCE and EVIDENCE.parent==temporary and not EVIDENCE.exists(),"Fresh external recovery evidence")
    EVIDENCE.mkdir(mode=0o700)
    R.EVIDENCE=C.EVIDENCE=M.EVIDENCE=O.EVIDENCE=EVIDENCE;M.CONFIG=cfg
    M.PUBLISHED.clear();M.BY_BLOB.clear();O.CREATED={};R.DELIVERIES.clear();R.BUDGET=None
    M.J={"derivative_requests":{"run":0,"job":0,"artifact":0,"ZIP":0},"latest_derivative_ZIP_requests":0,
         "signed_download_requests":0,"original_inspection_ZIP_requests":0,"original_LOG_requests":0,
         "original_artifact_endpoint_requests":0,"original_native_product_ZIP_requests":0,
         "whole_original_zip_create_requests":0,"bridge_immutable_Git_reads":0,
         "immutable_blob_create_intents":0,"immutable_blob_readbacks":0,"pending_immutable_write":None,
         "remote_ref_writes":0,"native_acceptance":False,"historical_pending_write":previous["historical_failure"]["journal"]}
    O.JOURNAL=M.J;M.persist_journal()
    inputs={"Root-INPUT.json":root_raw,"configuration.json":cfg_raw,"literal12.json":prior_raw,
            "literal20.json":original_cases_raw,"resume24.json":resume_cases_raw}
    for name,body in {**inputs,"prefix-cases.json":prefix_cases_raw}.items():O.save("inputs/"+name,body)
    latest_raw,metadata_raws,local_parts=acquire_latest(cfg);latest_pin=pin(latest_raw)
    members,latest_inventory,latest_expanded=R.decode_wrapper(latest_raw,cfg["latest_wrapper"],limits)
    del latest_raw
    previous_validation=previous_resume_failure(members,cfg,previous,controls)
    base="p196-retained-format-resume/"
    prior_raw_zip=members[base+"latest-derivative.zip"]
    outer,outer_inventory,outer_expanded=R.decode_wrapper(prior_raw_zip,previous["outer_wrapper"],limits)
    inner_raw=members[base+"retained-failure-wrapper.zip"]
    need(outer["retained-failure-wrapper.zip"]==inner_raw,"Exact repeated retained wrapper bytes")
    outer["retained-failure-wrapper.zip"]=inner_raw
    inner,inner_inventory,inner_expanded=R.decode_wrapper(inner_raw,previous["inner_wrapper"],limits)
    original_raw=members[base+"retained-original.zip"]
    need(pin(original_raw)==previous["original_archive"]
         and inner[previous["retained_paths"]["original_zip"]]==original_raw,"Exact repeated original archive bytes")
    inner[previous["retained_paths"]["original_zip"]]=original_raw
    history=R.validate_history(outer,inner,inner_inventory,old_cfg,previous)
    selected,inventory,expanded,path_map=decode_prefixed_original(original_raw,old_cfg,cfg["archive_member_prefix"])
    need(latest_expanded+outer_expanded+inner_expanded+expanded<=limits["expanded_bytes"],"All four complete expansions remain within2GiB")
    selected_pins=C.verify_member_pins(selected,old_cfg)
    need(len(selected)==42 and len([r for r in inventory if not r["directory"]])==2085,"Exact original42/2085 domains")
    logical,parsed_pairs,original_parts=C.reconstruct_pairs(selected,old_cfg);del parsed_pairs
    semantics=C.verify_pair_semantics(selected["inspection/before-map.json"],selected["proposal/row-format-proposal.json"],
              selected["inspection/row-format-inspection.json"],logical,{"moves":17121,"edits":9197,"new_files":931})
    del logical
    collector=C.replay_literal_collector(selected,old_cfg,deadline)
    need(C.verify_controls(old_cfg)==controls and C.local_files(whole(R.OLD/"configuration.json",C.CONFIG_PIN))==old_files
         and R.local_files()==prior_files and local_files()==files,"Every old and new control remains literal")
    archives={"archives/latest-derivative.zip":prior_raw_zip,"archives/retained-failure-wrapper.zip":inner_raw,
              "archives/original-inspection.zip":original_raw}
    prior_metadata={key:members[base+"providers/derivative-"+key+".json"] for key in ("run","job","artifact")}
    payloads=R.payloads_for_delivery(archives,outer,inner,selected,prior_metadata,inputs,previous)
    payloads["archives/retained-diagnostic-wrapper.zip"]=payloads.pop("archives/latest-derivative.zip")
    aliases={base+"latest-derivative.zip":"archives/retained-diagnostic-wrapper.zip",
             base+"retained-failure-wrapper.zip":"archives/retained-failure-wrapper.zip",
             base+"retained-original.zip":"archives/original-inspection.zip"}
    for name,body in members.items():
        if name in aliases:continue
        role="previous-resume-members/"+name
        need(role not in payloads,"Disjoint retained wrapper member delivery")
        body.decode("utf-8","strict")
        payloads[role]={"body":body,"transport":"base64" if len(body)>R.DIRECT_BYTES else "utf8"}
        aliases[name]=role
    for name,body in metadata_raws.items():payloads["providers/prefix-derivative-"+name+".json"]={"body":body,"transport":"utf8"}
    payloads["inputs/prefix-cases.json"]={"body":prefix_cases_raw,"transport":"base64"}
    R.BUDGET=R.publication_plan(payloads,cfg["publication_reserves"],limits)
    need(set(R.BUDGET["roles"])==set(declared["roles"])
         and R.BUDGET["successful_publication_upper_bound"]<=declared["successful_publication_upper_bound"],
         "Whole measured delivery remains within declared finite budget")
    budget_raw=encoded(R.BUDGET);O.save("publication-budget.json",budget_raw);R.deliver("publication-budget.json",budget_raw)
    for role in sorted(payloads):R.deliver(role,payloads[role]["body"])

    member_rows=[]
    for row in latest_inventory:
        if row["directory"]:
            member_rows.append(copy.deepcopy(row));continue
        role=aliases[row["path"]]
        need(R.DELIVERIES[role]["whole"]==row["identity"],"Every actual wrapper member has an exact retained byte inverse")
        member_rows.append({**row,"delivery_role":role})
    latest_members_record={"schema":"p196.retained-format-prefix.wrapper-members.v1","whole_container":latest_pin,
                          "members":member_rows,"all17_member_CRCs_read":True,"regular_files":17,
                          "container_byte_reconstruction_claim":False,"whole_container_Git_delivery":False,
                          "local_complete_parts":pin(encoded(local_parts)),
                          "original_three_containers_exact":True,"qualification":cfg["latest_transport"]["qualification"]}
    inventory_value={"schema":"p196.retained-format-prefix.complete-inventory.v1",
                     "latest_wrapper":{"whole":latest_pin,"members":latest_inventory,"expanded_bytes":latest_expanded,
                                       "container_reconstruction":False},
                     "diagnostic_wrapper":{"whole":pin(prior_raw_zip),"members":outer_inventory,"expanded_bytes":outer_expanded},
                     "failure_wrapper":{"whole":pin(inner_raw),"members":inner_inventory,"expanded_bytes":inner_expanded},
                     "original":{"whole":pin(original_raw),"members":inventory,"expanded_bytes":expanded},
                     "selected_logical_original_members":selected_pins,"path_mapping":pin(encoded(path_map)),
                     "original25_parts":original_parts,"original_logical_pairs":old_cfg["pair_payload"]["whole"],
                     "all_member_CRCs_read":True,"native_acceptance":False}
    for role,value in (("complete-inventory.json",inventory_value),("historical-validation.json",history),
                       ("previous-resume-validation.json",previous_validation),("archive-path-map.json",path_map),
                       ("latest-wrapper-members.json",latest_members_record)):
        body=encoded(value);O.save(role,body);R.deliver(role,body)
    assessment={"schema":"p196.retained-format-prefix.assessment.v1",
                "status":"PASS_EXECUTION_PREFIX_ORIGINAL_PAIR_SEMANTICS_AND_CUSTODY",
                "historical_failure":history,"previous_path_failure":previous_validation,"semantics":semantics,
                "collector":collector,"actual_archive_path_mapping":R.DELIVERIES["archive-path-map.json"],
                "current_local_cases":{"literal12":pin(prior_raw),"literal20":pin(original_cases_raw),
                                       "resume24":pin(resume_cases_raw),"prefix20":pin(prefix_cases_raw),"total":76},
                "all_original2085_CRCs_read":True,"original_three_raw_container_inverses":True,
                "latest_wrapper_member_inverses":True,"latest_wrapper_container_inverse_claim":False,
                "current_owner_admission":None,"Root_formatting_authority":None,
                "production_derivation_complete":False,"native_acceptance":False}
    body=encoded(assessment);O.save("assessment.json",body);R.deliver("assessment.json",body)
    records={name:R.DELIVERIES["original-members/"+row["path"]] for name,row in old_cfg["report_members"].items()}
    records["Root_closed_custody_acknowledgment.json"]=None
    catalogue={"schema":"p196.retained-format-prefix.lossless-original-delivery.v1",
               "status":"COMPLETE_ORIGINAL_BYTES_WITH_EXPLICIT_TRANSPORT_MEMBER_SCOPE",
               "deliveries":copy.deepcopy(R.DELIVERIES),"postproposal_records":records,
               "all_three_original_containers_parts_only":True,"all25_original_pair_parts_lossless":True,
               "latest_wrapper_members":R.DELIVERIES["latest-wrapper-members.json"],
               "latest_wrapper_container_byte_inverse_claim":False,
               "ninth_record_obligation":"Root independently closes custody and authors its own acknowledgment.",
               "Root_formatting_authority":None,"native_acceptance":False}
    body=encoded(catalogue);O.save("delivery-catalogue.json",body);catalogue_delivery=R.deliver("delivery-catalogue.json",body)
    need(M.J["derivative_requests"]=={"run":1,"job":1,"artifact":1,"ZIP":1} and M.J["latest_derivative_ZIP_requests"]==1
         and all(M.J[k]==0 for k in ("original_inspection_ZIP_requests","original_LOG_requests",
                 "original_artifact_endpoint_requests","original_native_product_ZIP_requests",
                 "whole_original_zip_create_requests","remote_ref_writes"))
         and M.J["pending_immutable_write"] is None,"One latest wrapper and zero old requests or ref writes")
    local_bytes=C.limited_local_total(old_cfg)
    receipt={"schema":"p196.retained-format-prefix.receipt.v1","status":assessment["status"],
             "configuration":CONFIG_PIN,"Root_authorization":M.strict(args.root_input_pin),"provider":provider,
             "latest_derivative":cfg["latest_derivative"],"source_files":files,"literal_prior_resume_files":prior_files,
             "literal_original_files":old_files,"literal_controls":controls,
             "historical_failure":previous["historical_failure"],"previous_failure":cfg["previous_failure"],
             "uncertain765b_whole_CREATE_retried":False,"original_archive":pin(original_raw),
             "three_original_archives_exact_inverse":True,"latest_wrapper_container_inverse_claim":False,
             "catalogue":catalogue_delivery,"complete_inventory":R.DELIVERIES["complete-inventory.json"],
             "actual_path_map":R.DELIVERIES["archive-path-map.json"],"assessment":R.DELIVERIES["assessment.json"],
             "publication_budget":R.DELIVERIES["publication-budget.json"],
             "declared_publication_upper_bound":declared["successful_publication_upper_bound"],
             "actual_publication_upper_bound":R.BUDGET["successful_publication_upper_bound"],
             "local_bytes_before_receipt":local_bytes,"local_transport_parts":pin(encoded(local_parts)),
             "journal_before_receipt":copy.deepcopy(M.J),"Root_closed_custody_acknowledgment":None,
             "Root_formatting_authority":None,"production_DATA":None,"current_owner_admission":None,
             "native_acceptance":False,"ref_updates":0}
    body=encoded(receipt);O.save("custody.json",body);receipt_delivery=R.deliver("custody.json",body)
    M.persist_journal();journal_raw=whole(EVIDENCE/"request-journal.json")
    O.save("request-journal-final-snapshot.json",journal_raw)
    journal_delivery=R.deliver("request-journal-final-snapshot.json",journal_raw);M.persist_journal()
    need(set(R.DELIVERIES)==set(R.BUDGET["roles"])-{"custody-failure.json"}
         and M.J["pending_immutable_write"] is None,"Every successful complete planned role delivered")
    need(C.verify_controls(old_cfg)==controls and C.local_files(whole(R.OLD/"configuration.json",C.CONFIG_PIN))==old_files
         and R.local_files()==prior_files and local_files()==files,"Whole final control correspondence")
    C.limited_local_total(old_cfg)
    result={"status":assessment["status"],"receipt":receipt_delivery,"catalogue":catalogue_delivery,
            "assessment":R.DELIVERIES["assessment.json"],"inventory":R.DELIVERIES["complete-inventory.json"],
            "archive_path_map":R.DELIVERIES["archive-path-map.json"],"journal":journal_delivery,
            "original_archive":pin(original_raw),"logical_pairs":old_cfg["pair_payload"]["whole"],
            "original_three_container_inverses":True,"latest_wrapper_container_inverse_claim":False,
            "actual_current_cases":76,"original_ZIP_requests":0,"latest_derivative_ZIP_requests":1,
            "immutable_blob_creates":M.J["immutable_blob_create_intents"],"immutable_blob_readbacks":M.J["immutable_blob_readbacks"],
            "Root_closed_custody_acknowledgment":None,"Root_formatting_authority":None,"native_acceptance":False,"ref_updates":0}
    need(len(encoded(result))<=32768,"Complete bounded recovery summary")
    print("P196_EXECUTION_PREFIX_CUSTODY "+encoded(result).decode("ascii").strip(),flush=True)
    return 0

if __name__=="__main__":
    try:raise SystemExit(main())
    except SystemExit:raise
    except BaseException as error:
        if EVIDENCE is not None and EVIDENCE.exists():
            failure={"schema":"p196.retained-format-prefix.failure.v1","status":"FAILED_OR_INCOMPLETE",
                     "error_type":type(error).__name__,"error":str(error)[:2048],"journal":copy.deepcopy(M.J),
                     "completed_delivery_roles":sorted(R.DELIVERIES),"Root_formatting_authority":None,
                     "native_acceptance":False,"ref_updates":0}
            body=encoded(failure);need(len(body)<=32768,"Complete bounded failure record")
            (EVIDENCE/"failure.json").write_bytes(body)
            print("P196_EXECUTION_PREFIX_FAILURE "+body.decode("ascii").strip(),flush=True)
        else:print("P196_EXECUTION_PREFIX_PREPARATION_FAILURE "+type(error).__name__+": "+str(error)[:2048],file=sys.stderr,flush=True)
        raise SystemExit(1)
    finally:signal.alarm(0)
