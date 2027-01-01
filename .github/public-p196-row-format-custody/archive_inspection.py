#!/usr/bin/env python3
"""Retain one exact completed format-inspection archive and verify its unselected row pairs."""
from pathlib import Path
import argparse,base64,contextlib,copy,hashlib,importlib.util,io,json,os,re,resource,signal,sys,time,urllib.parse,zipfile,zlib

CONFIG_PIN = {"bytes":35072,"sha256":"02d21e36ac3a4848ffeac4e4e9ae7406293a029d5f35d7660e638da4c5793d45","git_blob":"be8448778829292353f8a6665df18e1fc80923be"}
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
FORMAT=ROOT/".github/public-p196-format-inspection"
EVIDENCE=None
RAW_ARCHIVE_PART_BYTES=196608

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def need(condition,message):
    if not condition:raise ValueError(message)

def load(path,name,expected):
    need(path.is_file() and not path.is_symlink() and path.resolve()==path.absolute()
         and pin(path.read_bytes())==expected,"Whole pinned source: "+name)
    spec=importlib.util.spec_from_file_location(name,path)
    value=importlib.util.module_from_spec(spec);sys.modules[name]=value;spec.loader.exec_module(value)
    return value

M=load(ROOT/".github/public-p196-full-domain-custody/publish_measurement.py","format_custody_literal_transport",
       {"bytes":35246,"sha256":"2bcd54005cca75e4a8ef09ae2ced73d9286da653ecf17e36b746e77501f4ef8a","git_blob":"35119c948d67357754393990b8d3859b501270ad"})
O=M.O
L=load(FORMAT/"maintenance_preservation_edits.py","format_custody_literal_L",
       {"bytes":9662,"sha256":"e1a118013e376e125211ba67c8e03902dcce1e34ac471bab3b17b4ecd503c139","git_blob":"8e70af9ab584a690c4db7f83d793d59d25fde22c"})
B=load(FORMAT/"maintenance_preservation_map.py","format_custody_literal_B",
       {"bytes":8473,"sha256":"7d6a0f1240ab0be21964a226bbe1824615708d9bdfab77cd19f1db70a530b9da","git_blob":"057a7f2af7706d6976e18b1e8ed83caa102fb576"})
C=load(FORMAT/"public_manifest_rebind_core.py","format_custody_literal_core",
       {"bytes":58251,"sha256":"6e384d20c4945a34c5ee9f23ac27fca18ab183de919cd44df55c4a0d8ab263ed","git_blob":"2952bc321b5785c087de1dc670eee30b10670e32"})
I=load(FORMAT/"summarize_format_inspection.py","format_custody_literal_collector",
       {"bytes":24734,"sha256":"3707d6d084bc2fa3c19a9c8a7c9b4f7be468e07c5c0fb159ab0ad5755de53f64","git_blob":"ece3f148620a189aac0da7940b18a2a7ebd13eea"})
G=load(FORMAT/"recover_public_inspection.py","format_custody_literal_event",
       {"bytes":64425,"sha256":"18d470a58343a481da8f606ae6ecbd8a0143b10b147ee72d89d2132f1a238ea4","git_blob":"fc5995d9729a6db9b03b21f13b82a9de4bd0c77a"})

def whole(path,wanted=None,maximum=100663296):
    need(path.is_file() and not path.is_symlink() and path.resolve()==path.absolute()
         and 0<=path.stat().st_size<=maximum,"Bounded regular whole input")
    raw=path.read_bytes()
    need(len(raw)<=maximum and (wanted is None or pin(raw)==wanted),"Whole input identity")
    return raw

def verify_controls(cfg):
    result={}
    for row in cfg["controls"]:
        name=row["path"];path=ROOT/name
        need(name not in result and not name.startswith("/") and "\\" not in name
             and all(x not in ("",".","..") for x in name.split("/")),"Unique fixed source path")
        result[name]=pin(whole(path,row["identity"]))
    return result

def local_files(cfg_raw):
    return {name:pin(whole(HERE/name)) for name in
            ("archive_inspection.py","test_archive_inspection.py","configuration.json")}

def root_scope(raw,wanted,cfg,files,now,env,event):
    need(M.identity(wanted) and pin(raw)==wanted,"Exact separately supplied genuine Root INPUT")
    x=M.strict(raw)
    need(set(x)=={"schema","status","configuration","files","original","not_before","expires","activation",
                  "original_ZIP_requests","original_LOG_requests","automatic_retry","ref_updates","native_acceptance","formatting_authority"}
         and x["schema"]=="p196.public-row-format.custody.Root-INPUT.v1"
         and x["status"]=="ROOT_AUTHORIZED_SINGLE_ORIGINAL_FORMAT_ARCHIVE_CUSTODY"
         and x["configuration"]==CONFIG_PIN and x["files"]==files and x["original"]==cfg["original"]
         and type(x["original_ZIP_requests"]) is int and x["original_ZIP_requests"]==1
         and type(x["original_LOG_requests"]) is int and x["original_LOG_requests"]==0
         and x["automatic_retry"] is False and type(x["ref_updates"]) is int and x["ref_updates"]==0
         and x["native_acceptance"] is False and x["formatting_authority"] is None,
         "Finite original custody authority only")
    begin,end=G.timestamp(x["not_before"]),G.timestamp(x["expires"])
    need(begin<=now<end and 0<end-begin<=28800,"Finite current Root custody interval")
    a=x["activation"]
    need(type(a) is dict and set(a)=={"ref","workflow_path","workflow_name","job","actor","actor_id","parent"}
         and type(a["parent"]) is dict and set(a["parent"])=={"commit","tree"}
         and all(type(a["parent"][k]) is str and re.fullmatch("[0-9a-f]{40}",a["parent"][k]) for k in ("commit","tree")),
         "Exact finite current activation parent")
    need(a["ref"]==cfg["branch"] and a["workflow_path"]==cfg["workflow_path"]
         and a["workflow_name"]==cfg["workflow"] and a["job"]==cfg["job"],"Exact selected custody event")
    ec={"repository":cfg["repository"],"repository_id":cfg["repository_id"],"repository_owner_id":cfg["repository_owner_id"],
        "original":{"head":cfg["original"]["head"],"run_id":cfg["original"]["run"]}}
    return x,G.event_scope(x,ec,env,event)

def original_metadata(run,job,artifact,cfg):
    s=cfg["original"]
    for v in (run.get("id"),run.get("run_attempt"),job.get("id"),job.get("run_id"),job.get("run_attempt"),artifact.get("id"),artifact.get("size_in_bytes")):
        need(type(v) is int,"Strict original metadata integer")
    need(run["id"]==s["run"] and run["run_attempt"]==s["attempt"] and run.get("head_sha")==s["head"]
         and run.get("event")=="push" and run.get("head_branch")==cfg["branch"].removeprefix("refs/heads/")
         and run.get("name")==s["workflow"] and run.get("path")==s["workflow_path"]
         and run.get("status")=="completed" and run.get("conclusion")=="success","Exact completed original inspection run")
    repo=run.get("repository",{})
    need(repo.get("id")==cfg["repository_id"] and repo.get("full_name")==cfg["repository"],"Original repository identity")
    need(job["id"]==s["job"] and job["run_id"]==s["run"] and job["run_attempt"]==s["attempt"]
         and job.get("head_sha")==s["head"] and job.get("name")==s["job_name"]
         and job.get("status")=="completed" and job.get("conclusion")==s["conclusion"]=="success",
         "Exact original inspection job")
    need(artifact["id"]==s["artifact"] and artifact.get("name")==s["name"] and artifact.get("expired") is False
         and artifact["size_in_bytes"]==s["bytes"] and artifact.get("digest")=="sha256:"+s["sha256"],
         "Exact selected original archive")
    wr=artifact.get("workflow_run",{})
    need(type(wr.get("id")) is int and wr["id"]==s["run"] and wr.get("head_sha")==s["head"]
         and type(wr.get("repository_id")) is int and wr["repository_id"]==cfg["repository_id"]
         and type(wr.get("head_repository_id")) is int and wr["head_repository_id"]==cfg["repository_id"],
         "Original artifact producer")
    return {"run":s["run"],"attempt":s["attempt"],"job":s["job"],"head":s["head"],"conclusion":"success",
            "formatting_authority":None,"native_acceptance":False}

def once(key):
    need(key in M.J["original_requests"] and M.J["original_requests"][key]==0,"One original request without retry")
    M.J["original_requests"][key]=1
    if key=="ZIP":M.J["original_artifact_endpoint_requests"]=1
    M.persist_journal()

def fetch_original_metadata(cfg):
    s=cfg["original"];values={};raws={}
    for key,path in (("run","/actions/runs/"+str(s["run"])),("job","/actions/jobs/"+str(s["job"])),
                     ("artifact","/actions/artifacts/"+str(s["artifact"]))):
        once(key);_,raw=O.api_json(path,"original-"+key);values[key]=M.strict(raw);raws[key]=raw
    original_metadata(values["run"],values["job"],values["artifact"],cfg)
    return values,raws

def selected_member_paths(cfg):
    names={row["path"] for row in cfg["report_members"].values()}|set(cfg["supporting_members"])
    names.update(cfg["pair_payload"]["part_directory"]+"/%04d.bin"%n
                 for n in range(cfg["pair_payload"]["part_count"]))
    need(len(names)==len(cfg["report_members"])+len(cfg["supporting_members"])+cfg["pair_payload"]["part_count"],
         "Disjoint complete selected member domain")
    return names

def decode_original_archive(raw,cfg):
    """Reuse the literal ordinary-member policy; read every member including its CRC."""
    limits=cfg["limits"];O.MAX_MEMBER=limits["member_bytes"]
    selected={};inventory=[];expanded=selected_total=regular=0
    wanted=selected_member_paths(cfg)
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        need(0<len(infos)<=limits["max_members"],"Finite whole ZIP directory")
        need(all(info.orig_filename==info.filename for info in infos),"No ZIP filename truncation")
        names=[O.ordinary_member(info) for info in infos]
        need(len(names)==len(set(names)),"No duplicate archive names")
        need(all(all(32<=ord(c)<127 for c in n) and len(n.encode("ascii"))<=limits["member_path_bytes"]
                 and len(n.rstrip("/").split("/"))<=limits["max_member_depth"] for n in names),
             "Finite plain archive paths")
        files={info.filename for info in infos if not info.is_dir()}
        need(len(files)==limits["regular_files"],"Exact original uploaded regular-file domain")
        need(all(not info.is_dir() or info.filename.rstrip("/") not in files for info in infos),
             "No identical archive file and directory")
        for name in names:
            bits=name.rstrip("/").split("/")
            need(not any("/".join(bits[:i]) in files for i in range(1,len(bits))),
                 "No archive file-directory collision")
        need(wanted<=files,"Complete selected member paths")
        for info in infos:
            name=info.filename;expanded+=info.file_size
            need(expanded<=limits["expanded_bytes"],"Unchanged complete expanded evidence bound")
            if info.is_dir():
                inventory.append({"path":name,"directory":True,"bytes":0,"crc32":info.CRC})
                continue
            regular+=1;amount=0;crc=0
            sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(info.file_size).encode("ascii")+b"\0")
            chunks=[] if name in wanted else None
            with archive.open(info,"r") as member:
                while True:
                    block=member.read(1048576)
                    if not block:break
                    amount+=len(block);need(amount<=info.file_size,"Bounded exact expanded member")
                    crc=zlib.crc32(block,crc);sha.update(block);git.update(block)
                    if chunks is not None:chunks.append(block)
            need(amount==info.file_size and crc&0xffffffff==info.CRC,"Whole original member including CRC")
            identity={"bytes":amount,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
            inventory.append({"path":name,"directory":False,"identity":identity,"crc32":info.CRC,
                              "compressed_bytes":info.compress_size})
            if chunks is not None:
                body=b"".join(chunks);selected_total+=len(body)
                need(selected_total<=limits["selected_bytes"] and pin(body)==identity,
                     "Bounded complete selected member")
                if not name.startswith(cfg["pair_payload"]["part_directory"]+"/"):
                    body.decode("utf-8","strict")
                selected[name]=body
    need(regular==limits["regular_files"] and set(selected)==wanted,"Whole original archive and selection")
    return selected,inventory,expanded

def verify_member_pins(selected,cfg):
    for row in cfg["report_members"].values():
        need(pin(selected[row["path"]])==row["identity"],"Exact original report body")
    for name,wanted in cfg["supporting_members"].items():
        need(pin(selected[name])==wanted,"Exact original supporting body")
    return {name:pin(body) for name,body in sorted(selected.items())}

def reconstruct_pairs(selected,cfg):
    spec=cfg["pair_payload"];raw=selected[spec["descriptor_path"]];value=M.strict(raw)
    need(set(value)=={"schema","original_name","encoding","whole","parts","part_byte_limit","complete_byte_inverse","qualification"}
         and value["schema"]=="p196.public-manifest-binding-cli.v1.multipart-json"
         and value["original_name"]=="row-format-selected-pairs.json" and value["encoding"]=="utf-8"
         and value["whole"]==spec["whole"] and value["complete_byte_inverse"] is True
         and type(value["part_byte_limit"]) is int and value["part_byte_limit"]==spec["part_bytes"]
         and type(value["parts"]) is list and len(value["parts"])==spec["part_count"],
         "Exact complete original multipart descriptor")
    chunks=[];position=0;parts=[]
    for number,part in enumerate(value["parts"]):
        relative="row-format-selected-pairs.json.parts/%04d.bin"%number
        name="proposal/"+relative
        need(type(part) is dict and set(part)=={"file","offset","identity","mode"}
             and part["file"]==relative and type(part["offset"]) is int and part["offset"]==position
             and part["mode"]=="100644" and M.identity(part["identity"]),"Exact ordered original pair part")
        block=selected[name]
        need(pin(block)==part["identity"] and len(block)==min(spec["part_bytes"],spec["whole"]["bytes"]-position),
             "Whole original pair part size and identity")
        position+=len(block);chunks.append(block);parts.append({"path":name,"identity":part["identity"],"offset":part["offset"]})
    need(position==spec["whole"]["bytes"] and position<=cfg["limits"]["logical_pair_bytes"]
         and position<=cfg["limits"]["selected_bytes"],"Bounded complete logical pair payload")
    body=b"".join(chunks)
    need(pin(body)==spec["whole"],"Complete concatenated pair byte inverse")
    body.decode("utf-8","strict")
    value=M.strict(body)
    return body,value,parts

def verify_pair_semantics(original,proposal_raw,inspection_raw,pair_raw,expected_counts=None):
    """Verify every complete row against literal B/L/C and reconstruct every original byte."""
    proposal=M.strict(proposal_raw);inspection=M.strict(inspection_raw);envelope=M.strict(pair_raw)
    need(type(original) is bytes and 0<len(original)<=100663296,"Original map physical byte bound")
    need(envelope.keys()=={"schema","selection_status","Root_review","proposal","source_map","pairs",
                           "original_row_bytes_retained","candidate_map_emitted","map_written"}
         and envelope["schema"]=="p196.public-map.unselected-format-pairs.v1"
         and envelope["selection_status"]=="UNSELECTED_EXACT_FORMAT_PROPOSAL"
         and envelope["Root_review"] is None and envelope["proposal"]==pin(proposal_raw)
         and envelope["source_map"]==pin(original) and envelope["original_row_bytes_retained"] is True
         and envelope["candidate_map_emitted"] is False and envelope["map_written"] is False,
         "Complete unselected whole pair envelope")
    need(proposal["schema"]=="p196.public-map.exact-row-format-selection.v1"
         and proposal["selection_status"]=="UNSELECTED_EXACT_FORMAT_PROPOSAL" and proposal["Root_review"] is None
         and proposal["source_map"]==pin(original) and proposal["inspection_identity"]==pin(inspection_raw)
         and proposal["rows"]==inspection["eligible_rows"] and type(proposal["row_count"]) is int
         and proposal["row_count"]==len(proposal["rows"])==len(envelope["pairs"])
         and proposal["maximum_manifest_bytes"]==100663296,"Exact complete source/proposal/inspection join")
    need(inspection["source_map"]==pin(original) and inspection["selection_status"]=="UNSELECTED"
         and inspection["maximum_manifest_bytes"]==100663296,"Exact unchanged source map scope")
    rows=proposal["rows"];pairs=envelope["pairs"];index=0;count=dict.fromkeys(("moves","edits","new_files"),0)
    parts=[];previous=0;saving=0;spans=[]
    for event in B.events(original):
        if event[0]!="row":continue
        _,collection,number,row,start,end=event
        need(collection in count and number==count[collection],"Complete ordered original row census")
        count[collection]+=1
        if index==len(rows) or (collection,number)!=(rows[index]["collection"],rows[index]["index"]):continue
        record,pair=rows[index],pairs[index]
        need(set(record)=={"collection","index","offset","before","after","saving"}
             and type(record["index"]) is int and type(record["offset"]) is int
             and type(record["saving"]) is int and record["saving"]>0
             and set(pair)=={"collection","index","offset","before","after","before_identity","after_identity","saving"}
             and type(pair["index"]) is int and type(pair["offset"]) is int and type(pair["saving"]) is int
             and pair["collection"]==collection and pair["index"]==number and pair["offset"]==record["offset"]==start
             and type(pair["before"]) is str and type(pair["after"]) is str,"Exact physical selected row and pair")
        before,after=pair["before"].encode("utf-8"),pair["after"].encode("utf-8")
        need(previous<=start and before==original[start:end]==L.render_row(row)
             and after==C.render_compact_row(row,L) and pin(before)==pair["before_identity"]==record["before"]
             and pin(after)==pair["after_identity"]==record["after"]
             and len(before)-len(after)==pair["saving"]==record["saving"]
             and M.strict(before)==M.strict(after)==row,"Literal whole preimage/renderer/token/value correspondence")
        parts.extend((original[previous:start],after));previous=end;saving+=record["saving"]
        spans.append((start,before,after));index+=1
    need(index==len(rows) and saving==proposal["saving"]==inspection["eligible_total_saving"]
         and inspection["eligible_count"]==index and proposal["projected_result_bytes"]
             ==inspection["unformatted_result_bytes"]-saving,
         "Every finite selected row and exact saving")
    if expected_counts is not None:need(count==expected_counts,"Exact original complete row counts")
    parts.append(original[previous:]);formatted=b"".join(parts)
    need(len(formatted)==len(original)-saving,"Formatting-only complete memory projection")
    inverse=[];previous=0;delta=0
    for start,before,after in spans:
        at=start+delta
        need(previous<=at and formatted[at:at+len(after)]==after,"Exact selected compact afterimage")
        inverse.extend((formatted[previous:at],before));previous=at+len(after);delta+=len(after)-len(before)
    inverse.append(formatted[previous:])
    need(b"".join(inverse)==original,"Full original-byte inverse including every untouched span")
    after_events=iter(B.events(formatted));sentinel=object();events=0
    for old in B.events(original):
        new=next(after_events,sentinel)
        need(new is not sentinel and B.decoded(old)==B.decoded(new),"Complete unchanged decoded B.events envelope")
        events+=1
    need(next(after_events,sentinel) is sentinel,"No omitted or additional parsed event")
    return {"status":"PASS_COMPLETE_PAIR_SEMANTICS_AND_ORIGINAL_BYTE_INVERSE",
            "source_map":pin(original),"proposal":pin(proposal_raw),"inspection":pin(inspection_raw),
            "logical_pairs":pin(pair_raw),"selected_rows":index,"saving":saving,"original_row_counts":count,
            "decoded_events":events,"full_original_byte_inverse":True,"every_untouched_byte_literal":True,
            "literal_parser_renderer":True,"candidate_map_emitted":False,"map_written":False,
            "Root_formatting_authority":None,"production_derivation_complete":False,"native_acceptance":False}

def post(role,raw,binary=False):
    need(type(raw) is bytes and len(raw)<=M.CONFIG["limits"]["max_blob_bytes"],"Unchanged physical immutable blob bound")
    return M.post_verified(role,raw,binary=binary)

def retain_original_archive(raw):
    binary=post("archive/original.zip",raw,binary=True);parts=[]
    for start in range(0,len(raw),RAW_ARCHIVE_PART_BYTES):
        block=raw[start:start+RAW_ARCHIVE_PART_BYTES];encoded=base64.b64encode(block)+b"\n"
        name="archive/base64/%04d.txt"%len(parts);saved=post(name,encoded)
        need(base64.b64decode(encoded[:-1],validate=True)==block,"Whole original archive base64 part inverse")
        parts.append({"offset":start,"end":start+len(block),"raw_identity":pin(block),"base64_identity":saved,"role":name})
    need(sum(p["raw_identity"]["bytes"] for p in parts)==len(raw),"Complete bounded original archive span")
    envelope={"schema":"p196.public-row-format.original-archive-envelope.v1","binary":binary,
              "encoding":"base64; each UTF-8 part has one terminal LF","raw_part_byte_limit":RAW_ARCHIVE_PART_BYTES,
              "parts":parts,"whole_byte_inverse":True,"native_acceptance":False,"Root_formatting_authority":None}
    return post("archive/envelope.json",O.encoded(envelope))

def retain_pairs(selected,parts,cfg):
    records=[]
    for part in parts:
        body=selected[part["path"]];binary=post(part["path"],body,binary=True)
        encoded=base64.b64encode(body)+b"\n"
        need(len(encoded)<=5592409 and base64.b64decode(encoded[:-1],validate=True)==body,
             "Finite complete pair-part UTF-8 bridge inverse")
        text=post(part["path"]+".base64.txt",encoded)
        records.append({"path":part["path"],"offset":part["offset"],"binary":binary,"base64_utf8":text,
                        "encoding":"ASCII base64 with one terminal LF","whole_inverse":True})
    value={"schema":"p196.public-row-format.complete-pair-part-bridges.v1",
           "whole":cfg["pair_payload"]["whole"],"descriptor":cfg["supporting_members"][cfg["pair_payload"]["descriptor_path"]],
           "parts":records,"native_acceptance":False,"Root_formatting_authority":None}
    return post("pair-part-bridges.json",O.encoded(value))

def replay_literal_collector(selected,cfg,deadline):
    root=EVIDENCE/"selected"
    need(not root.exists(),"Fresh selected evidence root")
    root.mkdir(mode=0o700)
    expected=sum(len(body) for name,body in selected.items() if name!="inspection-observation.json")
    need(expected+cfg["original"]["bytes"]+cfg["limits"]["output_bytes"]<=cfg["limits"]["local_total_bytes"],
         "Finite local retention including original archive")
    for name,body in selected.items():
        if name=="inspection-observation.json":continue
        path=root/name;path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as output:output.write(body)
        need(whole(path,pin(body),cfg["limits"]["member_bytes"])==body,"Exact retained selected input")
    argv=sys.argv[:];handler=signal.getsignal(signal.SIGALRM);printed=io.StringIO()
    try:
        sys.argv=[str(FORMAT/"summarize_format_inspection.py"),"--controls",str(FORMAT),"--evidence",str(root)]
        remaining=int(deadline-time.monotonic())
        need(remaining>=120,"Full unchanged collector interval remains inside original custody wall")
        with contextlib.redirect_stdout(printed):
            status=I.main()
        need(status==0 and len(printed.getvalue().encode("utf-8"))<=32768,"Complete bounded literal collector replay")
    finally:
        sys.argv=argv;signal.signal(signal.SIGALRM,handler)
        remaining=int(deadline-time.monotonic())
        signal.alarm(max(1,remaining))
    need(time.monotonic()<deadline and whole(root/"inspection-observation.json",maximum=32768)
         ==selected["inspection-observation.json"],"Whole actual original summary reproduced without alteration")
    return {"status":"PASS_LITERAL_COMPLETE_ORIGINAL_COLLECTOR_REPLAY",
            "collector":pin(whole(FORMAT/"summarize_format_inspection.py")),
            "observation":pin(selected["inspection-observation.json"]),
            "actual_cases":cfg["case_counts"],"actual_case_total":sum(cfg["case_counts"].values()),
            "original_controller_phases":16,"Root_formatting_authority":None,"native_acceptance":False}

def validate_new_cases(raw,files,provider):
    row=M.strict(raw)
    source=whole(HERE/"test_archive_inspection.py").decode("utf-8")
    names=sorted(re.findall(r"^    def (test[0-9]{2}_[a-z0-9_]+)\(self\):",source,re.M))
    need(type(row) is dict and row.get("schema")=="p196.public-row-format.custody-cases.v1"
         and row.get("status")=="PASS" and type(row.get("testsRun")) is int and row["testsRun"]==len(names)==20
         and row.get("case_names")==row.get("started")==row.get("passed")==names
         and all(row.get(k)==[] for k in ("failures","errors","skipped","expectedFailures","unexpectedSuccesses"))
         and row.get("source_files_before")==files==row.get("source_files_after")
         and row.get("provider")==provider and row.get("original_endpoint_requests")==0
         and type(row.get("original_endpoint_requests")) is int and row.get("native_execution") is False,
         "Twenty exact same-job local cases before original requests")
    return row

def limited_local_total(cfg):
    total=0
    for path in EVIDENCE.rglob("*"):
        need(not path.is_symlink(),"No local custody link")
        if path.is_file():
            size=path.stat().st_size
            need(size<=cfg["limits"]["local_file_bytes"],"Unchanged per-file custody bound")
            total+=size
            need(total<=cfg["limits"]["local_total_bytes"],"Finite complete local custody size")
    return total

def main():
    global EVIDENCE
    parser=argparse.ArgumentParser()
    parser.add_argument("--root-input",required=True);parser.add_argument("--root-input-pin",required=True)
    parser.add_argument("--prior-cases",required=True);parser.add_argument("--cases",required=True)
    parser.add_argument("--evidence",required=True)
    args=parser.parse_args()
    cfg_raw=whole(HERE/"configuration.json",CONFIG_PIN);cfg=M.strict(cfg_raw)
    need(cfg["schema"]=="p196.public-row-format.original-custody.configuration.v1"
         and cfg["Root_INPUT"] is None and cfg["Root_format_selection"] is None and cfg["production_DATA"] is None
         and cfg["current_owner"] is None and cfg["native_acceptance"] is False and cfg["ref_updates"]==0,
         "Inert original-custody profile without inferred authority")
    limits=cfg["limits"]
    for key,name in ((resource.RLIMIT_CPU,"cpu_seconds"),(resource.RLIMIT_AS,"address_space_bytes"),
                     (resource.RLIMIT_STACK,"stack_bytes"),(resource.RLIMIT_FSIZE,"local_file_bytes")):
        resource.setrlimit(key,(limits[name],limits[name]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    deadline=time.monotonic()+limits["wall_seconds"]
    def expire(signum,frame):raise TimeoutError("Original custody finite wall")
    signal.signal(signal.SIGALRM,expire);signal.alarm(limits["wall_seconds"])
    controls=verify_controls(cfg);files=local_files(cfg_raw)
    input_path=Path(args.root_input).absolute()
    wanted=M.strict(args.root_input_pin);root_raw=whole(input_path,wanted,131072)
    event=M.strict(whole(Path(os.environ["GITHUB_EVENT_PATH"]).absolute(),maximum=1048576))
    grant,provider=root_scope(root_raw,wanted,cfg,files,time.time(),dict(os.environ),event)
    cases_raw=whole(Path(args.cases).absolute(),maximum=1048576)
    validate_new_cases(cases_raw,files,provider)
    prior_raw=whole(Path(args.prior_cases).absolute(),maximum=1048576)
    prior_cfg=M.strict(whole(ROOT/".github/public-p196-full-domain-custody/custody.json"))
    M.validate_custody_cases(prior_raw,prior_cfg)
    temporary=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    EVIDENCE=Path(args.evidence).absolute()
    need(EVIDENCE.resolve()==EVIDENCE and EVIDENCE.parent==temporary and not EVIDENCE.exists(),
         "Fresh external owned original-custody directory")
    EVIDENCE.mkdir(mode=0o700)
    M.EVIDENCE=EVIDENCE;O.EVIDENCE=EVIDENCE;M.CONFIG=cfg;M.PUBLISHED.clear();M.BY_BLOB.clear();O.CREATED={}
    M.J={"original_requests":{"run":0,"job":0,"artifact":0,"ZIP":0},
         "signed_download_requests":0,"original_LOG_requests":0,"original_artifact_endpoint_requests":0,
         "original_native_product_ZIP_requests":0,"bridge_immutable_Git_reads":0,
         "immutable_blob_create_intents":0,"immutable_blob_readbacks":0,"pending_immutable_write":None,
         "remote_ref_writes":0,"native_acceptance":False}
    O.JOURNAL=M.J;M.persist_journal()
    O.save("Root-INPUT.json",root_raw);O.save("owned-cases.json",cases_raw);O.save("literal-prior12-cases.json",prior_raw)
    _,metadata_raws=fetch_original_metadata(cfg)
    once("ZIP")
    raw,location=O.request(O.API+"/actions/artifacts/"+str(cfg["original"]["artifact"])+"/zip",
                           cfg["original"]["bytes"],auth=True,redirect=True)
    if location is not None:
        G.signed_url(location)
        need(M.J["signed_download_requests"]==0,"Single original signed-storage request")
        M.J["signed_download_requests"]=1;M.J["signed_download_host"]=urllib.parse.urlsplit(location).hostname
        M.persist_journal()
        raw,redirect=O.request(location,cfg["original"]["bytes"],auth=False)
        need(redirect is None,"No additional signed original archive redirect")
    need(len(raw)==cfg["original"]["bytes"] and hashlib.sha256(raw).hexdigest()==cfg["original"]["sha256"],
         "Whole selected original ZIP identity")
    O.save("original.zip",raw)
    archive_pin=pin(raw);archive_envelope=retain_original_archive(raw)
    selected,inventory,expanded=decode_original_archive(raw,cfg)
    selected_pins=verify_member_pins(selected,cfg)
    inventory_raw=O.encoded({"schema":"p196.public-row-format.original-complete-member-inventory.v1",
                           "archive":archive_pin,"members":inventory,"expanded_bytes":expanded,
                           "regular_files":limits["regular_files"],"all_member_CRCs_read":True})
    O.save("complete-member-inventory.json",inventory_raw)
    inventory_pin=post("complete-member-inventory.json",inventory_raw)
    for key,body in metadata_raws.items():post("providers/original-"+key+".json",body)
    post("owned-cases.json",cases_raw);post("literal-prior12-cases.json",prior_raw);post("Root-INPUT.json",root_raw)
    for name,body in sorted(selected.items()):
        if not name.startswith(cfg["pair_payload"]["part_directory"]+"/"):
            post("original-members/"+name,body)
    logical,pairs,parts=reconstruct_pairs(selected,cfg)
    del pairs
    pair_bridges=retain_pairs(selected,parts,cfg)
    semantics=verify_pair_semantics(selected["inspection/before-map.json"],
                    selected["proposal/row-format-proposal.json"],selected["inspection/row-format-inspection.json"],logical,
                    {"moves":17121,"edits":9197,"new_files":931})
    del logical
    collector=replay_literal_collector(selected,cfg,deadline)
    need(verify_controls(cfg)==controls and local_files(cfg_raw)==files,"All pinned custody and original source controls unchanged")
    actual_bytes=limited_local_total(cfg)
    assessment={"schema":"p196.public-row-format.original-custody-assessment.v1",
                "status":"PASS_COMPLETE_ORIGINAL_PAIR_SEMANTICS_AND_CUSTODY","semantics":semantics,"collector":collector,
                "original_request_count":M.J["original_requests"],"original_member_count":len(inventory),
                "expanded_bytes":expanded,"current_owner_admission":None,"Root_formatting_authority":None,
                "production_derivation_complete":False,"native_acceptance":False}
    assessment_raw=O.encoded(assessment);O.save("assessment.json",assessment_raw);assessment_pin=post("assessment.json",assessment_raw)
    receipt={"schema":"p196.public-row-format.original-custody.v1","status":assessment["status"],
             "configuration":CONFIG_PIN,"Root_single_acquisition_authorization":wanted,"provider":provider,"original":cfg["original"],
             "source_files":files,"literal_controls":controls,"original_archive":archive_pin,"archive_envelope":archive_envelope,
             "complete_member_inventory":inventory_pin,"expanded_bytes":expanded,"regular_files":limits["regular_files"],
             "all_member_CRCs_read":True,"selected_member_pins":selected_pins,"pair_bridges":pair_bridges,
             "semantic_assessment":assessment_pin,"whole_original_byte_inverse":True,"literal_collector_reproduced":True,
             "local_bytes_before_receipt":actual_bytes,"published":copy.deepcopy(M.PUBLISHED),"journal":copy.deepcopy(M.J),
             "Root_closed_custody_acknowledgment":None,"Root_formatting_authority":None,"production_DATA":None,
             "current_owner_admission":None,"native_acceptance":False,"ref_updates":0,
             "permission_qualification":"contents:write is broader than immutable blobs; this selected program performs no ref, commit, release or native operation."}
    receipt_raw=O.encoded(receipt);need(len(receipt_raw)<=limits["output_bytes"],"Finite complete custody receipt")
    O.save("custody.json",receipt_raw);receipt_pin=post("custody.json",receipt_raw)
    M.persist_journal()
    journal_pin=post("request-journal-final-snapshot.json",whole(EVIDENCE/"request-journal.json"))
    result={"status":assessment["status"],"receipt":receipt_pin,"assessment":assessment_pin,
            "original_archive":archive_pin,"archive_envelope":archive_envelope,"inventory":inventory_pin,
            "pair_bridges":pair_bridges,"logical_pair":cfg["pair_payload"]["whole"],
            "original_REPORTS":{role:row["identity"] for role,row in cfg["report_members"].items()},
            "selected_rows":semantics["selected_rows"],"saving":semantics["saving"],"all_member_CRCs_read":True,
            "journal_snapshot":journal_pin,"immutable_blob_creates":M.J["immutable_blob_create_intents"],
            "Root_closed_custody_acknowledgment":None,"Root_formatting_authority":None,"native_acceptance":False,"ref_updates":0}
    need(len(O.encoded(result))<=32768,"Compact complete custody identity summary")
    print("P196_FORMAT_ORIGINAL_CUSTODY "+json.dumps(result,sort_keys=True,separators=(",",":")),flush=True)
    return 0

if __name__=="__main__":
    try:raise SystemExit(main())
    except SystemExit:raise
    except BaseException as error:
        if EVIDENCE is not None and EVIDENCE.exists():
            failure={"schema":"p196.public-row-format.custody-failure.v1","status":"FAILED_OR_INCOMPLETE",
                     "error_type":type(error).__name__,"error":str(error)[:2048],
                     "journal":copy.deepcopy(M.J),"published":copy.deepcopy(M.PUBLISHED),
                     "Root_formatting_authority":None,"native_acceptance":False,"ref_updates":0}
            body=O.encoded(failure);(EVIDENCE/"failure.json").write_bytes(body)
            if not isinstance(error,(TimeoutError,KeyboardInterrupt)) and M.J.get("pending_immutable_write") is None:
                try:
                    failed=post("custody-failure.json",body)
                    print("P196_FORMAT_CUSTODY_FAILURE_IDENTITY "+json.dumps(failed,sort_keys=True),flush=True)
                except BaseException:pass
        print("P196_FORMAT_ORIGINAL_CUSTODY_FAILED "+type(error).__name__,file=sys.stderr,flush=True)
        raise SystemExit(1)
    finally:signal.alarm(0)
