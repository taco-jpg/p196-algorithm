#!/usr/bin/env python3
"""Once-only acquisition of four explicitly selected completed clean products."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import mmap
import os
import re
import stat
import struct
import urllib.request
import zipfile
PACKAGE=Path(__file__).resolve().parent
BOOTSTRAP_PIN={"bytes":4832,"sha256":"bdd73231017c7e879e5cab1747dfb79440348cac5380606ca753d4f29aeddbae","git_blob":"4f8f3f21d69ddaebb4d2145b91b1d27ffd8d9913"}
LEGACY_PIN={"bytes":43564,"sha256":"7977e6a47f4b8c0d55ea924840dda63b14f5afb6328103ed27910b186ef9574e","git_blob":"958524473d3e71fc201797ec59848b6bc91696e6"}
def bootstrap():
    p=PACKAGE/"resume_bootstrap.py";raw=p.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if p.is_symlink() or actual!=BOOTSTRAP_PIN:raise ValueError("Exact resumed bootstrap")
    spec=importlib.util.spec_from_file_location("resume_transport_bootstrap",p);value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C=B.C
D=B.local_module("recover_common04.py",LEGACY_PIN)
equal=D.equal
def profile(selection,index):
    C.need(type(index) is int and index in range(4),"Only four selected successful partitions")
    part=selection["parts"][index];C.need(part["partition"]==index,"Exact original partition order")
    original=copy.deepcopy(selection["original"])
    original.update(job=part["job_id"],job_name=part["job_name"],artifact=part["artifact"],expected_steps=part["expected_steps"])
    return {"repository":selection["repository"],"original":original,"role":"part%02d"%index,
            "bounds":{"metadata_bytes":selection["bounds"]["metadata_bytes"],"socket_seconds":selection["bounds"]["socket_seconds"]}}
def validate_run(value,selection):
    o=selection["original"]
    for k,want in {"id":o["run"],"run_number":o["run_number"],"run_attempt":o["attempt"],"head_sha":o["head"],
                  "head_branch":o["branch"],"path":o["workflow"],"workflow_id":o["workflow_id"],"status":"completed","conclusion":"failure"}.items():
        equal(value.get(k),want,"Exact completed original run "+k)
    equal(value.get("repository",{}).get("full_name"),selection["repository"],"Exact original repository")
    equal(value.get("head_commit",{}).get("id"),o["head"],"Exact original head")
    equal(value.get("head_commit",{}).get("tree_id"),o["tree"],"Exact original tree")
def validate_job(value,selection):
    o=selection["original"]
    for k,want in {"id":o["job"],"run_id":o["run"],"run_attempt":o["attempt"],"head_sha":o["head"],
                  "head_branch":o["branch"],"name":o["job_name"],"status":"completed","conclusion":"success"}.items():
        equal(value.get(k),want,"Exact successful original producer job "+k)
    equal(value.get("run_url"),D.API+"/repos/"+selection["repository"]+"/actions/runs/"+str(o["run"]),"Exact producer run URL")
    C.need(type(value.get("steps")) is list,"Complete original producer step domain")
    equal([{k:x[k] for k in ("name","number","status","conclusion")} for x in value["steps"]],o["expected_steps"],"Every actual original producer step")
class Acquisition(D.Acquisition):
    def event(self,name,detail):
        self.state["events"].append({"index":len(self.state["events"]),"event":name,"detail":detail,"time":C.now()})
        self.save()
        print("P196_RESUME7768_NETWORK_EVENT "+json.dumps({"role":self.selection["role"],"event":name,"detail":detail,
              "journal":C.file_pin(self.journal)},sort_keys=True,separators=(",",":")),flush=True)
    def metadata(self,role):
        o=self.selection["original"];routes={"run":"/repos/"+self.selection["repository"]+"/actions/runs/"+str(o["run"]),
          "job":"/repos/"+self.selection["repository"]+"/actions/jobs/"+str(o["job"]),
          "artifact":"/repos/"+self.selection["repository"]+"/actions/artifacts/"+str(o["artifact"]["id"])}
        C.need(role in routes and role not in self.state["metadata"] and len(self.state["metadata"])<3,"Exactly three prior metadata requests per original")
        self.state["metadata"][role]={"route":routes[role],"status":"INTENT"};self.event("METADATA_INTENT",{"role":role,"route":routes[role]})
        try:
            with self.open_once(self.api_request(routes[role])) as response:
                C.need(response.code==200,"Exact original metadata HTTP200")
                identity=D.stream_response(response,self.directory/(role+"-metadata.json"),self.selection["bounds"]["metadata_bytes"])
            value=C.strict((self.directory/(role+"-metadata.json")).read_bytes())
            {"run":validate_run,"job":validate_job,"artifact":D.validate_artifact}[role](value,self.selection)
            self.state["metadata"][role].update(status="COMPLETE_VALIDATED",identity=identity)
            self.event("METADATA_COMPLETE",{"role":role,"identity":identity});return value
        except BaseException as error:
            self.state["metadata"][role]["status"]="FAILED_OR_UNCERTAIN";self.state["status"]="FAILED_OR_UNCERTAIN"
            self.event("METADATA_FAILED",{"role":role,"type":type(error).__name__});raise

def zip_layout(raw, archive, infos):
    """Check every physical ZIP record, not only zipfile's last central directory."""
    def need_range(at, n):
        C.need(type(at) is int and type(n) is int and at >= 0 and n >= 0 and at+n <= len(raw),
               "Complete bounded ZIP structure")
    def u16(at):
        need_range(at,2)
        return struct.unpack_from("<H",raw,at)[0]
    def u32(at):
        need_range(at,4)
        return struct.unpack_from("<I",raw,at)[0]
    def u64(at):
        need_range(at,8)
        return struct.unpack_from("<Q",raw,at)[0]
    C.need(len(raw) >= 22 and raw[-22:-18] == b"PK\x05\x06" and archive.comment == b"",
           "Single final ZIP EOCD, no comment or trailing bytes")
    eocd = len(raw)-22
    C.need(u16(eocd+4) == u16(eocd+6) == 0 and u16(eocd+20) == 0,"Single-disk exact ZIP")
    cursor = archive.start_dir
    central = cursor
    for info in infos:
        need_range(cursor,46)
        C.need(raw[cursor:cursor+4] == b"PK\x01\x02","Complete central file header")
        n,x,c = u16(cursor+28),u16(cursor+30),u16(cursor+32)
        need_range(cursor+46,n+x+c)
        name = raw[cursor+46:cursor+46+n].decode("utf-8")
        C.need(name == info.filename and u16(cursor+8) == info.flag_bits
               and u16(cursor+10) == info.compress_type and u32(cursor+16) == info.CRC,
               "Exact central member spelling, flags, method and CRC")
        C.need(u16(cursor+34) == 0,"No member on another disk")
        cursor += 46+n+x+c
    central_end = cursor
    if cursor != eocd:
        C.need(raw[cursor:cursor+4] == b"PK\x06\x06","Only exact ZIP64 end records")
        need_range(cursor,56)
        C.need(u64(cursor+4) == 44 and u32(cursor+16) == u32(cursor+20) == 0,
               "Bounded single-disk ZIP64 end")
        C.need(u64(cursor+24) == u64(cursor+32) == len(infos)
               and u64(cursor+40) == central_end-central and u64(cursor+48) == central,
               "Whole ZIP64 central domain")
        cursor += 56
        C.need(raw[cursor:cursor+4] == b"PK\x06\x07" and u32(cursor+4) == 0
               and u64(cursor+8) == central_end and u32(cursor+16) == 1,"Exact ZIP64 locator")
        cursor += 20
    C.need(cursor == eocd,"No unaccounted bytes after central directory")
    C.need(u16(eocd+8) == u16(eocd+10) == min(len(infos),65535)
           and u32(eocd+12) in (central_end-central,0xffffffff)
           and u32(eocd+16) in (central,0xffffffff),"EOCD matches complete actual central directory")
    cursor = 0
    for info in sorted(infos,key=lambda x:x.header_offset):
        C.need(info.header_offset == cursor,"No prefix, gap, overlap or hidden local member")
        need_range(cursor,30)
        C.need(raw[cursor:cursor+4] == b"PK\x03\x04","Complete local member header")
        flags,method = u16(cursor+6),u16(cursor+8)
        C.need(flags == info.flag_bits and method == info.compress_type and flags & ~0x080e == 0,
               "Exact supported local flags and method")
        n,x = u16(cursor+26),u16(cursor+28)
        need_range(cursor+30,n+x)
        C.need(raw[cursor+30:cursor+30+n].decode("utf-8") == info.filename,"Exact local/central filename")
        crc,compressed,size = u32(cursor+14),u32(cursor+18),u32(cursor+22)
        extra = raw[cursor+30+n:cursor+30+n+x]
        extras = {}
        pos = 0
        while pos < len(extra):
            C.need(pos+4 <= len(extra),"Complete ZIP extra header")
            tag,count = struct.unpack_from("<HH",extra,pos)
            C.need(pos+4+count <= len(extra) and tag not in extras,"Complete unique ZIP extra field")
            extras[tag] = extra[pos+4:pos+4+count]
            pos += 4+count
        z = extras.get(1,b"")
        zp = 0
        for label,value in (("size",size),("compressed",compressed)):
            if value == 0xffffffff:
                C.need(zp+8 <= len(z),"Required local ZIP64 length")
                actual = struct.unpack_from("<Q",z,zp)[0]
                zp += 8
                if label == "size":
                    size = actual
                else:
                    compressed = actual
        start = cursor+30+n+x
        end = start+info.compress_size
        need_range(start,info.compress_size)
        if flags & 8:
            C.need(crc in (0,info.CRC) and size in (0,info.file_size)
                   and compressed in (0,info.compress_size),"Exact streaming local declarations")
            cursor = end
            signed = raw[cursor:cursor+4] == b"PK\x07\x08"
            if signed:
                cursor += 4
            C.need(u32(cursor) == info.CRC,"Exact data descriptor CRC")
            cursor += 4
            wide = bool(zp)
            if wide:
                C.need(u64(cursor) == info.compress_size and u64(cursor+8) == info.file_size,"Exact ZIP64 descriptor")
                cursor += 16
            else:
                C.need(u32(cursor) == info.compress_size and u32(cursor+4) == info.file_size,"Exact ZIP descriptor")
                cursor += 8
        else:
            C.need(crc == info.CRC and size == info.file_size and compressed == info.compress_size,
                   "Exact local member lengths and CRC")
            cursor = end
    C.need(cursor == central,"All physical local records end exactly at the central directory")
    return {"single_archive":True,"trailing_bytes":0,"hidden_local_members":0,"prefix_bytes":0}


def read_manifest(archive,infos,expected):
    matches=[x for x in infos if x.filename=="manifest.json"]
    C.need(len(matches)==1 and not matches[0].is_dir() and matches[0].file_size==expected["bytes"]<=16777216,"Exact bounded original manifest before payload")
    with archive.open(matches[0]) as stream:
        raw=stream.read(expected["bytes"]+1)
        C.need(len(raw)==expected["bytes"] and stream.read(1)==b"","Complete original manifest EOF and CRC")
    equal(C.pin(raw),expected,"Whole pinned original producer manifest")
    value=C.strict(raw);equal(C.encoded(value),raw,"Canonical original manifest bytes")
    return raw,value
def preflight(infos,manifest,manifest_pin,bounds):
    C.need(type(manifest.get("files")) is dict and type(manifest.get("clean_proof",{}).get("evidence")) is dict,"Complete original payload and proof inventory")
    payload=manifest["files"];evidence=manifest["clean_proof"]["evidence"]
    C.need(0<len(payload)<=bounds["payload_files"] and 0<len(evidence)<=bounds["evidence_files"],"Separate original payload/proof counts")
    expected={"manifest.json":manifest_pin};totals={"payload":0,"evidence":0}
    for group,rows in (("payload",payload),("evidence",evidence)):
        for name,row in rows.items():
            B.K.safe_relative(name);identity=row["identity"] if group=="payload" else row;B.K.pin_shape(identity)
            if group=="payload":C.need(row["mode"]=="100644","Ordinary original payload mode")
            C.need(identity["bytes"]<=bounds[group+"_member_bytes"],"Original declared per-file cap before extraction")
            totals[group]+=identity["bytes"];C.need(totals[group]<=bounds[group+"_total_bytes"],"Original separate aggregate cap before extraction")
            expected[group+"/"+name]=identity
    ancestors=set()
    for name in expected:
        parts=name.split("/")
        for i in range(1,len(parts)):ancestors.add("/".join(parts[:i]))
    C.need(not (ancestors&set(expected)),"No original file parent collision")
    C.need(len(infos)<=len(expected)+len(ancestors),"Complete finite ZIP member domain")
    seen=set();regular=set()
    for info in infos:
        name=D.safe_member(info,max(bounds["payload_member_bytes"],bounds["evidence_member_bytes"]))
        path=name.rstrip("/");C.need(path not in seen,"Unique original ZIP member");seen.add(path)
        C.need(info.flag_bits&~0x080e==0,"Only original supported ZIP flags")
        if info.is_dir():C.need(path in ancestors,"Only expected original directory ancestors")
        else:
            C.need(path in expected and info.file_size==expected[path]["bytes"],"Every whole original file and declared size selected before extraction")
            regular.add(path)
    C.need(regular==set(expected),"No missing or extra original payload/proof member")
    return expected,totals
def extract_product(archive_path,destination,part,bounds):
    archive_path=Path(archive_path);destination=Path(destination)
    before=C.file_pin(archive_path,part["artifact"]["bytes"])
    C.need(before["bytes"]==part["artifact"]["bytes"] and before["sha256"]==part["artifact"]["sha256"],"Exact whole original ZIP before quarantine extraction")
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh quarantine destination")
    details=[];observed={}
    with zipfile.ZipFile(archive_path) as archive,archive_path.open("rb") as rawfile,mmap.mmap(rawfile.fileno(),0,access=mmap.ACCESS_READ) as raw:
        infos=archive.infolist();manifest_raw,manifest=read_manifest(archive,infos,part["manifest"])
        expected,totals=preflight(infos,manifest,part["manifest"],bounds)
        layout=zip_layout(raw,archive,infos)
        destination.mkdir(mode=0o700,parents=False)
        for info in infos:
            path=info.filename.rstrip("/");out=destination/path
            if info.is_dir():out.mkdir(mode=0o700,parents=True,exist_ok=True);continue
            out.parent.mkdir(mode=0o700,parents=True,exist_ok=True);amount=0
            h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0")
            with archive.open(info) as source,out.open("xb") as target:
                while True:
                    block=source.read(1048576)
                    if not block:break
                    amount+=len(block);C.need(amount<=info.file_size,"Running exact original member bound")
                    target.write(block);h.update(block);g.update(block)
                target.flush();os.fsync(target.fileno())
            C.need(amount==info.file_size,"Complete original member CRC and EOF")
            identity={"bytes":amount,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
            equal(identity,expected[path],"Whole original payload/proof byte identity");os.chmod(out,0o644)
            C.match(out,identity,max(bounds["payload_member_bytes"],bounds["evidence_member_bytes"]));observed[path]=identity
            details.append({"path":path,"identity":identity,"crc32":info.CRC,"compression_method":info.compress_type,
              "compressed_bytes":info.compress_size,"flags":info.flag_bits,"local_header_offset":info.header_offset})
    equal(observed,expected,"Every complete original member extracted");equal(C.file_pin(archive_path,part["artifact"]["bytes"]),before,"Original ZIP remains exact")
    return {"schema":"p196.resume7768.original-product-census.v1","archive":before,"manifest":part["manifest"],
      "members":details,"files":observed,"totals":totals,"layout":layout,"all_member_CRCs_read":True,"all_members_read_to_EOF":True}


def archive_grants(root,selection):
    expected=[{"artifact_id":p["artifact"]["id"],"bytes":p["artifact"]["bytes"],"sha256":p["artifact"]["sha256"],
      "prior_original_requests":0,"max_original_requests":1,"max_signed_requests":1,
      "max_original_LOG_requests":0,"retries":0} for p in selection["parts"]]
    equal(root["original_archive_grants"],expected,"Only genuine exact four unused original endpoints")
    return expected
def validate_closed_acquisitions(directory,selection,root):
    directory=Path(directory);archive_grants(root,selection)
    C.need(directory.is_dir() and not directory.is_symlink()
           and set(p.name for p in directory.iterdir())=={"part%02d"%i for i in range(4)},"Complete four original-custody directories")
    result=[];signed=0
    for index,part in enumerate(selection["parts"]):
        folder=directory/("part%02d"%index);selected=profile(selection,index)
        C.need(folder.is_dir() and not folder.is_symlink()
               and set(p.name for p in folder.iterdir())=={"acquisition.json","artifact.zip","run-metadata.json","job-metadata.json","artifact-metadata.json","MEMBERS.json"},
               "Complete original archive/journal/metadata/census custody")
        _,state=B.K.bounded_json(folder/"acquisition.json",1048576)
        for key,want in (("schema","p196.common04.acquisition.v1"),("status","ORIGINAL_ARCHIVE_CLOSED"),
                         ("original_run",selection["original"]["run"]),("original_job",part["job_id"]),("artifact",part["artifact"]["id"]),
                         ("original_archive_requests",1),("original_log_requests",0),("retries",0)):
            equal(state.get(key),want,"Closed exact original journal "+key)
        C.need(type(state.get("signed_requests")) is int and state["signed_requests"] in (0,1),"At most one signed request")
        C.need(set(state.get("metadata",{}))=={"run","job","artifact"},"Complete original metadata journal")
        events=[]
        for role in ("run","job","artifact"):
            entry=state["metadata"][role];C.need(entry["status"]=="COMPLETE_VALIDATED","No unresolved original metadata")
            route={"run":"/repos/"+selection["repository"]+"/actions/runs/"+str(selection["original"]["run"]),
                   "job":"/repos/"+selection["repository"]+"/actions/jobs/"+str(part["job_id"]),
                   "artifact":"/repos/"+selection["repository"]+"/actions/artifacts/"+str(part["artifact"]["id"])}[role]
            equal(entry["route"],route,"Only selected original metadata route")
            C.match(folder/(role+"-metadata.json"),entry["identity"],selection["bounds"]["metadata_bytes"])
            value=C.strict((folder/(role+"-metadata.json")).read_bytes())
            {"run":validate_run,"job":validate_job,"artifact":D.validate_artifact}[role](value,selected)
            events.extend([("METADATA_INTENT",{"role":role,"route":route}),
                           ("METADATA_COMPLETE",{"role":role,"identity":entry["identity"]})])
        route="/repos/"+selection["repository"]+"/actions/artifacts/"+str(part["artifact"]["id"])+"/zip"
        events.append(("ORIGINAL_ARCHIVE_INTENT",{"artifact":part["artifact"]["id"],"route":route}))
        if state["signed_requests"]:
            C.need(len(state["events"])>7,"Complete single signed request event")
            detail=state["events"][7]["detail"]
            C.need(set(detail)=={"artifact","host"} and detail["artifact"]==part["artifact"]["id"] and isinstance(detail["host"],str),
                   "No credentials or signed query in retained journal")
            D.signed_destination("https://"+detail["host"]+"/selected")
            events.append(("SIGNED_DOWNLOAD_INTENT",detail))
        identity=C.file_pin(folder/"artifact.zip",part["artifact"]["bytes"])
        C.need(identity["bytes"]==part["artifact"]["bytes"] and identity["sha256"]==part["artifact"]["sha256"],"Every complete retained original ZIP")
        equal(identity,state["archive"],"Closed journal whole ZIP identity")
        events.append(("ORIGINAL_ARCHIVE_COMPLETE",{"artifact":part["artifact"]["id"],"identity":identity}))
        C.need(len(state["events"])==len(events),"No omitted or extra original acquisition event")
        for ordinal,(event,detail) in enumerate(events):
            row=state["events"][ordinal]
            C.need(set(row)=={"index","event","detail","time"} and type(row["index"]) is int and row["index"]==ordinal
                   and isinstance(row["time"],str) and row["time"],"Complete ordered acquisition event")
            equal(row["event"],event,"Exact original event order");equal(row["detail"],detail,"Exact original event data")
        _,members=B.K.bounded_json(folder/"MEMBERS.json",16777216)
        C.need(members["schema"]=="p196.resume7768.original-product-census.v1"
               and members["all_member_CRCs_read"] is True and members["all_members_read_to_EOF"] is True,"Complete original extraction result")
        equal(members["archive"],identity,"Extraction uses the exact retained original ZIP")
        equal(members["manifest"],part["manifest"],"Original whole manifest selection")
        C.need(type(members["members"]) is list and len({r["path"] for r in members["members"]})==len(members["members"]),
               "Complete unique original member index")
        equal({r["path"]:r["identity"] for r in members["members"]},members["files"],"Whole original member index/census correspondence")
        result.append({"partition":index,"artifact":part["artifact"],"journal":C.file_pin(folder/"acquisition.json",1048576),
          "archive":identity,"members":C.file_pin(folder/"MEMBERS.json",16777216),
          "original_requests":1,"signed_requests":state["signed_requests"],"metadata_requests":3,"retries":0,"original_LOG_requests":0})
        signed+=state["signed_requests"]
    return {"schema":"p196.resume7768.closed-original-acquisitions.v1","status":"ALL_FOUR_ORIGINALS_CLOSED",
            "parts":result,"metadata_requests":12,"original_requests":4,"signed_requests":signed,"retries":0,"original_LOG_requests":0}
def acquire_four(directory,products,selection,root,token):
    directory=Path(directory);products=Path(products);archive_grants(root,selection)
    C.need(not directory.exists() and not directory.is_symlink() and not products.exists() and not products.is_symlink(),"Fresh original quarantine and custody roots")
    C.need(isinstance(token,str) and token,"Explicit original-read credential")
    directory.mkdir(mode=0o700);products.mkdir(mode=0o700);acquisitions=[]
    for index in range(4):
        target=directory/("part%02d"%index);target.mkdir(mode=0o700)
        acquisitions.append(Acquisition(target,profile(selection,index),token))
    token=""
    # Complete all twelve metadata checks before the first original ZIP endpoint.
    for acquisition in acquisitions:
        for role in ("run","job","artifact"):acquisition.metadata(role)
    for index,acquisition in enumerate(acquisitions):
        archive=acquisition.archive();part=selection["parts"][index]
        census=extract_product(archive,products/part["artifact"]["name"],part,selection["bounds"])
        C.atomic(acquisition.directory/"MEMBERS.json",census,initial=True)
    return validate_closed_acquisitions(directory,selection,root)
