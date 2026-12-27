#!/usr/bin/env python3
"""Isolated Root95 TenNineOne original-member restoration; source-only until separately selected."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, subprocess, sys, tempfile
import urllib.error, urllib.request

ADDITIONAL_MODULES=["P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile"]
FOUNDATION="P196.Foundations.LychrelDigitSums"

REPOSITORY="taco-jpg/p196-algorithm"
MODULE="P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile"
ACCEPTANCE_KIND="ROOT95_ORIGINAL_MEMBERS"
PROVENANCE_KIND="root95_members"
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
MAX_GIT_METADATA_BYTES=8*1024*1024
HTTP_TIMEOUT_SECONDS=120
SPECIFICATION_PIN={
  "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c202-TenNineOne-original-member-specification-UNSELECTED.json",
  "blob": "456de1f1a0cde05843da83cdb7a3f7a8febf0178",
  "bytes": 28670,
  "sha256": "60a4a13cf5446b7c296434eafa46faebb4dc3e137af02e27a23b1a334da7ff25"
}
FIXED_RUNTIME={
  "toolchain": "leanprover/lean4:v4.19.0",
  "archive_bytes": 343842845,
  "archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
  "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
  "libleanshared_sha256": "2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d",
  "checker_source_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f"
}
CHECKER_SHA256="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
FOUNDATION_SOURCE={"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"}
FOUNDATION_OBJECT={"bytes":13922984,"sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"}
STANDARD_IMPORTS=[
  {
    "module": "Init",
    "sha256": "f14f6c9ea0d9eb2a6fe7bdad84a6610657db3d006805708c1a62ac72b676e944"
  },
  {
    "module": "Std",
    "sha256": "7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"
  }
]
MEMBER_NAMES=[
  "actual-target-files/P196/Actual196NongrowthAdjacency/TenNineOneIncomingProfile.lean",
  "actual-target-files/P196/Actual196NongrowthAdjacency/TenNineOneIncomingProfile.olean",
  "actual-imported-audits/ImportedAudit2.lean.txt",
  "accepted-modules/P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile.json",
  "dependency-context.json",
  "actual-run-identity.json",
  "runtime_manifest.original.json",
  "artifact-bindings.json",
  "native-attempt-result.json",
  "accepted-targets.json",
  "stages/02-compile.json",
  "stages/02-compile.started.json",
  "logs/02-compile.log",
  "stages/02-replay.json",
  "stages/02-replay.started.json",
  "logs/02-replay.log",
  "stages/02-audit.json",
  "stages/02-audit.started.json",
  "logs/02-audit.log"
]
ROOT=HERE=CONTEXT=EVIDENCE=ORIGIN_CACHE=None
_PREPARED=None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""): h.update(block)
    return h.hexdigest()

def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args])

def is_hex(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def relative(value):
    assert isinstance(value,str) and value
    path=PurePosixPath(value)
    assert not path.is_absolute() and ".." not in path.parts and "\\" not in value
    return Path(*path.parts)

def put(path,data):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==data, "refusing to replace prior evidence: "+str(path)
    else:
        path.write_bytes(data)

def record(name,value):
    put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\n").encode())

def check(path,pin,size=None):
    path=Path(path)
    assert path.is_file() and not path.is_symlink()
    if size is not None: assert path.stat().st_size==size,str(path)
    assert digest(path)==pin,str(path)

def module_path(module,suffix):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*",module)
    return Path(*module.split(".")).with_suffix(suffix)

def observed_axioms(raw):
    result={}
    for name,values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=sorted(v.strip() for v in values.split(",") if v.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=[]
    assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"
    return result


def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode("ascii")+b"\0"+data).hexdigest()

def no_duplicates(items):
    out={}
    for key,value in items:
        require(key not in out,"Duplicate JSON key")
        out[key]=value
    return out

def parse_json(data):
    return json.loads(data.decode("utf-8"),object_pairs_hook=no_duplicates)

def strict_relative(value):
    require(isinstance(value,str) and value and "\0" not in value
        and "\\" not in value and ":" not in value and "\n" not in value
        and "\r" not in value,"Invalid member-relative path")
    p=PurePosixPath(value)
    require(not p.is_absolute() and str(p)==value
        and all(part not in ("",".","..",".git") for part in p.parts),
        "Noncanonical member-relative path")
    return Path(*p.parts)

def exact_pin_bytes(data,pin):
    require(type(pin.get("bytes")) is int and pin["bytes"]>=0,"Invalid byte pin")
    expected_blob=pin.get("git_blob",pin.get("blob"))
    require(is_hex(expected_blob,40) and is_hex(pin.get("sha256"),64),"Invalid content pin")
    require(len(data)==pin["bytes"] and sha(data)==pin["sha256"]
        and git_blob(data)==expected_blob,"Complete byte/SHA256/Git pin mismatch")
    return data

def exact_local_file(path,pin):
    path=Path(path)
    require(path.is_file() and not path.is_symlink(),"Missing regular pinned input")
    require(path.stat().st_size==pin["bytes"],"Pinned input size differs")
    return exact_pin_bytes(path.read_bytes(),pin)

def same_record(a,b):
    return json.dumps(a,sort_keys=True,separators=(",",":"))==json.dumps(
        b,sort_keys=True,separators=(",",":"))

def current_manifest(root,manifest_pin):
    require(__debug__ and sys.flags.optimize==0,"Original assertions must remain enabled")
    require(os.environ.get("GITHUB_ACTIONS")=="true","Native GitHub Actions restore only")
    require(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY,"Wrong native repository")
    require(is_hex(os.environ.get("GITHUB_SHA"),40),"Missing native source commit")
    require(manifest_pin["path"]==
        "research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/gate_manifest.json",
        "Wrong active manifest path")
    require(manifest_pin["sha256"]==os.environ.get("P196_EXPECTED_MANIFEST_SHA256"),
        "Manifest is not the workflow-pinned selection")
    require(git("rev-parse","HEAD").decode("ascii").strip()==os.environ["GITHUB_SHA"],
        "Native checkout head differs")
    raw=exact_local_file(root/strict_relative(manifest_pin["path"]),manifest_pin)
    require(git("rev-parse","HEAD:"+manifest_pin["path"]).decode("ascii").strip()
        ==git_blob(raw),"Active manifest is not the immutable checked-out blob")
    manifest=parse_json(raw)
    require(manifest["verification_scope"]=="TARGET_ONLY"
        and manifest["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED",
        "Unexpected verification scope")
    require(manifest["runtime"]==FIXED_RUNTIME,"Fixed current runtime changed")
    execution=manifest["execution"]
    require(execution["maximum_address_space_bytes"]==CAP
        and execution["stack_bytes"]==64*1024**2
        and execution["per_stage_wall_seconds"]==BUDGET
        and execution["affinity_cpus"]==execution["lean_threads"]==1,
        "Current native resource policy changed")
    require(execution["accepted_dependency_source_rebuilds"]==
        execution["accepted_dependency_kernel_replays"]==0,
        "Accepted dependency proof action is not allowed")
    require(all(t["module"]!=MODULE for t in manifest["targets"]),
        "An accepted original cannot also be a fresh target")
    files={p["path"]:p for p in manifest["files"]}
    require(len(files)==len(manifest["files"]),"Duplicate selected manifest file")
    selections=manifest.get("root95_original_member_restorations")
    require(isinstance(selections,list) and len(selections)==1,
        "A separately reviewed exact Root95 selection is required")
    selected=selections[0]
    require(selected["module"]==MODULE
        and selected["acceptance_kind"]==ACCEPTANCE_KIND
        and selected["provenance_discriminator"]==PROVENANCE_KIND,
        "Wrong isolated original-member dispatch")
    require(selected["restoration_only"] is True
        and selected["new_compilations"]==selected["new_replays"]==0,
        "Root95 selection must be restoration only")
    require(selected["specification"]==SPECIFICATION_PIN,
        "Only the frozen one-module specification is supported")
    adapter_pin=selected["adapter"]
    require(files.get(adapter_pin["path"])==adapter_pin,
        "Adapter pin is outside the selected file manifest")
    require((root/strict_relative(adapter_pin["path"])).resolve()
        ==Path(__file__).resolve(),"Loaded adapter path differs")
    exact_local_file(Path(__file__),adapter_pin)
    require(files.get(SPECIFICATION_PIN["path"])==SPECIFICATION_PIN,
        "Specification is outside the selected file manifest")
    review_pin=selected["independent_review"]
    require(files.get(review_pin["path"])==review_pin,
        "Independent review is outside the selected file manifest")
    review=parse_json(exact_local_file(root/strict_relative(review_pin["path"]),review_pin))
    require(review["all_checks_pass"] is True and review["findings"]==[],
        "Independent adapter review has not passed")
    require(review["reviewer"]!="verification_route"
        and isinstance(review["reviewer"],str) and review["reviewer"],
        "Adapter authorship is not an independent review")
    require(review["subjects"]["adapter"]==adapter_pin
        and review["subjects"]["specification"]==SPECIFICATION_PIN,
        "Independent review subjects differ")
    require(selected["checker_sha256"]==CHECKER_SHA256,
        "Fixed official checker identity changed")
    return manifest,selected

class NoGitRedirects(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        raise RuntimeError("Git metadata/member redirects are forbidden")

class NativePinnedGitMembers:
    """Only the exact immutable Git addresses in the selected specification."""
    def __init__(self,root,spec):
        require(os.environ.get("GITHUB_ACTIONS")=="true" and __debug__,
            "Pinned member acquisition is native-only")
        self.root=Path(root).resolve()
        self.commit=spec["carrier"]["commit"]
        self.tree=spec["carrier"]["tree"]
        require(is_hex(self.commit,40) and is_hex(self.tree,40),"Missing carrier identities")
        origins=[spec["intake_review"],spec["file_manifest"],spec["transport_receipt"]]+spec["members"]
        self.allowed={}
        local=set()
        for pin in origins:
            require(pin["commit"]==self.commit,"Member source commit differs")
            path=str(strict_relative(pin["path"]))
            destination=str(strict_relative(pin["local_file"]))
            require((self.commit,path) not in self.allowed and destination not in local,
                "Duplicate original address or staging path")
            require(type(pin["bytes"]) is int and 0<=pin["bytes"]<=MAX_GIT_METADATA_BYTES
                and is_hex(pin["git_blob"],40) and is_hex(pin["sha256"],64),
                "Invalid pinned member identity")
            self.allowed[(self.commit,path)]=dict(pin);local.add(destination)
        require(len(self.allowed)==22,"Only the exact22 original addresses are supported")
        self.commit_cache={};self.tree_cache={};self.data_cache={}
        self.path_bindings={};self.reads=[]
        self.counts={"commit_requests":0,"tree_requests":0,"blob_requests":0}
        self.opener=urllib.request.build_opener(
            urllib.request.ProxyHandler({}),NoGitRedirects())

    def _api(self,kind,oid,maximum):
        require(kind in ("commits","trees","blobs") and is_hex(oid,40),
            "Only immutable Git API routes are allowed")
        require(type(maximum) is int and 0<maximum<=16*1024*1024,
            "Invalid bounded API response size")
        url="https://api.github.com/repos/"+REPOSITORY+"/git/"+kind+"/"+oid
        request=urllib.request.Request(url,headers={
            "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
            "User-Agent":"p196-root95-original-member-restoration"})
        token=os.environ.get("GH_TOKEN")
        require(isinstance(token,str) and token,"Native contents-read token is required")
        request.add_header("Authorization","Bearer "+token)
        try:
            with self.opener.open(request,timeout=HTTP_TIMEOUT_SECONDS) as response:
                require(response.status==200 and response.geturl()==url,
                    "Unexpected Git response")
                length=response.headers.get("Content-Length")
                if length is not None:
                    require(length.isdecimal() and int(length)<=maximum,
                        "Git response exceeds its pinned cap")
                raw=response.read(maximum+1)
        except urllib.error.HTTPError as exc:
            raise RuntimeError("Immutable Git read failed with HTTP "+str(exc.code)) from None
        except urllib.error.URLError:
            raise RuntimeError("Immutable Git read transport failed") from None
        require(len(raw)<=maximum,"Git response exceeded its pinned cap")
        value=parse_json(raw)
        require(isinstance(value,dict) and value.get("sha")==oid,
            "Git API immutable identity differs")
        return value

    def commit_metadata(self,commit):
        require(commit==self.commit,"Unselected historical commit")
        if commit not in self.commit_cache:
            value=self._api("commits",commit,MAX_GIT_METADATA_BYTES)
            require(value["tree"]["sha"]==self.tree,"Original carrier root tree differs")
            self.commit_cache[commit]=value;self.counts["commit_requests"]+=1
        return self.commit_cache[commit]

    def _tree(self,oid):
        if oid not in self.tree_cache:
            value=self._api("trees",oid,MAX_GIT_METADATA_BYTES)
            require(value.get("truncated") is False and isinstance(value["tree"],list),
                "Incomplete original Git tree")
            entries={}
            for item in value["tree"]:
                require(isinstance(item["path"],str) and "/" not in item["path"]
                    and item["path"] not in entries,"Duplicate/nonlocal Git tree entry")
                entries[item["path"]]=item
            self.tree_cache[oid]=entries;self.counts["tree_requests"]+=1
        return self.tree_cache[oid]

    def _leaf(self,pin):
        tree=self.commit_metadata(pin["commit"])["tree"]["sha"]
        parts=pin["path"].split("/");chain=[]
        for index,part in enumerate(parts):
            entries=self._tree(tree)
            require(part in entries,"Pinned original path is absent")
            leaf=entries[part];chain.append({"parent_tree":tree,**leaf})
            if index+1<len(parts):
                require(leaf["type"]=="tree" and leaf["mode"]=="040000"
                    and is_hex(leaf["sha"],40),"Original path intermediate differs")
                tree=leaf["sha"]
            else:
                require(leaf["type"]=="blob" and leaf["mode"]=="100644"
                    and leaf["sha"]==pin["git_blob"] and leaf["size"]==pin["bytes"],
                    "Original path leaf identity differs")
        self.path_bindings[(pin["commit"],pin["path"])]=chain

    def read(self,origin,maximum):
        key=(origin["commit"],str(strict_relative(origin["path"])))
        require(key in self.allowed and origin==self.allowed[key],
            "Read outside the exact selected22 original addresses")
        require(type(maximum) is int and 0<=origin["bytes"]<=maximum,
            "Member exceeds caller cap")
        if key not in self.data_cache:
            self._leaf(origin)
            cap=2*origin["bytes"]+65536
            response=self._api("blobs",origin["git_blob"],cap)
            require(response["encoding"]=="base64" and response["size"]==origin["bytes"]
                and isinstance(response["content"],str),"Unexpected Git blob representation")
            encoded=response["content"].replace("\n","")
            data=base64.b64decode(encoded.encode("ascii"),validate=True)
            exact_pin_bytes(data,origin)
            if origin["path"].endswith(".json"):
                parse_json(data)
            self.data_cache[key]=data;self.counts["blob_requests"]+=1
            self.reads.append({"commit":origin["commit"],"path":origin["path"],
                "git_blob":origin["git_blob"],"bytes":origin["bytes"],
                "sha256":origin["sha256"],"transport":"immutable-git-member",
                "original_endpoint_requested":False})
        data=self.data_cache[key]
        exact_pin_bytes(data,origin)
        return data

    def stage(self):
        for pin in self.allowed.values():
            data=self.read(pin,pin["bytes"])
            target=HERE/strict_relative(pin["local_file"])
            put(target,data);target.chmod(0o444)

    def summary(self):
        return {"schema":"p196.r94.root95-native-git-member-transport.v1",
            "carrier_commit":self.commit,"carrier_tree":self.tree,
            "pinned_addresses":22,"complete_reads":list(self.reads),
            "actual_path_bindings":[{"commit":k[0],"path":k[1],"chain":v}
                for k,v in self.path_bindings.items()],
            "requests":dict(self.counts),"original_endpoint_requests":0,
            "archive_requests":0,"archive_reconstruction":False,
            "proof_native_commands":0,"credential_material_recorded":False}

def verify_origin_commit(commit):
    assert is_hex(commit,40)
    assert ORIGIN_CACHE.root==ROOT.resolve()
    return ORIGIN_CACHE.commit_metadata(commit)

def bound_origin(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and type(binding["bytes"]) is int
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    verify_origin_commit(binding["commit"])
    data=ORIGIN_CACHE.read(binding,binding["bytes"])
    assert data==path.read_bytes()
    return data

def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data

def stored_original_members(spec):
    report=json.loads(bound_origin(spec["intake_review"]))
    assert report["checks_failed"]==0 and report["blockers"]==[]
    for item in spec["intake_assertions"]:
        value=report
        for key in item["path"]:
            value=value[key]
        assert value==item["value"]
    inventory=json.loads(bound_origin(spec["file_manifest"]))
    transport=json.loads(bound_origin(spec["transport_receipt"]))
    for value in (inventory,transport):
        assert value["original"]==spec["original"]
        assert value["original_archive_bytes"]==spec["archive"]["bytes"]
        assert value["original_archive_sha256"]==spec["archive"]["sha256"]
        assert value["computed_original_zip_git_blob"]==spec["archive"]["computed_git_blob"]
        assert value["original_zip_git_blob"] is None and value["original_zip_path"] is None
        assert value["original_artifact_acquisitions"]==spec["archive"]["original_artifact_acquisitions"]
    assert spec["archive"]["whole_blob_stored"] is False
    assert transport["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert transport["all_original_bytes_preserved"] is True
    assert transport["all_original_member_crc_and_manifest_pins_verified"] is True
    assert transport["original_zip_verified"] is True and transport["proof_native_commands"]==0
    assert transport["carrier_prefix"]==spec["carrier"]["prefix"]
    bodies={}
    for item in spec["members"]:
        name=str(relative(item["member"]))
        assert name not in bodies and item["commit"]==spec["carrier"]["commit"]
        assert item["path"]==spec["carrier"]["prefix"]+"/members/"+name
        saved=inventory["files"]["members/"+name]
        assert saved["role"]=="unchanged-original-zip-member"
        for field in ("bytes","sha256","git_blob"):
            assert item[field]==saved[field]
        bodies[name]=bound_origin(item)
    manifest=json.loads(checked_member(bodies,spec["manifest"]))
    assert manifest["head"]==spec["original"]["head_sha"] and manifest["mode"]=="standalone"
    for item in spec["members"]:
        if item["member"]!="artifact-bindings.json":
            original=manifest["files"][item["member"]]
            assert original=={"bytes":item["bytes"],"sha256":item["sha256"]}
    return bodies

def restore_additional_module(spec,closure,old):
    expected=spec["expected"];module=expected["module"]
    assert module in ADDITIONAL_MODULES and module not in old
    assert all(m in old for m in expected["imports"]), "original dependency restoration order"
    bodies=stored_original_members(spec)
    index=expected["target_index"];prefix=str(index).zfill(2)
    source_name="actual-target-files/"+str(module_path(module,".lean"))
    object_name="actual-target-files/"+str(module_path(module,".olean"))
    assert spec["source_member"]["member"]==source_name
    assert spec["object"]["member"]==object_name
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"
    assert spec["accepted_module"]["member"]=="accepted-modules/"+module+".json"
    assert spec["dependency_context"]["member"]=="dependency-context.json"
    assert spec["run_identity"]["member"]=="actual-run-identity.json"
    assert spec["native_result"]["member"]=="native-attempt-result.json"
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    for role,data in (("source",source),("audit",audit)):
        assert len(data)==expected[role]["bytes"] and sha(data)==expected[role]["sha256"]
        actual_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert actual_blob==expected[role]["git_blob"]
    assert [line.strip()[7:] for line in source.decode().splitlines()
            if line.strip().startswith("import ")]==expected["source_imports"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(expected["endpoints"])
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["endpoints"]
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    accepted=json.loads(checked_member(bodies,spec["accepted_module"]))
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    head=expected["source_commit"]
    assert identity["source_commit"]==head
    assert identity["github_run_id"]==str(expected["run_id"]) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone"
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==module
    assert accepted["source_commit"]==head
    assert accepted["original_source_packet_commit"]==expected["original_source_packet_commit"]
    assert accepted["source_sha256"]==expected["source"]["sha256"]
    assert accepted["source_bytes"]==expected["source"]["bytes"]
    assert accepted["object"]==object_pin and accepted["endpoints"]==expected["endpoints"]
    assert accepted["explicit_imported_types"]==len(expected["endpoints"])
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==head
    assert dep["old_module_count"]==len(dep["dependencies"])
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for name,item in old.items():
        if name in dep["dependencies"]:
            for role in ("source","object"):
                assert dep["dependencies"][name][role]=={
                    "bytes":item[role+"_bytes"],"sha256":item[role+"_sha256"]}
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert accepted["checker"]==dep["toolchain"]["checker"]
    assert accepted["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
    assert {v["module"]:v["sha256"] for v in dep["standard_imports"]}=={
        v["module"]:v["sha256"] for v in closure["standard_imports"]}
    direct={m:{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]}
        for m in expected["imports"]}
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name=prefix+"-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i];started_pin=spec["stage_started"][i]
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        assert started_pin["member"]=="stages/"+name+".started.json"
        raw_stage=checked_member(bodies,pin)
        stage=json.loads(raw_stage);started=json.loads(checked_member(bodies,started_pin))
        log=checked_member(bodies,logpin)
        assert stage["status"]=="PASS" and stage["returncode"]==0
        assert stage["module"]==module and stage["kind"]==kind
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["dependency_context_sha256"]==accepted["dependency_context_sha256"]
        assert stage["direct_dependency_bindings"]==direct
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][module]==expected["source"]["sha256"]
        assert stage["object_hashes_after"][module]==object_pin
        for other,pin_before in stage["object_hashes_before"].items():
            if other!=module:
                assert stage["object_hashes_after"][other]==pin_before
        if kind=="compile":
            assert stage["object_hashes_before"][module] is None
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",
                str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["checker"]["path"],"-v",module]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit"+str(index)+".lean"]
        assert stage["command"]==expected_command
        for key in ("command","cwd","environment","module","kind","source_hashes_before",
                    "object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==expected["source"]["sha256"]
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",log.decode("utf-8"))
        receipts.append({"name":name,"sha256":sha(raw_stage),"status":"PASS"})
        logs[kind]=log.decode("utf-8")
    assert accepted["stage_receipts"]==receipts
    compile_axioms=observed_axioms(logs["compile"])
    audit_axioms=observed_axioms(logs["audit"])
    assert set(compile_axioms)==set(expected["endpoints"])
    assert compile_axioms==audit_axioms==accepted["observed_axioms"]
    assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")
    assert outcome["status"]==spec["original_cohort_status"]
    assert module in outcome["completed_modules"]
    assert outcome["produced_objects"][module]==object_pin
    assert outcome["native_stage_count"]==len(outcome["receipts"])>=3*index
    assert outcome["receipts"][3*(index-1):3*index]==receipts
    cohort_present="accepted-targets.json" in bodies
    if cohort_present:
        assert isinstance(spec["cohort_receipt"],dict)
        assert spec["cohort_receipt"]["member"]=="accepted-targets.json"
        cohort=json.loads(checked_member(bodies,spec["cohort_receipt"]))
        assert cohort["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
        assert cohort["source_commit"]==head
        if "original_source_packet_commits" in cohort:
            assert "original_source_packet_commit" not in cohort
            source_origins=cohort["original_source_packet_commits"]
            assert isinstance(source_origins,dict)
            assert set(source_origins)==set(cohort["modules"])
            assert all(is_hex(origin,40) for origin in source_origins.values())
            assert source_origins[module]==expected["original_source_packet_commit"]
            for original_module,original_receipt in cohort["modules"].items():
                assert original_receipt["original_source_packet_commit"]==source_origins[original_module]
        else:
            assert cohort["original_source_packet_commit"]==expected["original_source_packet_commit"]
            for original_receipt in cohort["modules"].values():
                assert original_receipt["original_source_packet_commit"]==cohort["original_source_packet_commit"]
        assert cohort["modules"][module]==accepted
        assert cohort["endpoint_count"]==cohort["explicit_imported_types"]
        assert cohort["endpoint_count"]==sum(len(v["endpoints"]) for v in cohort["modules"].values())
        assert cohort["old_module_builds"]==cohort["old_module_replays"]==0
        assert cohort["canonical_verifier_invoked"] is False and cohort["canonical_replay_ledger_used"] is False
    else:
        assert spec["cohort_receipt"] is None
    if outcome["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
        assert cohort_present
    review_raw=bound_origin(spec["intake_review"])
    assert isinstance(json.loads(review_raw),dict)
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(module,suffix)
        put(dest,data);dest.chmod(0o444)
    record_name="original-additional/"+module
    record("original-inputs/"+module+".provenance.json",{
        "schema":"p196-affine-nine-intaken-member-reference-v1",
        "status":"PREVIOUSLY_INTAKEN_ORIGINAL_MEMBERS_RESTORED",
        "module":module,"original":spec["original"],"carrier":spec["carrier"],
        "archive_identity":spec["archive"],"genuine_intake_review":spec["intake_review"],
        "current_archive_reconstruction":False,"current_intake_invocations":0,
        "original_endpoint_requests":0,"proof_native_commands":0,
        "whole_zip_stored":False,"trace":None,"canonical_replay_key":None})
    put(EVIDENCE/record_name/"intake-review.json",review_raw)
    selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",
        "dependency_context","run_identity","native_result")]
    selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]
    if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])
    for pin in selected:
        put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))
    record("original-additional-restoration/"+module+".json",{
        "status":"RESTORED_ORIGINAL_STANDALONE_ACCEPTED_MODULE",
        "module":module,"original_run_id":expected["run_id"],"original_head":head,
        "original_cohort_status":outcome["status"],"archive_sha256":spec["archive"]["sha256"],
        "manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":expected["endpoints"],"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_historical_modules_not_restored":True,"ledger_written":False})
    return {"module":module,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}


def verify_current_runtime(paths):
    required={"lean","checker","libleanshared","Init","Std","checker_source_commit"}
    require(isinstance(paths,dict) and set(paths)==required,
        "Exact current runtime paths are required before Root95 restoration")
    require(paths["checker_source_commit"]==FIXED_RUNTIME["checker_source_commit"],
        "Current checker source commit differs")
    expected={"lean":FIXED_RUNTIME["compiler_sha256"],"checker":CHECKER_SHA256,
        "libleanshared":FIXED_RUNTIME["libleanshared_sha256"],
        "Init":STANDARD_IMPORTS[0]["sha256"],"Std":STANDARD_IMPORTS[1]["sha256"]}
    actual={}
    for role,pin in expected.items():
        path=Path(paths[role])
        check(path,pin)
        actual[role]={"path":str(path.resolve()),"bytes":path.stat().st_size,"sha256":pin}
    require(actual["Init"]["bytes"]==20864 and actual["Std"]["bytes"]==17800
        and actual["libleanshared"]["bytes"]==153918616,
        "Original/current runtime library sizes differ")
    closure={"runtime":{"checker_commit":paths["checker_source_commit"]},
        "toolchain":{role:actual[role] for role in ("lean","checker")},
        "standard_imports":[{"module":role,"path":actual[role]["path"],
            "sha256":actual[role]["sha256"]} for role in ("Init","Std")]}
    return closure,actual

def validate_selected_row(row,spec):
    require(isinstance(row,dict) and row["module"]==MODULE
        and row["acceptance_kind"]==ACCEPTANCE_KIND
        and row["provenance_discriminator"]==PROVENANCE_KIND,
        "Wrong original-member row")
    require(row["original_member_specification"]==SPECIFICATION_PIN,
        "Row specification differs")
    require(row["source"]==spec["source_member"] and row["object"]==spec["object"],
        "Row source/object member pins differ")
    require(row["direct_imports"]==spec["expected"]["imports"]==[FOUNDATION],
        "Original direct import order differs")
    require(row["trace"] is None and row["replay_key"] is None
        and row["report_id"] is None,"No R94 report/trace/key may be synthesized")

def validate_original_runtime_manifest(spec,current):
    raw=ORIGIN_CACHE.read(spec["runtime_manifest"],spec["runtime_manifest"]["bytes"])
    value=parse_json(raw)
    require(value["schema"]=="p196-runtime-export-v1"
        and value["toolchain"]==FIXED_RUNTIME["toolchain"],
        "Wrong original runtime manifest")
    require(value["checker_commit"]==FIXED_RUNTIME["checker_source_commit"]
        and value["source_checkout"]["commit"]==FIXED_RUNTIME["checker_source_commit"]
        and value["source_checkout"]["tracked_changes"]==[],
        "Original checker source context differs")
    require(value["lean_sha256"]==current["lean"]["sha256"]
        and value["checker_sha256"]==current["checker"]["sha256"],
        "Original/current executable identities differ")
    entries={item["path"]:item for item in value["files"]}
    require(len(entries)==len(value["files"]),"Duplicate original runtime manifest path")
    selected={"Init":"runtime/toolchain/lib/lean/Init.olean",
        "Std":"runtime/toolchain/lib/lean/Std.olean",
        "libleanshared":"runtime/toolchain/lib/lean/libleanshared.so"}
    for role,path in selected.items():
        item=entries[path]
        require(item["type"]=="file" and item["bytes"]==current[role]["bytes"]
            and item["sha256"]==current[role]["sha256"],
            "Original/current runtime library identity differs")
    return {"original_runtime_manifest":spec["runtime_manifest"],
        "current_runtime":current,"checker_source_commit":value["checker_commit"],
        "historical_stack_limit_established":False,
        "current_stack_limit_bytes":64*1024**2,
        "source_or_object_recompiled":False,"object_replayed":False}

class Root95MemberContext:
    def __init__(self,spec,row,item,runtime_binding,transport):
        self.spec=spec
        self.row=json.loads(json.dumps(row))
        self.item=dict(item)
        self.runtime_binding=runtime_binding
        self.transport=transport
        self.source=(CONTEXT/module_path(MODULE,".lean")).read_bytes()
        self.object_data=(CONTEXT/module_path(MODULE,".olean")).read_bytes()
        exact_pin_bytes(self.source,spec["source_member"])
        exact_pin_bytes(self.object_data,spec["object"])
        self.original_accepted=parse_json(ORIGIN_CACHE.read(
            spec["accepted_module"],spec["accepted_module"]["bytes"]))
        self.original_cohort=parse_json(ORIGIN_CACHE.read(
            spec["cohort_receipt"],spec["cohort_receipt"]["bytes"]))
        self.evidence_directory=str(EVIDENCE.resolve())
        self.binding={"schema":"p196.r94.root95-original-member-binding.v1",
            "status":"ROOT95_ORIGINAL_MEMBERS_VALIDATED",
            "acceptance_kind":ACCEPTANCE_KIND,"provenance_discriminator":PROVENANCE_KIND,
            "module":MODULE,"original_specification":SPECIFICATION_PIN,
            "original":spec["original"],"carrier":spec["carrier"],
            "original_record":spec["accepted_module"],
            "original_record_status":self.original_accepted["status"],
            "original_cohort_receipt":spec["cohort_receipt"],
            "original_cohort_status":self.original_cohort["status"],
            "original_stage_statuses":["PASS","PASS","PASS"],
            "original_record_matched":True,"whole_original_context_retained":True,
            "source":{"bytes":len(self.source),"sha256":sha(self.source),
                "git_blob":git_blob(self.source)},
            "object":{"bytes":len(self.object_data),"sha256":sha(self.object_data),
                "git_blob":git_blob(self.object_data)},
            "direct_imports":list(row["direct_imports"]),
            "runtime_compatibility_verified":True,
            "runtime_compatibility":runtime_binding,
            "trace":None,"canonical_replay_key":None,"trace_restored":False,
            "source_recompiled":False,"object_replayed":False,
            "new_mathematical_acceptance_created":False,
            "new_mathematical_credit":0,"ledger_written":False,
            "original_endpoint_requests":0,"archive_reconstruction":False,
            "proof_native_commands":0}
        record("root95-original-member-binding.json",self.binding)

    def read(self,row,role):
        validate_selected_row(row,self.spec)
        require(same_record(row,self.row),"Current row differs from its prepared binding")
        require(role in ("source","object"),"Only original source/object reads are exposed")
        data=self.source if role=="source" else self.object_data
        pin=self.spec["source_member"] if role=="source" else self.spec["object"]
        exact_pin_bytes(data,pin)
        return data,json.loads(json.dumps(pin))

    def bind(self,row,source,object_data,trace=None,replay_key=None):
        validate_selected_row(row,self.spec)
        require(same_record(row,self.row),"Current row differs from its prepared binding")
        require(trace is None and replay_key is None,"No R94 trace/key is synthesized")
        require(source==self.source and object_data==self.object_data,
            "The bound source/object are not the exact restored originals")
        exact_pin_bytes(source,self.spec["source_member"])
        exact_pin_bytes(object_data,self.spec["object"])
        return json.loads(json.dumps(self.binding))

    def summary(self):
        return {"schema":"p196.r94.root95-original-member-restoration-summary.v1",
            "status":"ONE_PREVIOUSLY_ACCEPTED_ORIGINAL_RESTORED",
            "selected_modules":[MODULE],"source_object_binding":self.binding,
            "transport":self.transport,"evidence_directory":self.evidence_directory,
            "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
            "canonical_replay_ledger_written":False}

def prepare(root,evidence_root,manifest_pin,row,foundation_source,foundation_object,runtime_paths):
    """Future native intake entry; not selected by the unchanged current74 gate."""
    global ROOT,HERE,CONTEXT,EVIDENCE,ORIGIN_CACHE,_PREPARED
    require(_PREPARED is None,"This isolated module is prepared exactly once")
    ROOT=Path(root).resolve(strict=True)
    manifest,selected=current_manifest(ROOT,manifest_pin)
    raw=exact_local_file(ROOT/strict_relative(SPECIFICATION_PIN["path"]),SPECIFICATION_PIN)
    descriptor=parse_json(raw)
    require(descriptor["schema"]=="p196.r94.root95-original-members-specification.v1"
        and descriptor["status"]=="PINNED_ORIGINAL_METADATA_UNSELECTED"
        and descriptor["provenance_discriminator"]==PROVENANCE_KIND,
        "Wrong frozen original specification")
    require(descriptor["selected_modules"]==ADDITIONAL_MODULES
        and len(descriptor["modules"])==1,"Wrong selected original module set")
    require(descriptor["new_original_acquisitions"]==descriptor["new_intake_invocations"]==
        descriptor["new_proof_commands"]==0 and descriptor["whole_archive_reconstruction"] is False,
        "Frozen original custody changed")
    require(descriptor["current74_selected"] is False
        and descriptor["current_198_descriptor_changed"] is False,
        "Historical unselected specification was rewritten")
    spec=descriptor["modules"][0]
    require(spec["expected"]["module"]==MODULE
        and [item["member"] for item in spec["members"]]==MEMBER_NAMES
        and len(MEMBER_NAMES)==19,"Original member selection differs")
    validate_selected_row(row,spec)
    require(type(foundation_source) is bytes and type(foundation_object) is bytes,
        "Exact already-restored Foundation bytes are required")
    require(len(foundation_source)==FOUNDATION_SOURCE["bytes"]
        and sha(foundation_source)==FOUNDATION_SOURCE["sha256"],
        "Current original Foundation source differs")
    require(len(foundation_object)==FOUNDATION_OBJECT["bytes"]
        and sha(foundation_object)==FOUNDATION_OBJECT["sha256"],
        "Current original Foundation object differs")
    require(spec["expected"]["original_direct_dependency_object"]==
        {"module":FOUNDATION,**FOUNDATION_OBJECT},"Original Foundation object binding differs")
    closure,runtime_actual=verify_current_runtime(runtime_paths)
    old={FOUNDATION:{"module":FOUNDATION,
        "source_bytes":len(foundation_source),"source_sha256":sha(foundation_source),
        "object_bytes":len(foundation_object),"object_sha256":sha(foundation_object)}}
    temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    base=Path(evidence_root)
    require(base.is_dir() and not base.is_symlink(),"Missing regular native evidence directory")
    base=base.resolve(strict=True)
    require(base.is_relative_to(temp),"Original-member evidence must remain in RUNNER_TEMP")
    work=Path(tempfile.mkdtemp(prefix="root95-ten-nine-one-",dir=str(base)))
    HERE=work/"inputs";CONTEXT=work/"verified-context";EVIDENCE=work/"evidence"
    for directory in (HERE,CONTEXT,EVIDENCE):
        directory.mkdir()
    ORIGIN_CACHE=NativePinnedGitMembers(ROOT,spec)
    ORIGIN_CACHE.stage()
    runtime_binding=validate_original_runtime_manifest(spec,runtime_actual)
    item=restore_additional_module(spec,closure,old)
    require(set(old)=={FOUNDATION} and item["module"]==MODULE,
        "Unexpected original module restoration")
    require(item["source_bytes"]==spec["expected"]["source"]["bytes"]
        and item["source_sha256"]==spec["expected"]["source"]["sha256"]
        and item["object_bytes"]==spec["expected"]["original_object"]["bytes"]
        and item["object_sha256"]==spec["expected"]["original_object"]["sha256"],
        "Restored source/object summary differs")
    for pin in ORIGIN_CACHE.allowed.values():
        data=ORIGIN_CACHE.read(pin,pin["bytes"])
        put(EVIDENCE/"complete-original-members"/strict_relative(pin["local_file"]),data)
    require(ORIGIN_CACHE.counts["blob_requests"]==22
        and len(ORIGIN_CACHE.path_bindings)==22,
        "Complete exact22 member acquisition was not retained")
    transport=ORIGIN_CACHE.summary()
    record("root95-pinned-git-member-transport.json",transport)
    record("root95-runtime-compatibility.json",runtime_binding)
    record("root95-selected-inputs.json",{"schema":"p196.r94.root95-selected-inputs.v1",
        "current_source_commit":os.environ["GITHUB_SHA"],"manifest":manifest_pin,
        "adapter":selected["adapter"],"specification":SPECIFICATION_PIN,
        "independent_review":selected["independent_review"],
        "acceptance_kind":ACCEPTANCE_KIND,"provenance_discriminator":PROVENANCE_KIND,
        "runtime_files_existed_before_restore":True,
        "all_original_validator_assertions_reused_without_edit":True,
        "five_module_driver_replaced_by_explicit_one_module_entry":True,
        "original_receipts_not_normalized":True,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0})
    _PREPARED=Root95MemberContext(spec,row,item,runtime_binding,transport)
    return _PREPARED

if __name__=="__main__":
    raise SystemExit("Import this unselected adapter through a separately reviewed native Root95 dispatch.")
