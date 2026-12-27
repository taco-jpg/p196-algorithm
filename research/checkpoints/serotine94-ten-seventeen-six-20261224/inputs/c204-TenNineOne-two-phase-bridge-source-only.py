#!/usr/bin/env python3
"""Unselected two-phase Root95 bridge; source-only until separately reviewed."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, re, subprocess, sys, tempfile

CONFIG=json.loads(r'''{
  "repository": "taco-jpg/p196-algorithm",
  "module": "P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile",
  "foundation": "P196.Foundations.LychrelDigitSums",
  "kind": "ROOT95_ORIGINAL_MEMBERS",
  "discriminator": "root95_members",
  "specification": {
    "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c202-TenNineOne-original-member-specification-UNSELECTED.json",
    "blob": "456de1f1a0cde05843da83cdb7a3f7a8febf0178",
    "bytes": 28670,
    "sha256": "60a4a13cf5446b7c296434eafa46faebb4dc3e137af02e27a23b1a334da7ff25"
  },
  "legacy_descriptor": {
    "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c203-same74-R1-selected-READY.json",
    "blob": "5ac43cf72bdb189d6c82dbeeba4024112839cd91",
    "bytes": 5631446,
    "sha256": "f3eeedd40687276f78d387f0ea4d0e42b1e81837f295ce9d3634a9edb995733f"
  },
  "legacy_modules": 198,
  "legacy_archives": 21,
  "legacy_raw_intakes": 11,
  "legacy_legacy_modules": 166,
  "legacy_raw_modules": 32,
  "protected_functions": [
    {
      "name": "archive_index",
      "bytes": 1674,
      "sha256": "bd0f237ba9dcc8c68383d0db9cd58f468b7b8491f744daf56d8c540259bc5dc8"
    },
    {
      "name": "read_member",
      "bytes": 904,
      "sha256": "1970b30a9f4f250709b45fffef95bc21adf5d04d16c63b0c705862aeef72838f"
    },
    {
      "name": "accepted_report",
      "bytes": 548,
      "sha256": "ed8692c49eff4e02c183016b6996cc8ce81296086d022c671342e0f726e61bf0"
    },
    {
      "name": "original_bytes",
      "bytes": 307,
      "sha256": "4246726e0289ab024fcfc0811c8bd8e53b3510f80a3571cf896f8fbbbe01d27f"
    },
    {
      "name": "original_stage",
      "bytes": 797,
      "sha256": "f01504dc321dde5cb43ce5951568443fb71f987cbf0e89f708926070ad324c9f"
    },
    {
      "name": "check_raw_runtime",
      "bytes": 1153,
      "sha256": "0acb2d899bdeef743bdc115a93cc2d8e5698626f8d7bbed32ef49cefec0aeafd"
    },
    {
      "name": "original_recovery_intake",
      "bytes": 18139,
      "sha256": "d745fce01cefa00d8c4aa63426e0feb159348d8a804b80c6256418541f56d667"
    },
    {
      "name": "original_raw_binding",
      "bytes": 6323,
      "sha256": "9e86bdf66f872455867df22b07941a7a4635677c97caae58cc7e773d7e3472c7"
    },
    {
      "name": "original_cache_context",
      "bytes": 11089,
      "sha256": "a8138c84eb7f3690241730008eec5533b2d0aa2cf5e8cb81afcc66ce51809365"
    },
    {
      "name": "legacy_original_view",
      "bytes": 95173,
      "sha256": "6966f38e40aaad3f562b37fc39802bc200b33b86d67845da6c9607e53733a1e7"
    },
    {
      "name": "restore",
      "bytes": 7599,
      "sha256": "f1e876cf2f44017d00c05cedf7d046d4c25b47a0a235ff2ce9fad6904440bc71"
    },
    {
      "name": "check_dependencies",
      "bytes": 2515,
      "sha256": "74a306413e3c1891f3c3d90c9a8c582d5043d17fb8d5c6d56948903bee561ec2"
    },
    {
      "name": "run",
      "bytes": 1792,
      "sha256": "8b93af554d1cd139b2b72ea6eee1f2d4217e5b169cb96e1c226f7ef9a11eb7dc"
    },
    {
      "name": "runtime",
      "bytes": 491,
      "sha256": "46bbe19370544d93cbc7ddf71bf5db4dac5b2de154734cb3ef945862ad09d10a"
    },
    {
      "name": "official_checker",
      "bytes": 1161,
      "sha256": "40ac042cb12853616333c4f3b174f27579738e1d3bbb3a61778d82ddfd8b4c9c"
    },
    {
      "name": "proof_environment",
      "bytes": 260,
      "sha256": "75e2de9adf1c6ecdb8f568cff170bb14c3571955fd21233983cf378725076f1f"
    },
    {
      "name": "audit_axioms",
      "bytes": 651,
      "sha256": "b53620c15db2d3b1b193895425ac6e36100ee8e00b96b66760361fad4922c915"
    },
    {
      "name": "sha",
      "bytes": 55,
      "sha256": "a8b57be447894f6c5e977a8fd97eb55870b73b5e8e2202552ed7dda44471ae4b"
    },
    {
      "name": "save",
      "bytes": 237,
      "sha256": "52d4dff4907854231d75ed2c9e9fed5c0b0b4827104a5b45b121e650eb7c2afd"
    },
    {
      "name": "relative",
      "bytes": 231,
      "sha256": "ed486c3235106849b7028d2ddc212139b0fadc124c3e0543c433bfe07636f7c3"
    },
    {
      "name": "match",
      "bytes": 380,
      "sha256": "5d8a77e42c8ae75d3a4a760a3ba59410de69fb8651902cfc5642bb637d494610"
    },
    {
      "name": "module_path",
      "bytes": 153,
      "sha256": "60e1ef94025033b4e4cecccb134b8083b3a318fd82e99691305bd684c400f3b4"
    },
    {
      "name": "source_parser",
      "bytes": 326,
      "sha256": "9a286627149436e0fc84151fb31cbf067bffa8090ffeb3e037908cb5547c1e72"
    },
    {
      "name": "active_tree_unchanged",
      "bytes": 719,
      "sha256": "070f86946cfe5811a4bb0ec3850412ca6d127abf412bb4c98f4fa9983e61d1b8"
    }
  ],
  "proof_loop": {
    "bytes": 3310,
    "sha256": "57eb567646f59dfd1fabed3f99ae82c394cfb71ffc4a162b9bd2e1d6e4724e10",
    "complete_source": "    for row in MANIFEST[\"targets\"]:\n        module=row[\"module\"];name=row[\"name\"]\n        source=module_path(SOURCES,module,\".lean\");object_path=module_path(OBJECTS,module,\".olean\")\n        match(source.read_bytes(),row[\"source\"],module+\" new source\")\n        assert not object_path.exists(),\"Target object must be newly compiled in this attempt\"\n        object_path.parent.mkdir(parents=True,exist_ok=True)\n        check_dependencies()\n        run(\"compile-\"+name,[lean,\"-j1\",\"-s65536\",\"-DwarningAsError=true\",\"-DautoImplicit=false\",\"-DElab.async=false\",\n          \"--root=\"+str(SOURCES),\"-o\",str(object_path),str(source)],cwd=SOURCES,environment=environment)\n        match(source.read_bytes(),row[\"source\"],module+\" source after compilation\")\n        assert object_path.is_file() and not object_path.is_symlink()\n        object_pin={\"bytes\":object_path.stat().st_size,\"sha256\":sha(object_path.read_bytes())}\n        check_dependencies()\n        run(\"official-replay-\"+name,[str(executable),module],cwd=SOURCES,environment=environment)\n        match(object_path.read_bytes(),object_pin,module+\" same-object official replay\")\n        check_dependencies()\n        AUDITS.mkdir(parents=True,exist_ok=True)\n        audit_source=AUDITS/(\"Audit_\"+name+\".lean\")\n        shutil.copyfile(ROOT/relative(row[\"audit\"][\"path\"]),audit_source)\n        match(audit_source.read_bytes(),row[\"audit\"],module+\" exact imported audit\")\n        audit_object=AUDITS/(\"Audit_\"+name+\".olean\")\n        log=run(\"imported-type-audit-\"+name,[lean,\"-j1\",\"-s65536\",\"-DwarningAsError=true\",\"-DautoImplicit=false\",\"-DElab.async=false\",\n          \"--root=\"+str(AUDITS),\"-o\",str(audit_object),str(audit_source)],cwd=SOURCES,environment=environment)\n        observed=audit_axioms(log,row[\"endpoints\"])\n        match(source.read_bytes(),row[\"source\"],module+\" source after imported audit\")\n        match(object_path.read_bytes(),object_pin,module+\" same object after imported audit\")\n        check_dependencies()\n        assert sha(executable.read_bytes())==identity[\"executable_sha256\"]\n        receipt_files={}\n        for stage in [\"compile-\",\"official-replay-\",\"imported-type-audit-\"]:\n            for suffix in [\".json\",\".log\"]:\n                path=OUT/(stage+name+suffix)\n                receipt_files[path.name]={\"bytes\":path.stat().st_size,\"sha256\":sha(path.read_bytes())}\n        result={\"status\":\"passed\",\"verification_scope\":\"TARGET_ONLY\",\"module\":module,\n          \"source_commit\":os.environ[\"GITHUB_SHA\"],\"run_id\":os.environ[\"GITHUB_RUN_ID\"],\"attempt\":os.environ[\"GITHUB_RUN_ATTEMPT\"],\n          \"source\":row[\"source\"],\"object\":object_pin,\"endpoints\":row[\"endpoints\"],\"observed_axioms\":observed,\n          \"official_checker\":identity,\"actual_stage_receipts\":receipt_files,\"same_object_preserved\":True,\n          \"imported_audit_source\":row[\"audit\"],\"audit_object\":{\"bytes\":audit_object.stat().st_size,\"sha256\":sha(audit_object.read_bytes())},\n          \"original_dependency_intake_sha256\":sha((OUT/\"selected-dependency-intake.json\").read_bytes()),\n          \"canonical_active_integration\":\"BLOCKED_SEPARATE_GATE_REQUIRED\",\"target_lake_trace\":None,\n          \"canonical_accepted_module_key\":None,\"accepted_dependency_rebuilds\":0,\"accepted_dependency_replays\":0}\n        save(\"acceptance-\"+name+\".json\",result);accepted.append(result)\n"
  },
  "baseline_runner": {
    "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c201-next74-run_gate.py",
    "blob": "15e400f87e6726c1ce68eb0fc1925ab49c24e3ee",
    "bytes": 173581,
    "sha256": "5838254b9d84315e8687a9f3641d99ef4757745ffbe358f6278e347ca519297e"
  },
  "bridge_schema": "p196.r94.root95-isolated-two-phase-bridge.v1",
  "adapter": {
    "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c202-TenNineOne-original-members-adapter-WIP.py",
    "blob": "5db21386ab316b3070be392dd913fe0568dd782e",
    "bytes": 47292,
    "sha256": "04f62f21f78cfdd434a0ab813f34614bc523e5da989754b1b6320132e79c0053"
  },
  "protected_collector": {
    "name": "collect",
    "bytes": 2823,
    "sha256": "80238eb448936e7dd9cdc2480199e304df5993e57b4f5e45aa7a252fdb106b8f"
  }
}''')
REPOSITORY=CONFIG["repository"]
MODULE=CONFIG["module"]
FOUNDATION=CONFIG["foundation"]
KIND=CONFIG["kind"]
DISCRIMINATOR=CONFIG["discriminator"]
MANIFEST_PATH="research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/gate_manifest.json"
BASELINE_DESCRIPTOR_PATH="research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/dependency-carriers.json"
PHASES={"preflight","restore","official_checker","root95_members","verify","collect"}
INSTALLED=None

def require(value,message):
    if not value:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def no_duplicates(items):
    value={}
    for key,item in items:
        require(key not in value,"Duplicate JSON key")
        value[key]=item
    return value

def parse_json(raw):
    return json.loads(raw.decode("utf-8"),object_pairs_hook=no_duplicates)

def encode(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode("utf-8")

def same(a,b):
    return encode(a)==encode(b)

def relative(value):
    require(isinstance(value,str) and value and "\\" not in value,
        "A normalized relative path is required")
    p=PurePosixPath(value)
    require(not p.is_absolute() and str(p)==value
        and all(part not in ("",".","..") for part in p.parts),
        "Path is not a normalized descendant")
    return Path(*p.parts)

def checked_bytes(raw,pin):
    require(type(raw) is bytes and type(pin["bytes"]) is int and pin["bytes"]>=0,
        "Invalid byte binding")
    require(len(raw)==pin["bytes"] and sha(raw)==pin["sha256"],
        "Pinned byte identity differs")
    oid=pin.get("blob",pin.get("git_blob"))
    if oid is not None:
        require(re.fullmatch("[0-9a-f]{40}",oid) is not None and git_blob(raw)==oid,
            "Pinned Git blob differs")
    return raw

def path_under(base,name,must_exist=True):
    base=Path(base).resolve(strict=True)
    result=base/relative(name)
    current=base
    for part in result.relative_to(base).parts:
        current=current/part
        require(not current.is_symlink(),"Symlink in selected evidence/control path")
    if must_exist:
        require(result.is_file(),"Selected regular file is absent: "+str(result))
        require(result.resolve(strict=True).is_relative_to(base),
            "Selected file escapes its root")
    return result

def checked_file(base,pin):
    return checked_bytes(path_under(base,pin["path"]).read_bytes(),pin)

def put_once(path,raw):
    path=Path(path)
    require(not path.is_symlink(),"Refusing a symlink destination")
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        require(path.is_file() and path.read_bytes()==raw,
            "Refusing to replace retained evidence")
    else:
        with path.open("xb") as stream:
            stream.write(raw)
    return {"bytes":len(raw),"sha256":sha(raw)}

def recorded_file(base,name,raw):
    destination=path_under(base,name,must_exist=False)
    return {"path":name,**put_once(destination,raw)}

def identity_fields(pin):
    return {k:pin[k] for k in ("path","blob","bytes","sha256")}

def checked_review(root,pin,subjects,author):
    value=parse_json(checked_file(root,pin))
    require(value["all_checks_pass"] is True and value["findings"]==[],
        "A genuine completed independent review is required")
    require(isinstance(value["reviewer"],str) and value["reviewer"]
        and value["reviewer"].split("/")[-1]!=author,"Review author is not independent")
    for role,subject in subjects.items():
        require(same(value["subjects"][role],subject),"Independent review subject differs")
    return value

def load_bound_module(root,pin,name):
    path=path_under(root,pin["path"])
    checked_bytes(path.read_bytes(),pin)
    spec=importlib.util.spec_from_file_location(name,path)
    require(spec is not None and spec.loader is not None,"Missing Python loader")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def function_source(raw,name):
    text=raw.decode("utf-8")
    matches=list(re.finditer(r"(?m)^def "+re.escape(name)+r"\(",text))
    require(len(matches)==1,"Protected declaration is missing or repeated")
    start=matches[0].start()
    following=re.search(r"(?m)^(?:def |class |if __name__\s*==)",text[matches[0].end():])
    end=len(text) if following is None else matches[0].end()+following.start()
    return text[start:end].encode("utf-8")

class LocalPinnedMembers:
    """Offline original-data assertions; no network method is exposed."""
    def __init__(self,root,spec,inputs,commit_metadata,transport):
        self.root=Path(root).resolve()
        self.commit=spec["carrier"]["commit"]
        self.tree=spec["carrier"]["tree"]
        self.inputs=Path(inputs).resolve(strict=True)
        self.commit_value=commit_metadata
        require(commit_metadata["sha"]==self.commit
            and commit_metadata["tree"]["sha"]==self.tree,
            "Retained actual carrier metadata differs")
        origins=[spec["intake_review"],spec["file_manifest"],spec["transport_receipt"]]+spec["members"]
        self.allowed={(x["commit"],x["path"]):x for x in origins}
        require(len(self.allowed)==22 and len(origins)==22,
            "Offline member set must be exact22")
        require(transport["carrier_commit"]==self.commit
            and transport["carrier_tree"]==self.tree
            and transport["pinned_addresses"]==22
            and transport["requests"]["blob_requests"]==22
            and transport["requests"]["commit_requests"]==1
            and transport["original_endpoint_requests"]==0
            and transport["archive_requests"]==0
            and transport["proof_native_commands"]==0
            and transport["archive_reconstruction"] is False,
            "Retained native transport scope differs")
        bindings={(x["commit"],x["path"]):x["chain"] for x in transport["actual_path_bindings"]}
        reads={(x["commit"],x["path"]):x for x in transport["complete_reads"]}
        require(len(transport["actual_path_bindings"])==len(transport["complete_reads"])==22
            and len(bindings)==len(reads)==22
            and set(bindings)==set(reads)==set(self.allowed),
            "Complete exact22 original paths and read records are required")
        for key,pin in self.allowed.items():
            require(pin["commit"]==self.commit,"Unselected original carrier")
            for field in ("git_blob","bytes","sha256"):
                require(reads[key][field]==pin[field],"Retained read identity differs")
            parent=self.tree
            parts=pin["path"].split("/")
            chain=bindings[key]
            require(len(chain)==len(parts),"Incomplete original path chain")
            for index,(part,item) in enumerate(zip(parts,chain)):
                require(item["parent_tree"]==parent and item["path"]==part,
                    "Original parent/path chain differs")
                if index+1<len(parts):
                    require(item["type"]=="tree" and item["mode"]=="040000",
                        "Original path intermediate differs")
                    parent=item["sha"]
                else:
                    require(item["type"]=="blob" and item["mode"]=="100644"
                        and item["sha"]==pin["git_blob"] and item["size"]==pin["bytes"],
                        "Original path terminal identity differs")
            self.read(pin,pin["bytes"])

    def commit_metadata(self,commit):
        require(commit==self.commit,"Offline lookup outside the selected carrier")
        return self.commit_value

    def read(self,pin,maximum):
        key=(pin["commit"],pin["path"])
        require(key in self.allowed and same(pin,self.allowed[key]),
            "Offline read outside the exact original member set")
        require(type(maximum) is int and 0<=pin["bytes"]<=maximum,
            "Offline member exceeds its caller cap")
        path=path_under(self.inputs,pin["local_file"])
        return checked_bytes(path.read_bytes(),pin)

class Root95Bridge:
    def __init__(self,runner,manifest_pin,phase):
        require(__debug__ and sys.flags.optimize==0,"Assertions must remain enabled")
        require(phase in PHASES,"Unknown isolated bridge phase")
        require(os.environ.get("GITHUB_ACTIONS")=="true"
            and os.environ.get("GITHUB_REPOSITORY")==REPOSITORY,
            "Native repository stage only")
        self.runner=runner
        self.phase=phase
        self.root=Path(runner.ROOT).resolve(strict=True)
        self.out=Path(runner.OUT).resolve(strict=True)
        temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
        require(self.out.is_relative_to(temp) and self.out!=temp,
            "Evidence must remain below RUNNER_TEMP")
        require(manifest_pin["path"]==MANIFEST_PATH
            and manifest_pin["sha256"]==os.environ.get("P196_EXPECTED_MANIFEST_SHA256"),
            "The workflow-pinned actual manifest is required")
        manifest_raw=checked_file(self.root,manifest_pin)
        self.manifest=parse_json(manifest_raw)
        self.manifest_pin=identity_fields(manifest_pin)
        require(same(self.manifest,runner.MANIFEST),"Runner manifest differs")
        head=subprocess.check_output(["git","-C",str(self.root),"rev-parse","HEAD"],
            text=True).strip()
        require(head==os.environ["GITHUB_SHA"],"Current native checkout differs")
        actual_blob=subprocess.check_output(["git","-C",str(self.root),"rev-parse",
            "HEAD:"+MANIFEST_PATH],text=True).strip()
        require(actual_blob==manifest_pin["blob"],"Manifest is not the checked-out Git blob")
        require(self.manifest["verification_scope"]=="TARGET_ONLY"
            and self.manifest["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED",
            "Unexpected proof integration scope")
        self.files={p["path"]:p for p in self.manifest["files"]}
        require(len(self.files)==len(self.manifest["files"]),"Duplicate manifest path")
        entries=self.manifest.get("root95_original_member_restorations")
        require(isinstance(entries,list) and len(entries)==1,
            "An explicit isolated one-module selection is required")
        self.selected=entries[0]
        s=self.selected
        require(s["module"]==MODULE and s["acceptance_kind"]==KIND
            and s["provenance_discriminator"]==DISCRIMINATOR
            and s["restoration_only"] is True
            and s["new_compilations"]==s["new_replays"]==0,
            "Wrong isolated restoration selection")
        require(same(s["adapter"],CONFIG["adapter"])
            and same(s["specification"],CONFIG["specification"])
            and same(s["legacy_descriptor"],CONFIG["legacy_descriptor"]),
            "Only the exact reviewed baseline adapter/specification/198 view is supported")
        required=["adapter","specification","legacy_descriptor","bridge","runner",
            "independent_review","bridge_independent_review"]
        bound={}
        for role in required:
            pin=s[role]
            require(same(self.files.get(pin["path"]),pin),
                "Selected helper/control pin is absent from manifest.files")
            bound[role]=checked_file(self.root,pin)
        require(path_under(self.root,s["bridge"]["path"]).resolve()==Path(__file__).resolve(),
            "Loaded bridge differs from the source-bound selection")
        require(path_under(self.root,s["runner"]["path"]).resolve()
            ==Path(runner.__file__).resolve(),"Loaded runner differs")
        require(all(t["module"]!=MODULE for t in self.manifest["targets"]),
            "The accepted Root95 module must not be a fresh target")
        checked_review(self.root,s["independent_review"],
            {"adapter":s["adapter"],"specification":s["specification"]},"verification_route")
        checked_review(self.root,s["bridge_independent_review"],
            {"bridge":s["bridge"],"adapter":s["adapter"],
             "specification":s["specification"],"legacy_descriptor":s["legacy_descriptor"]},
            "verification_route")
        self.legacy_raw=bound["legacy_descriptor"]
        self.legacy=parse_json(self.legacy_raw)
        require(same(self.legacy,runner.DEPS)
            and path_under(self.root,BASELINE_DESCRIPTOR_PATH).read_bytes()==self.legacy_raw,
            "The unchanged old198 descriptor must remain the actual legacy view")
        self.rows={x["module"]:x for x in self.legacy["modules"]}
        require(len(self.rows)==len(self.legacy["modules"])==198
            and len(self.legacy["archives"])==21
            and len(self.legacy["raw_intakes"])==11 and MODULE not in self.rows,
            "The baseline198 closure differs")
        require(sum(x["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED"
            for x in self.rows.values())==166
            and sum(x["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
            for x in self.rows.values())==32,"Original schema partition differs")
        for expected in CONFIG["protected_functions"]:
            actual=function_source(bound["runner"],expected["name"])
            require(len(actual)==expected["bytes"] and sha(actual)==expected["sha256"],
                "Protected original validator/helper body changed: "+expected["name"])
        loop=CONFIG["proof_loop"]
        require(bound["runner"].count(loop["complete_source"].encode("utf-8"))==1,
            "The complete original native target loop must remain literal")
        collector=CONFIG["protected_collector"]
        collector_source=function_source(bound["runner"],"collect")
        require(len(collector_source)==collector["bytes"]
            and sha(collector_source)==collector["sha256"],
            "The complete original collector must remain literal")
        self.adapter=load_bound_module(self.root,s["adapter"],"p196_root95_original_adapter")
        self.adapter.ROOT=self.root
        checked_manifest,checked_selection=self.adapter.current_manifest(self.root,self.manifest_pin)
        require(same(checked_manifest,self.manifest) and same(checked_selection,s),
            "Adapter runtime/resource/source selection differs")
        self.specification=parse_json(bound["specification"])
        require(self.specification["schema"]=="p196.r94.root95-original-members-specification.v1"
            and self.specification["status"]=="PINNED_ORIGINAL_METADATA_UNSELECTED"
            and self.specification["current74_selected"] is False,
            "Historical immutable specification status was changed")
        require(self.specification["selected_modules"]==[MODULE]
            and len(self.specification["modules"])==1,"Unexpected original specification scope")
        self.spec=self.specification["modules"][0]
        self.row=s["row"]
        self.adapter.validate_selected_row(self.row,self.spec)
        self.original_modules=sorted([*self.rows,MODULE])
        require(s["full_original_modules"]==self.original_modules
            and len(self.original_modules)==199,
            "The full original union must be explicit199")
        require(s["requested_roots"]==sorted(set(self.legacy["requested_roots"])|{MODULE}),
            "The added original root is not explicit")
        require(isinstance(s["retained_original_reason"],str)
            and s["retained_original_reason"].strip(),
            "The accepted original retention reason must be explicit")
        execution=self.manifest["execution"]
        require(execution["accepted_dependency_modules"]==
            execution["selected_dependency_modules"]==199,
            "The actual full original scope must be199")
        require(execution["accepted_dependency_source_rebuilds"]==
            execution["accepted_dependency_kernel_replays"]==0,
            "No accepted source compilation or replay is allowed")
        self.original_check=runner.check_dependencies
        self.required_codes={runner.verify.__code__,runner.collect.__code__}
        self.state_name="root95-original-members/bridge/restoration-state.json"
        self.legacy_name="root95-original-members/bridge/original198-intake.json"
        self.completed=False
        self.preflight_full_imports()
        self.stage_control_evidence()
        self.source_binding={
            "schema":"p196.r94.root95-bridge-source-binding.v1",
            "source_commit":head,"manifest":self.manifest_pin,
            "selection":s,"phase":phase,
            "protected_original_function_count":len(CONFIG["protected_functions"]),
            "literal_native_loop_bytes":3310,
            "adapter_loaded_only_after_bound_sources_and_reviews":True}
        recorded_file(self.out,"root95-original-members/bridge/source-binding-"+phase+".json",
            encode(self.source_binding))

    def preflight_full_imports(self):
        parser=self.runner.source_parser()
        targets=self.manifest["targets"]
        names=[x["module"] for x in targets]
        require(len(names)==len(set(names)) and not set(names)&set(self.original_modules),
            "Fresh and original module sets must be disjoint and unique")
        seen=set(self.original_modules)|{"Lean","Std"}
        roots=set()
        for target in targets:
            module=target["module"]
            for role in ("source","audit"):
                pin=target[role]
                require(same(identity_fields(self.files[pin["path"]]),identity_fields(pin)),
                    "A target source/audit is absent from the current file manifest")
                checked_file(self.root,pin)
            source=checked_file(self.root,target["source"]).decode("utf-8")
            audit=checked_file(self.root,target["audit"]).decode("utf-8")
            imports=parser.imports(source)
            require(imports==target["imports"] and parser.imports(audit)==[module],
                "Actual complete source/audit imports differ from the selection")
            require(set(imports)<=seen,"Actual fresh import order is not topological")
            require(not (self.root/"lean"/Path(*module.split("."))).with_suffix(".lean").exists(),
                "Fresh source must remain outside the canonical Lean tree")
            for text in (source,audit):
                clean=parser.strip(text)
                require(not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),
                    "The unchanged source policy rejected a selected input")
            require(re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$",audit)==target["endpoints"]
                and len(re.findall(r"(?m)^example\b",audit))==len(target["endpoints"]),
                "Complete imported audit endpoint inventory differs")
            roots.update(x for x in imports if x in self.original_modules)
            seen.add(module)
        require(sorted(roots-{MODULE})==self.legacy["fresh_import_roots"],
            "The actual old198 import-root projection differs")
        require(self.selected["fresh_import_roots"]==sorted(roots),
            "The actual Root95 fresh-import relationship must be explicit")
        all_rows={**self.rows,MODULE:self.row}
        visited=set()
        active=set()
        external=set()
        def visit(module):
            require(module in all_rows and module not in active,
                "Original closure is missing a row or contains a cycle")
            if module in visited:
                return
            active.add(module)
            for dependency in all_rows[module]["direct_imports"]:
                if dependency.startswith("P196."):
                    require(dependency not in names,"An original cannot import a fresh target")
                    visit(dependency)
                else:
                    require(dependency.split(".")[0] in {"Init","Lean","Std"},
                        "Unrecognized original toolchain import")
                    external.add(dependency)
            active.remove(module)
            visited.add(module)
        for module in self.selected["requested_roots"]:
            visit(module)
        require(visited==set(self.original_modules),
            "The explicit retained-root union must restore exactly all199 originals")
        self.full_import_preflight={
            "schema":"p196.r94.root95-full-import-closure.v1",
            "original_modules":self.original_modules,
            "original_direct_imports":{m:all_rows[m]["direct_imports"] for m in self.original_modules},
            "fresh_modules":names,"fresh_import_roots":sorted(roots),
            "requested_roots":self.selected["requested_roots"],
            "toolchain_imports":sorted(external),"original_count":199,
            "old_original_count":198,"added_original_modules":[MODULE],
            "source_imports_projected_or_fabricated":False,
            "new_compilations":0,"new_replays":0}
        return self.full_import_preflight

    def stage_control_evidence(self):
        roles=("adapter","specification","legacy_descriptor","bridge","runner",
            "independent_review","bridge_independent_review")
        staged={}
        for role in roles:
            pin=self.selected[role]
            name="root95-original-members/controls/"+pin["path"]
            staged[role]={"selected":pin,
                "current_evidence":recorded_file(self.out,name,checked_file(self.root,pin))}
        staged["manifest"]={"selected":self.manifest_pin,
            "current_evidence":recorded_file(self.out,
                "root95-original-members/controls/"+self.manifest_pin["path"],
                checked_file(self.root,self.manifest_pin))}
        recorded_file(self.out,"root95-original-members/bridge/control-bindings.json",encode(staged))
        recorded_file(self.out,"root95-original-members/bridge/full-import-closure.json",
            encode(self.full_import_preflight))
        return staged

    def legacy_intake(self,intake,raw):
        require(intake["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
            and intake["selected_modules"]==sorted(self.rows)
            and set(intake["module_bindings"])==set(self.rows)
            and intake["requested_roots"]==self.legacy["requested_roots"],
            "The old198 intake is not the exact original restoration")
        require(intake["accepted_dependency_rebuilds"]==intake["accepted_dependency_replays"]==0
            and intake["replay_ledger_written"] is False,
            "The old198 restoration performed an unselected proof action")
        require(intake["toolchain_imports"]==self.full_import_preflight["toolchain_imports"],
            "Adding only the Foundation-importing module cannot alter toolchain imports")
        for module,row in self.rows.items():
            binding=intake["module_bindings"][module]
            require(binding["acceptance_kind"]==row["acceptance_kind"]
                and binding["direct_imports"]==row["direct_imports"]
                and binding["source_recompiled"] is False and binding["object_replayed"] is False,
                "An old original binding changed")
            for role in ("source","object"):
                require(binding[role]["bytes"]==row[role]["bytes"]
                    and binding[role]["sha256"]==row[role]["sha256"],
                    "An old original source/object identity changed")
        require(parse_json(raw)==intake,"The captured whole old198 intake differs")
        return intake

    def no_fresh_acceptance(self):
        require(not any(self.out.glob("acceptance*.json")),
            "The additional original must be restored before any fresh acceptance")
        for target in self.manifest["targets"]:
            path=self.runner.module_path(self.runner.OBJECTS,target["module"],".olean")
            require(not path.exists(),"A fresh target object exists before original restoration")

    def runtime_paths(self):
        system=Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        identity_path=path_under(self.out,"official-checker-identity.json")
        identity=parse_json(identity_path.read_bytes())
        require(identity["source_commit"]==self.adapter.FIXED_RUNTIME["checker_source_commit"]
            and identity["toolchain"]==self.adapter.FIXED_RUNTIME["toolchain"]
            and identity["executable_sha256"]==self.adapter.CHECKER_SHA256,
            "The actual current checker setup identity differs")
        checker=path_under(self.root,"lean/.lake/lean4checker/.lake/build/bin/lean4checker")
        require(checker.stat().st_size==identity["executable_bytes"],
            "Actual checker size differs from its setup record")
        paths={
            "lean":path_under(system,"bin/lean"),
            "checker":checker,
            "libleanshared":path_under(system,"lib/lean/libleanshared.so"),
            "Init":path_under(system,"lib/lean/Init.olean"),
            "Std":path_under(system,"lib/lean/Std.olean"),
            "checker_source_commit":identity["source_commit"]}
        self.adapter.verify_current_runtime(paths)
        return paths

    def foundation_bytes(self):
        source=self.runner.module_path(self.runner.SOURCES,FOUNDATION,".lean")
        obj=self.runner.module_path(self.runner.OBJECTS,FOUNDATION,".olean")
        require(source.is_file() and not source.is_symlink()
            and obj.is_file() and not obj.is_symlink(),
            "The actual original Foundation must already be restored")
        source_bytes=source.read_bytes()
        object_bytes=obj.read_bytes()
        checked_bytes(source_bytes,self.rows[FOUNDATION]["source"])
        checked_bytes(object_bytes,self.rows[FOUNDATION]["object"])
        require(len(source_bytes)==self.adapter.FOUNDATION_SOURCE["bytes"]
            and sha(source_bytes)==self.adapter.FOUNDATION_SOURCE["sha256"]
            and len(object_bytes)==self.adapter.FOUNDATION_OBJECT["bytes"]
            and sha(object_bytes)==self.adapter.FOUNDATION_OBJECT["sha256"],
            "Root95 and current original Foundation identities differ")
        old={FOUNDATION:{"module":FOUNDATION,
            "source_bytes":len(source_bytes),"source_sha256":sha(source_bytes),
            "object_bytes":len(object_bytes),"object_sha256":sha(object_bytes)}}
        return source_bytes,object_bytes,old

    def combined_intake(self,old,state_pin,binding):
        result=parse_json(encode(old))
        require(MODULE not in result["module_bindings"],"Original member already present")
        result["module_bindings"][MODULE]={
            "source":self.spec["source_member"],"object":self.spec["object"],
            "original_trace":None,"direct_imports":[FOUNDATION],
            "original_report_id":None,"original_accepted_key":None,
            "acceptance_kind":KIND,
            "original_raw_receipt":binding,
            "original_compiled_cache_provenance":None,
            "original_schema_binding":binding,
            "source_recompiled":False,"object_replayed":False}
        result["selected_modules"]=self.original_modules
        result["requested_roots"]=self.selected["requested_roots"]
        result["root95_original_member_restoration"]={
            "schema":CONFIG["bridge_schema"],"module":MODULE,
            "provenance_discriminator":DISCRIMINATOR,
            "original198_intake":self.legacy_pin,
            "restoration_state":state_pin,
            "current_binding_is_not_a_synthetic_R94_original_receipt":True,
            "whole_original_PASS_context_preserved":True,
            "new_mathematical_acceptance":False,
            "new_mathematical_credit":0}
        return result

    def restore_after_checker(self):
        require(self.phase=="root95_members" and not self.completed,
            "Root95 preparation has one explicit after-checker stage")
        require(not path_under(self.out,self.state_name,must_exist=False).exists(),
            "An original-member restoration already exists")
        self.no_fresh_acceptance()
        intake_path=path_under(self.out,"selected-dependency-intake.json")
        old_raw=intake_path.read_bytes()
        old=self.original_check()
        self.legacy_intake(old,old_raw)
        paths=self.runtime_paths()
        source_foundation,object_foundation,_old_foundation=self.foundation_bytes()
        self.legacy_pin=recorded_file(self.out,self.legacy_name,old_raw)
        base=path_under(self.out,"root95-original-members/native",must_exist=False)
        base.mkdir(parents=True,exist_ok=True)
        require(base.is_dir() and not base.is_symlink(),"Invalid native member evidence root")
        context=self.adapter.prepare(self.root,base,self.manifest_pin,self.row,
            source_foundation,object_foundation,paths)
        source,source_pin=context.read(self.row,"source")
        obj,object_pin=context.read(self.row,"object")
        require(same(source_pin,self.spec["source_member"])
            and same(object_pin,self.spec["object"]),
            "Restored member addresses differ")
        require(self.runner.source_parser().imports(source.decode("utf-8"))==[FOUNDATION],
            "The exact accepted source imports differ")
        binding=context.bind(self.row,source,obj,None,None)
        for root,suffix,data,pin in (
                (self.runner.SOURCES,".lean",source,source_pin),
                (self.runner.OBJECTS,".olean",obj,object_pin)):
            destination=self.runner.module_path(root,MODULE,suffix)
            name=str(destination.relative_to(root))
            destination=path_under(root,name,must_exist=False)
            require(not destination.exists(),"An accepted module may not replace an existing overlay file")
            put_once(destination,checked_bytes(data,pin))
            destination.chmod(0o444)
        native_cache=self.adapter.ORIGIN_CACHE
        transport=native_cache.summary()
        work=self.adapter.HERE.parent.resolve(strict=True)
        require(work.parent==base.resolve(strict=True)
            and work.name.startswith("root95-ten-nine-one-"),
            "Original member work directory is outside the isolated native stage")
        metadata=native_cache.commit_cache[self.spec["carrier"]["commit"]]
        state_directory="root95-original-members/bridge/"
        metadata_pin=recorded_file(self.out,state_directory+"actual-carrier-commit.json",encode(metadata))
        transport_pin=recorded_file(self.out,state_directory+"actual-member-transport.json",encode(transport))
        summary_pin=recorded_file(self.out,state_directory+"restoration-summary.json",encode(context.summary()))
        binding_pin=recorded_file(self.out,state_directory+"original-member-binding.json",encode(binding))
        state={
            "schema":"p196.r94.root95-two-phase-restoration-state.v1",
            "source_commit":os.environ["GITHUB_SHA"],
            "run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
            "manifest":self.manifest_pin,"selection":self.selected,
            "legacy198_intake":self.legacy_pin,
            "work_directory":str(work.relative_to(self.out)),
            "actual_carrier_metadata":metadata_pin,
            "actual_transport":transport_pin,"summary":summary_pin,"binding":binding_pin,
            "old_original_count":198,"full_original_count":199,
            "all_original_runtime_files_existed_before_prepare":True,
            "unchanged_original198_restore_completed_first":True,
            "new_compilations":0,"new_replays":0,"new_mathematical_credit":0}
        state_pin=recorded_file(self.out,self.state_name,encode(state))
        combined=self.combined_intake(old,state_pin,binding)
        combined_raw=encode(combined)
        require(intake_path.read_bytes()==old_raw,
            "The old198 whole intake changed during isolated restoration")
        descriptor,tmp_name=tempfile.mkstemp(prefix=".root95-combined-intake-",dir=str(self.out))
        temporary=Path(tmp_name)
        try:
            with os.fdopen(descriptor,"wb") as stream:
                stream.write(combined_raw)
                stream.flush()
                os.fsync(stream.fileno())
            require(intake_path.read_bytes()==old_raw,"Concurrent intake replacement is forbidden")
            os.replace(temporary,intake_path)
        finally:
            if temporary.exists():
                temporary.unlink()
        self.completed=True
        verified=self.check_dependencies()
        require(same(verified,combined),"The first full199 postcheck differs")
        receipt={
            "schema":"p196.r94.root95-two-phase-restoration.v1",
            "status":"EXACT_ORIGINAL_ROOT95_MEMBER_RESTORED",
            "module":MODULE,"provenance_discriminator":DISCRIMINATOR,
            "old198_intake":self.legacy_pin,"state":state_pin,
            "combined_intake":{"bytes":len(combined_raw),"sha256":sha(combined_raw)},
            "selected_modules":self.original_modules,
            "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
            "original_endpoint_requests":0,"canonical_replay_ledger_written":False}
        recorded_file(self.out,state_directory+"root95-import-intake.json",encode(receipt))
        return receipt

    def offline_root95_binding(self,reference):
        state_pin=reference["restoration_state"]
        require(state_pin["path"]==self.state_name,"Unexpected restoration state path")
        state=parse_json(checked_file(self.out,state_pin))
        require(state["schema"]=="p196.r94.root95-two-phase-restoration-state.v1"
            and state["source_commit"]==os.environ["GITHUB_SHA"]
            and state["run_id"]==os.environ["GITHUB_RUN_ID"]
            and state["attempt"]==os.environ["GITHUB_RUN_ATTEMPT"]
            and same(state["manifest"],self.manifest_pin)
            and same(state["selection"],self.selected),
            "Restoration state belongs to a different current selection")
        require(state["old_original_count"]==198 and state["full_original_count"]==199
            and state["all_original_runtime_files_existed_before_prepare"] is True
            and state["unchanged_original198_restore_completed_first"] is True
            and state["new_compilations"]==state["new_replays"]==state["new_mathematical_credit"]==0,
            "Restoration order or scope differs")
        self.legacy_pin=state["legacy198_intake"]
        require(self.legacy_pin["path"]==self.legacy_name
            and same(self.legacy_pin,reference["original198_intake"]),
            "Original198 retained intake reference differs")
        old_raw=checked_file(self.out,self.legacy_pin)
        old=self.legacy_intake(parse_json(old_raw),old_raw)
        work_relative=relative(state["work_directory"])
        require(len(work_relative.parts)==3
            and work_relative.parts[:2]==("root95-original-members","native")
            and work_relative.parts[2].startswith("root95-ten-nine-one-"),
            "Original work directory escapes its fixed stage")
        work=path_under(self.out,str(work_relative),must_exist=False)
        require(work.is_dir() and not work.is_symlink(),"Missing original native work directory")
        inputs=work/"inputs"
        context_directory=work/"verified-context"
        evidence_directory=work/"evidence"
        for directory in (inputs,context_directory,evidence_directory):
            require(directory.is_dir() and not directory.is_symlink(),
                "Original work subdirectory is not retained")
        metadata=parse_json(checked_file(self.out,state["actual_carrier_metadata"]))
        transport=parse_json(checked_file(self.out,state["actual_transport"]))
        self.adapter.ROOT=self.root
        self.adapter.HERE=inputs
        self.adapter.CONTEXT=context_directory
        self.adapter.EVIDENCE=evidence_directory
        self.adapter.ORIGIN_CACHE=LocalPinnedMembers(self.root,self.spec,inputs,metadata,transport)
        selected_manifest,selected_entry=self.adapter.current_manifest(self.root,self.manifest_pin)
        require(same(selected_manifest,self.manifest) and same(selected_entry,self.selected),
            "Current manifest changed during an original-data postcheck")
        source_foundation,object_foundation,old_foundation=self.foundation_bytes()
        closure,actual_runtime=self.adapter.verify_current_runtime(self.runtime_paths())
        runtime_binding=self.adapter.validate_original_runtime_manifest(self.spec,actual_runtime)
        # These unchanged original assertions read retained local bytes only.
        # Their writes require identical evidence; no Lean/checker process is invoked.
        item=self.adapter.restore_additional_module(self.spec,closure,old_foundation)
        require(set(old_foundation)=={FOUNDATION}
            and source_foundation and object_foundation and item["module"]==MODULE,
            "Offline original context changed")
        for pin in self.adapter.ORIGIN_CACHE.allowed.values():
            original=self.adapter.ORIGIN_CACHE.read(pin,pin["bytes"])
            retained=path_under(evidence_directory,
                "complete-original-members/"+pin["local_file"]).read_bytes()
            require(retained==original,"A complete original member copy changed")
        context=self.adapter.Root95MemberContext(self.spec,self.row,item,runtime_binding,transport)
        binding=parse_json(checked_file(self.out,state["binding"]))
        summary=parse_json(checked_file(self.out,state["summary"]))
        require(same(context.binding,binding) and same(context.summary(),summary),
            "The reconstructed Root95 binding or whole summary differs")
        source_path=self.runner.module_path(self.runner.SOURCES,MODULE,".lean")
        object_path=self.runner.module_path(self.runner.OBJECTS,MODULE,".olean")
        require(source_path.is_file() and object_path.is_file()
            and not source_path.is_symlink() and not object_path.is_symlink(),
            "Root95 source/object overlay is missing")
        checked_bytes(source_path.read_bytes(),self.spec["source_member"])
        checked_bytes(object_path.read_bytes(),self.spec["object"])
        require(same(context.bind(self.row,source_path.read_bytes(),
            object_path.read_bytes(),None,None),binding),
            "Current original overlay does not match the exact bound members")
        require(binding["schema"]=="p196.r94.root95-original-member-binding.v1"
            and binding["acceptance_kind"]==KIND
            and binding["provenance_discriminator"]==DISCRIMINATOR
            and binding["original_stage_statuses"]==["PASS","PASS","PASS"]
            and binding["new_mathematical_acceptance_created"] is False
            and binding["new_mathematical_credit"]==0
            and binding["proof_native_commands"]==0,
            "Original PASS receipts were normalized or new proof credit was claimed")
        return old,state_pin,binding

    def fresh_boundary_required(self):
        if self.phase in {"verify","collect"} or self.completed:
            return True
        frame=sys._getframe(1)
        try:
            while frame is not None:
                if frame.f_code in self.required_codes:
                    return True
                frame=frame.f_back
        finally:
            del frame
        return False

    def check_dependencies(self):
        require(self.runner.check_dependencies==self.check_dependencies,
            "The strict Root95 boundary wrapper must remain installed")
        intake=self.original_check()
        raw=path_under(self.out,"selected-dependency-intake.json").read_bytes()
        require(parse_json(raw)==intake,"Dependency intake changed across the old checker")
        complete=self.fresh_boundary_required()
        has_root95=MODULE in intake["module_bindings"]
        if not complete and not has_root95:
            require(self.phase in {"restore","official_checker","root95_members"},
                "Old198-only checking is not an authorized current phase")
            require(not path_under(self.out,self.state_name,must_exist=False).exists(),
                "A retained Root95 state cannot be omitted from the combined intake")
            require(not self.runner.module_path(self.runner.SOURCES,MODULE,".lean").exists()
                and not self.runner.module_path(self.runner.OBJECTS,MODULE,".olean").exists(),
                "An unbound Root95 overlay exists")
            self.no_fresh_acceptance()
            return self.legacy_intake(intake,raw)
        require(has_root95 and intake["selected_modules"]==self.original_modules
            and set(intake["module_bindings"])==set(self.original_modules),
            "Every fresh boundary requires the complete exact199 original union")
        reference=intake["root95_original_member_restoration"]
        require(reference["schema"]==CONFIG["bridge_schema"]
            and reference["module"]==MODULE
            and reference["provenance_discriminator"]==DISCRIMINATOR,
            "The isolated original-member dispatch differs")
        old,state_pin,binding=self.offline_root95_binding(reference)
        expected=self.combined_intake(old,state_pin,binding)
        require(same(intake,expected),
            "An old original binding or current combined-intake field changed")
        return intake

def install_boundary_checker(runner,manifest_pin,phase):
    global INSTALLED
    require(INSTALLED is None,"Only one isolated bridge may be installed in a native stage")
    bridge=Root95Bridge(runner,manifest_pin,phase)
    runner.check_dependencies=bridge.check_dependencies
    INSTALLED=bridge
    return bridge

if __name__=="__main__":
    raise SystemExit("Source-only integration helper; a separately reviewed runner must select its stage")

