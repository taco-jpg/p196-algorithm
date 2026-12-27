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
        and value["reviewer"]!=author,"Review author is not independent")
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
            and transport["original_endpoint_requests"]==0
            and transport["archive_requests"]==0,
            "Retained native transport scope differs")
        bindings={(x["commit"],x["path"]):x["chain"] for x in transport["actual_path_bindings"]}
        reads={(x["commit"],x["path"]):x for x in transport["complete_reads"]}
        require(len(bindings)==len(reads)==22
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
        raise NotImplementedError("Unselected WIP: full199 import/closure integration remains pending")

    def stage_control_evidence(self):
        raise NotImplementedError("Unselected WIP: selected-control evidence staging remains pending")

    def restore_after_checker(self):
        raise NotImplementedError("Unselected WIP: two-phase restoration and exact combined intake remain pending")

    def check_dependencies(self):
        raise NotImplementedError("Unselected WIP: strict offline postcheck dispatch remains pending")

if __name__=="__main__":
    raise SystemExit("SOURCE_ONLY_INCOMPLETE_WIP: no native entry is selected")
