"""Project exactly four prior suppliers and newly admitted FirstExit; data only."""
import hashlib
import json

FOUNDATION="P196.Foundations.LychrelDigitSums"
INLET="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore"
FOUR="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet"
SEVEN="P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn"
FIRST="P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit"
OLD=[FOUNDATION,INLET,FOUR,SEVEN,FIRST]
PRIOR_SPEC_PIN={"bytes":30822,"sha256":"df839b288394fc01cb4ca82812ab3c261a1f14dd9cc94a413b9c7dca42366885","git_blob":"d675305b4c81c23eddb3f504aa1c31d74b2059ba"}

def require(ok,message):
    if not ok: raise ValueError(message)

def pin(raw):
    require(isinstance(raw,bytes),"Actual bytes required")
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def shape(value):
    return {k:value[k] for k in ("bytes","sha256","git_blob")}

def required_files(spec):
    return set(spec["evidence"])

def first_identity(descriptor):
    return {"status":"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256":descriptor["source"]["sha256"],
            "object_sha256":descriptor["object"]["sha256"],
            "acceptance_source_commit":"799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
            "acceptance_workflow_run":"51990563882",
            "acceptance_result_sha256":descriptor["result"]["sha256"],
            "acceptance_audit_sha256":descriptor["audit"]["sha256"],
            "root_acceptance_sha256":descriptor["root_admission"]["sha256"],
            "original_batch_index":0,"original_batch_module_count":3,
            "original_batch_full_endpoint_count":4,"original_accepted_prefix_count":0,
            "dependency_compilations":0,"dependency_replays":0}

def validate_contexts(spec,payload,engine,base_adapter,e17_adapter,prior_adapter,first_adapter):
    require(engine.NATIVE_PROCESSES==0,"No native process may precede data validation")
    require(spec["schema"]=="p196-six-boundary-five-accepted-imports-v1"
            and spec["status"]=="FIVE_GENUINE_ROOT_ACCEPTED_IMPORTS_COPY_ONLY"
            and spec["semantic_order"]==OLD
            and list(spec["materials"])==list(spec["dependencies"])==OLD,
            "Exact four prior suppliers plus admitted FirstExit required")
    require(set(payload)==required_files(spec),"Exact complete original context evidence required")
    for path,descriptor in spec["evidence"].items():
        require(pin(payload[path])==shape(descriptor),"Immutable original evidence differs: "+path)
    prior_raw=payload["PRIOR_ACCEPTED_IMPORTS.json"]
    require(pin(prior_raw)==PRIOR_SPEC_PIN,"Actual prior five-import input differs")
    prior_spec=json.loads(prior_raw)
    prior=prior_adapter.validate_contexts(prior_spec,
        {path:payload[path] for path in prior_adapter.required_files(prior_spec)},
        engine,base_adapter,e17_adapter)
    first=first_adapter.validate_context(payload["FIRST_EXIT_ORIGINAL_CONTEXT.json"],
        prior_spec,prior,engine.parse_axioms,engine.NATIVE_PROCESSES)
    for key in ("runtime","toolchain","checker_commit"):
        require(spec[key]==prior_spec[key],"Accepted "+key+" differs")
    for name in OLD[:-1]:
        require(spec["dependencies"][name]==prior_spec["dependencies"][name]
                and spec["materials"][name]==prior_spec["materials"][name],
                "Prior actual source/object projection differs: "+name)
    descriptor=first["accepted_import"];identity=first_identity(descriptor)
    material={".lean":dict(descriptor["source_material"],encoding="raw"),
              ".olean":dict(descriptor["object_material"],encoding="raw")}
    require(spec["dependencies"][FIRST]==identity
            and spec["materials"][FIRST]=={"module":FIRST,"identity":identity,"material":material},
            "Exact newly admitted FirstExit material required")
    expected_validation=list(dict.fromkeys(prior_spec["validation_only_modules"]+
        [prior_adapter.E17]+first_adapter.ORDER[1:]))
    require(spec["validation_only_modules"]==expected_validation
            and not set(expected_validation)&set(OLD),
            "Historical E17/other terminal targets cannot become semantic imports")
    require(spec["scope"]=={"semantic_old_count":5,"copied_file_count":11,
                            "current_native_processes":0,"dependency_compilations":0,
                            "dependency_replays":0}
            and sum(len(x["material"]) for x in spec["materials"].values())==11,
            "Exactly five source/object pairs and Foundation trace only")
    require(engine.NATIVE_PROCESSES==0,"Data validation executed native")
    return {"schema":"p196-six-boundary-five-accepted-context-validation-v1",
            "status":"EXACT_FIVE_ACCEPTED_IMPORT_CONTEXTS_VALIDATED_NO_NATIVE",
            "semantic_old_modules":OLD,"validation_only_modules":expected_validation,
            "prior_original_context":prior,"first_exit_original_context":first,
            "dependencies":spec["dependencies"],"material":spec["materials"],
            "native_processes":0,"dependency_compilations":0,"dependency_replays":0,
            "provider_original_requests":0}

def make_copy_receipt(spec,validation,materials):
    require(validation["status"]=="EXACT_FIVE_ACCEPTED_IMPORT_CONTEXTS_VALIDATED_NO_NATIVE"
            and list(materials)==OLD and validation["dependencies"]==spec["dependencies"],
            "Complete original context validation required before copying")
    entries=[]
    for name in OLD:
        expected=spec["materials"][name]["material"]
        require(set(materials[name])==set(expected),"Exact old material suffixes required")
        for suffix,descriptor in expected.items():
            actual=pin(materials[name][suffix])
            require(actual==shape(descriptor),"Actual accepted bytes differ: "+name+suffix)
            entries.append({"module":name,"suffix":suffix,**actual})
    require(len(entries)==11,"Exactly eleven old copied files required")
    return {"schema":"p196-six-boundary-five-accepted-copy-receipt-v1",
            "status":"EXACT_FIVE_ACCEPTED_SOURCE_OBJECT_IMPORTS_COPIED_NO_NATIVE",
            "semantic_old_modules":OLD,"copied_file_count":11,"files":entries,
            "suffix_root_admission":validation["prior_original_context"]["suffix_context"]["root_admission"],
            "first_exit_root_admission":validation["first_exit_original_context"]["root_admission"],
            "native_processes":0,"dependency_compilations":0,"dependency_replays":0,
            "provider_original_requests":0}

