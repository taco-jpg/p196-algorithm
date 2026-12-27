from pathlib import Path
import argparse, hashlib, json, re

D = Path(__file__).resolve().parent
def js(o):
    return json.dumps(o, ensure_ascii=False, indent=2) + "\n"
def pin(s):
    b = s.encode("utf-8")
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def raw(p):
    return p.read_bytes().decode("utf-8")
checks = []
def require(ok, name):
    if not ok:
        raise AssertionError(name)
    checks.append({"name":name,"passed":True})
def write_exact(p, s):
    b = s.encode("utf-8")
    p.parent.mkdir(parents=True, exist_ok=True)
    if p.exists():
        assert p.read_bytes() == b, ("Refuse to alter an existing different artifact", str(p))
    else:
        p.write_bytes(b)
    assert p.read_bytes() == b, ("Whole local readback",str(p))
def safe_relative(s):
    p=Path(s)
    return not p.is_absolute() and ".." not in p.parts and str(p)==s

EXPECTED = {"fourteen_generic":{"packet":{"bytes":965154,"sha256":"46cc320258a4c0a549a1a656efb12dd7f8a8414107ba7d1b60ad4907a88122c6","git_blob":"3d7186600e6ae485995047638a126bd3e40bf582"},"source":{"bytes":19719,"sha256":"68b0531b76b7d6e481b53ae3e617a278e4b070281d8a6ca54a014f8ff7d12b40","git_blob":"628952e1a57cc8a7ca1e82766e3e496881e459e2"},"audit":{"bytes":5009,"sha256":"705368f184cb64582e0c1ea4e9d2c6330842224d909d5f552dca9ef67495490c","git_blob":"ea6c521853ec013061343dd0525c8fa740f9bfd1"},"endpoints":{"bytes":26904,"sha256":"33ad1ee482346fb09aeb970d422b0d9a60714351b390c79899684ffb55f8348b","git_blob":"04de3647732bed8f94e55963985808969e2bdd96"},"review":{"bytes":62539,"sha256":"9294b32d3068e27a4843cd0e86d46b80cce0308b71bb805b23f50c60f2b7fc4f","git_blob":"1e1abee620c6e30f075912bddb80254434820d89"},"args":29,"checks":169,"findings":18},"fourteen_actual":{"packet":{"bytes":4097335,"sha256":"23431d1d0dae41eae054526404996f32cfc2a03e1e28eac3b27522e5352a1a05","git_blob":"f9108b0092269710f5f3e17202583b92acb0a790"},"source":{"bytes":52556,"sha256":"8a307c03b018fdfcf82f95de95db9bbf803dd806b4f7532d17719928f2a9cabd","git_blob":"9c71f3f5842570b7bdea749d6c2ec7c089dbf104"},"audit":{"bytes":294700,"sha256":"8c311fdd158c46ce22ca0b3069caa1324704336dda5c4479d39447a449ba2383","git_blob":"ffd105df7c7a8b1ee6cae4f89ddd08123ac25c25"},"endpoints":{"bytes":647472,"sha256":"91c9f86094a643a46fb124fd9d801742d1816c27765b812018c7cca7bf971a6e","git_blob":"0913cad61345cbf46844272340586464a2027957"},"review":{"bytes":77488,"sha256":"eba13d56f710f905adda5f7c2d22b39ef9ca3c8051d483d247ce96b4244fd45c","git_blob":"8eff05345ac4bd7459e31030161977afa154d14f"},"args":13,"checks":110,"findings":18},"thirteen_next":{"packet":{"bytes":764810,"sha256":"055de97eebe4a18d8907012fb1787c3d60b133bab5e4b4cf0b062fa97e396025","git_blob":"b95870d428be7349061032d00c6e961626fd3056"},"source":{"bytes":9821,"sha256":"2d5bc5b98a389f5a60ec60e5dd112fe0f561eb646cf645396ae864ad014a4aa9","git_blob":"f0b672baa9eb0a850f49f22287517a2acb813d77"},"audit":{"bytes":4558,"sha256":"26039fa561213fc609bf877f7ca95656b8a9d9c0b56d98e6e551b3822f81d53a","git_blob":"c6dce9e2f449199bcb850c082e9f1bd4bd18e4ce"},"endpoints":{"bytes":10947,"sha256":"33ba647727c2add1dcd99947955b46d8f3e7676892775637e786a1bd1c4f63fd","git_blob":"d2feaa743ac91aaa254d9fb069351983174124a0"},"review":{"bytes":47134,"sha256":"2fdf7a46db8fa71eb162656d8529e2f1a17adc3c9bbdacd6478829643e56718d","git_blob":"2e8579ce959175c4a7ae0d7163cc4053e1ef1649"},"args":29,"checks":204,"findings":18}}
INPUT_PIN = {"bytes":1843434,"sha256":"aeef751a87600c6018013d16879e160a4e21c8a88631d0e72e24bb6f286f7c3e","git_blob":"bbb43c73c8bd16795751e5ad3cb7df5520babf58"}
ROOT_ADMISSION_PIN = {"bytes":505620,"sha256":"ea30eca6e9bb0e736122dd3bec2d4e88df8c5b6f9afc562c63632d3c039e0eee","git_blob":"3354cfb98fc52dcf76cf7aa4b4c4a2810cce625a"}
HELPER_PIN = {"bytes":2961,"sha256":"fb887dbf50da635c939cee6586cb1a2ef9df4c886b078aceb56b863f9daee9bd","git_blob":"bda2c646a9cf623193b9d57a2b29bde4b956f1af"}
COLLECTION_PIN = {"bytes":9859,"sha256":"ba139fcc54f7e0f8fcf0b43549ae1e450e9788f8b42f9da96e5771545cab285d","git_blob":"3d31947aeedadc46dd8b3e299dd32dd8cc139d41"}

ap=argparse.ArgumentParser()
ap.add_argument("--output-root", default=str(D.parent.parent))
args=ap.parse_args()
outroot=Path(args.output_root).resolve()
input_raw=raw(D/"INPUTS.json")
require(pin(input_raw)==INPUT_PIN, "Complete portable input bundle has its fixed exact pin")
I=json.loads(input_raw)
require(I["schema"]=="p196-three-successor-native-adapter-inputs-v1", "Exact adapter input schema")
require([a["id"] for a in I["adapters"]]==list(EXPECTED), "Exactly the requested three distinct adapters")
require(pin(js(I["collection"]))==COLLECTION_PIN, "Collection record preserves exact complete-packet validation")
require(I["collection"]["checks_passed"]==81 and len(I["collection"]["checks"])==81
        and all(x["passed"] is True for x in I["collection"]["checks"]), "All 81 frozen-packet/member collection checks retained")
require(pin(I["root_supplier_admission_text"])==ROOT_ADMISSION_PIN, "Genuine current Root supplier admission bytes")
admission=json.loads(I["root_supplier_admission_text"])
require(admission["status"]=="ADMITTED", "Supplier admission is an actual Root admission")
require(I["root_supplier_admission_commit"]=="725b5f317d1b1c50a87846c07d39d4296ed045f0", "Exact published supplier admission owner")
require(len(admission["modules"])==6, "Six original supplier records preserved without adding target admission")
require(pin(I["flexible_helper_text"])==HELPER_PIN, "Exact existing flexible preparation helper is preserved as data")
for fragment in ["packet['module']", "packet.get('source_path'", "packet.get('audit_path'",
                 "packet['source']['sha256']", "packet['audit']['sha256']", "x['fully_qualified_name']"]:
    require(fragment in I["flexible_helper_text"], "Helper metadata contract retained: "+fragment)
require(not any(a["id"] not in EXPECTED for a in I["adapters"]), "No additional target scope")

output_summary=[]
all_output_pins={}
for a in I["adapters"]:
    aid=a["id"]; X=EXPECTED[aid]
    source=a["source_text"]; audit=a["audit_text"]; metadata_raw=a["original_endpoints_text"]
    meta=json.loads(metadata_raw); review_raw=a["independent_review_text"]; review=json.loads(review_raw)
    old_packet=a["original_packet_header"]
    module=meta["module"]; eps=meta["endpoints"]
    check_start=len(checks)
    def ck(ok,label):
        require(ok,aid+": "+label)
    ck(a["original_packet"]==X["packet"], "Original frozen packet reference is exact")
    ck(pin(source)==X["source"]==old_packet["source"], "Original source copied byte for byte")
    ck(pin(audit)==X["audit"]==old_packet["audit"], "Original complete audit copied byte for byte")
    ck(pin(metadata_raw)==X["endpoints"], "Original entire ENDPOINTS raw bytes retained")
    ck(meta["source"]==X["source"] and meta["audit"]==X["audit"], "Original metadata still binds exact source and audit")
    ck(old_packet["module"]==module, "Original packet and metadata module agree")
    ck(meta["full_endpoint_count"]==1 and len(eps)==1, "Exactly one complete public endpoint")
    ck(old_packet["full_endpoint_count"]==1 and old_packet["endpoint_argument_counts"]==[X["args"]], "Original full-endpoint inventory unchanged")
    ck(pin(review_raw)==X["review"], "Completed independent review is copied exactly")
    ck(review["module"]==module and review["packet"]==X["packet"], "Independent review binds exact frozen target")
    ck(review["source"]==X["source"] and review["audit"]==X["audit"], "Independent review binds exact source and complete audit")
    ck(review["check_count"]==X["checks"] and review["finding_count"]==X["findings"], "Exact completed independent review counts")
    ck(review["full_endpoint_count"]==1 and review["argument_counts"]==[X["args"]], "Independent review covers full target interface")
    ck(review["source_correction_required"] is False, "No independent source correction required")
    ck(review["status"]=="PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY", "Source review is explicitly distinct from native acceptance")
    ck(len(review["full_endpoint_table"])==1, "Independent full endpoint table retained")
    imports=re.findall(r"^import (.+)$",source,re.M)
    ck(imports==meta["imports"], "Every literal import is unchanged")
    e=eps[0]; er=review["full_endpoint_table"][0]
    ck(e["argument_count"]==X["args"] and len(e["argument_names"])==X["args"], "All public argument names and counts preserved")
    ck(e["fully_qualified_name"]==module+"."+e["name"], "Fully qualified endpoint name is exact")
    ck(er["name"]==(e["fully_qualified_name"] if aid=="thirteen_next" else e["name"]) and er["argument_names"]==e["argument_names"], "Independent endpoint name and argument order match")
    ck(er["complete_source_type"]==e["source_type"], "Independent entire source type equals unchanged metadata")
    prefix="theorem "+e["name"]
    ck(source.count(prefix)==1, "One intended public theorem declaration")
    tail=source[source.index(prefix)+len(prefix):]
    boundary=tail.index(" := by")
    ck(tail[:boundary].strip()==e["source_type"].strip(), "Complete literal source type equals actual theorem header")
    ck(e["audit_example"] in audit, "Whole literal audit example remains present")
    ck(e["full_expanded_type"] in e["audit_example"], "Complete expanded type remains inside the literal audit")
    ck(e["fully_qualified_name"]+" "+" ".join(e["argument_names"]) in " ".join(audit.split()), "Literal example calls every public argument in original order")
    ck("#print axioms "+e["fully_qualified_name"] in audit, "Exact endpoint axiom query remains present")
    if aid=="thirteen_next":
        ck(er["complete_expanded_type"]==e["full_expanded_type"], "Independent full expanded type matches")
        ck(er["complete_literal_audit"]==e["audit_example"], "Independent literal audit example matches")
    else:
        ck(er["complete_expanded_audit_type_pin"]==pin(e["full_expanded_type"]), "Independent expanded audit type pin matches")
        wanted=("generic" if aid=="fourteen_generic" else "actual")+"_packet.files.ImportedAudit.lean.txt.content"
        ck(er["complete_audit_input"]==wanted, "Independent complete audit pointer resolves to the exact frozen audit member")
    ck(safe_relative(a["destination"]) and a["destination"].startswith("research_cache/"), "Fresh portable adapter destination stays in project cache")
    dst=outroot/a["destination"]
    reviewref={"report":X["review"],"status":review["status"],"checks":X["checks"],"findings":X["findings"],
               "full_endpoints":1,"argument_counts":[X["args"]],
               "reproduction_manifest":a["review_reproduction_manifest"],"source_correction_required":False}
    current_binding={
        "schema":"p196-successor-native-adapter-current-review-binding-v1",
        "module":module,"status":"INDEPENDENT_SOURCE_REVIEW_COMPLETE_NATIVE_PENDING",
        "frozen_packet":X["packet"],"source":X["source"],"audit":X["audit"],
        "original_endpoints":X["endpoints"],"independent_source_review":reviewref,
        "root_supplier_admission":{"pin":ROOT_ADMISSION_PIN,
          "commit":I["root_supplier_admission_commit"],"publication_receipt":I["root_supplier_admission_publication"]},
        "historical_metadata_status":meta["status"],
        "qualification":"The frozen ENDPOINTS status is historical and remains byte-identical. This separate binding records the completed independent source review. Supplier admission does not admit this new target.",
        "native_execution_by_adapter":0,"provider_original_acquisitions":0,"ref_mutations":0
    }
    reference={"schema":"p196-frozen-successor-source-reference-v1","module":module,
               "packet":X["packet"],"source":X["source"],"audit":X["audit"],
               "endpoints":X["endpoints"],"original_source_path":old_packet["source_path"],
               "original_audit_path":old_packet["audit_path"],"collection_record":COLLECTION_PIN,
               "qualification":"The full original source packet is separately immutable; only the native-input metadata wrapper is new."}
    packet={
        "schema":"p196-native-input-source-packet-adapter-v1","module":module,
        "source_path":"SOURCE.lean.txt","audit_path":"ImportedAudit.lean.txt",
        "source":X["source"],"audit":X["audit"],"endpoints":X["endpoints"],
        "full_endpoint_count":1,"endpoint_argument_counts":[X["args"]],
        "original_packet":X["packet"],"original_source_path":old_packet["source_path"],
        "original_audit_path":old_packet["audit_path"],"independent_source_review":reviewref,
        "current_review_binding_path":"CURRENT_REVIEW_BINDING.json",
        "current_review_binding":pin(js(current_binding)),
        "files":{"source":"SOURCE.lean.txt","audit":"ImportedAudit.lean.txt","endpoints":"ENDPOINTS.json",
                 "review":"INDEPENDENT_SOURCE_REVIEW.json","reference":"FROZEN_PACKET_REFERENCE.json"},
        "status":"METADATA_ADAPTER_ONLY_NATIVE_PENDING",
        "qualification":"Source, complete audit and full original ENDPOINTS raw bytes are unchanged. This file supplies portable relative paths and current independent-review bindings only. Runtime/provider choice, activation, native execution and admission remain with Root."
    }
    ck(safe_relative(packet["source_path"]) and safe_relative(packet["audit_path"]), "Relative input paths have no escape or absolute path")
    ck(packet["endpoint_argument_counts"]==[x["argument_count"] for x in eps], "Adapter counts agree with raw complete metadata")
    ck(packet["source"]==meta["source"] and packet["audit"]==meta["audit"], "Flexible-helper source/audit hash checks will use exact originals")
    files={"SOURCE.lean.txt":source,"ImportedAudit.lean.txt":audit,"ENDPOINTS.json":metadata_raw,
           "SOURCE_PACKET.json":js(packet),"FROZEN_PACKET_REFERENCE.json":js(reference),
           "CURRENT_REVIEW_BINDING.json":js(current_binding),"INDEPENDENT_SOURCE_REVIEW.json":review_raw}
    for n,s in files.items():
        write_exact(dst/n,s)
        ck(raw(dst/n)==s,"Whole written body readback: "+n)
    ck(pin(raw(dst/"ENDPOINTS.json"))==X["endpoints"], "Written raw ENDPOINTS is byte-identical, with no added adapter field")
    fpin={n:pin(s) for n,s in files.items()}
    write_exact(dst/"FILE_PINS.json",js(fpin))
    ck(json.loads(raw(dst/"FILE_PINS.json"))==fpin, "Every portable file pin was read back exactly")
    fpin["FILE_PINS.json"]=pin(js(fpin))
    for n,p in fpin.items():
        all_output_pins[a["destination"]+"/"+n]=p
    output_summary.append({"id":aid,"destination":a["destination"],"module":module,
        "source_packet":pin(js(packet)),"source":X["source"],"audit":X["audit"],"endpoints":X["endpoints"],
        "independent_review":reviewref,"full_endpoints":1,"argument_counts":[X["args"]],
        "checks_passed":len(checks)-check_start,"file_pins":fpin})

# A separate historical-status overlay preserves the two actual original result records.
# Reading these existing texts is not a native execution or a new provider acquisition.
S=I["seventeen_status_inputs"]
r1=json.loads(S["r1_result"]);r2=json.loads(S["r2_result"])
require(pin(S["r1_result"])=={"bytes":2095,"sha256":"5aa60cd9dcb0332035894a6e3f7293bcc8602db6e36f99bfb4a8f4b9fe66b26d","git_blob":"a82ec760a7992d4e01d9df770efcda741f5f29af"}, "Actual R1 failed original result is immutable")
require(pin(S["r1_log"])["sha256"]==r1["stages"][0]["log_sha256"], "Actual R1 failure log matches its stage receipt")
require(r1["status"]=="FAILED" and r1["native_processes"]==1 and r1["acceptance_credit"]==0, "R1 is explicitly failed, never verified")
require(len(r1["stages"])==1 and r1["stages"][0]["stage"]=="compile" and r1["stages"][0]["exit_code"]==1, "R1 failed before replay or audit")
require(pin(S["r2_result"])=={"bytes":5028,"sha256":"db9a7ace167453e8016e50e393bf26a1cf5af8e01a2d4cde842c46edbe36192f","git_blob":"b6131dbe176c6315b9c5106d6fbf31041f222746"}, "Actual R2 third-attempt original result is immutable")
require(pin(S["r2_source"])=={"bytes":3826,"sha256":"e7f733bedf84a02c3ef6019e68cacbefe32725c178e033a5f7b4047a52b73f09","git_blob":"77ce3676fef5a094c6fa7a56eedf967ff6a46fec"}, "Exact successful R2 source is distinct from failed R1")
require(r2["source_sha256"]==pin(S["r2_source"])["sha256"], "R2 original result binds its actual source")
require(r2["native_processes"]==3 and [x["stage"] for x in r2["stages"]]==["compile","replay","audit"], "R2 records all three original stages")
require(all(x["exit_code"]==0 and x["status"]=="PASS" for x in r2["stages"]), "R2 original stages all actually passed")
require(len({x["object_sha256"] for x in r2["stages"]})==1, "R2 original records preserve the same object hash")
require(r2["acceptance_credit"]==0 and r2["status"]=="PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION", "Recorded native success is not rewritten as a new admission")
require(r1["audit_sha256"]==r2["audit_sha256"], "R1 and R2 retained the same full audit")
status={
 "schema":"p196-growing-seventeen-zero-recorded-status-correction-v1",
 "module":r2["module"],
 "r1":{"source":{"bytes":3782,"sha256":r1["source_sha256"],"git_blob":"23d306fc6d8c8c73713a3662b97b58a56eeba0a0"},
       "original_result":pin(S["r1_result"]),"compile_log":pin(S["r1_log"]),"source_owner":r1["source_commit"],
       "activation":r1["activation_blob"],"status":"FAILED_ORIGINAL_ATTEMPT2","native_processes":1,
       "replay_or_audit_ran":False,"acceptance_credit":0},
 "r2":{"source":pin(S["r2_source"]),"original_result":pin(S["r2_result"]),"source_owner":r2["source_commit"],
       "activation":r2["activation_blob"],"status_as_recorded":r2["status"],"native_processes":3,
       "stage_exit_codes":[x["exit_code"] for x in r2["stages"]],"object_sha256":r2["stages"][0]["object_sha256"],
       "acceptance_credit_as_recorded":0},
 "qualification":"R1 author data checks did not establish native correctness; its actual attempt2 failed. The separate R2 explicit index-equality repair passed all three original stages at attempt3. These existing original records are copied without modification; a later Root admission, if any, is separate. This adapter task performs no native work or provider intake.",
 "native_execution_by_this_task":0,"provider_original_acquisitions":0,"ref_mutations":0
}
common={"FROZEN_COLLECTION_CHECKS.json":js(I["collection"]),
        "ROOT_SUPPLIER_ADMISSION.json":I["root_supplier_admission_text"],
        "prepare_leaf_original_flexible_paths.py.txt":I["flexible_helper_text"],
        "GROWING_SEVENTEEN_ZERO_STATUS.json":js(status),
        "history/growing_seventeen_zero/R1_RESULT.json":S["r1_result"],
        "history/growing_seventeen_zero/R1_compile.log":S["r1_log"],
        "history/growing_seventeen_zero/R2_RESULT.json":S["r2_result"],
        "history/growing_seventeen_zero/R2_SOURCE.lean.txt":S["r2_source"]}
for n,s in common.items():
    write_exact(D/n,s)
    require(raw(D/n)==s,"Common provenance whole readback: "+n)
report={"schema":"p196-three-successor-native-adapter-data-review-v1","status":"PASS",
        "checks_passed":len(checks),"checks":checks,"adapters":output_summary,
        "source_changed":False,"audit_changed":False,"raw_endpoints_changed":False,
        "metadata_adapters_only":True,"native":0,"provider_original_acquisitions":0,"ref_mutations":0,
        "growing_seventeen_zero_status":pin(js(status))}
write_exact(D/"ADAPTER_CHECKS.json",js(report))
common["ADAPTER_CHECKS.json"]=js(report)
commonpins={n:pin(s) for n,s in common.items()}
commonpins["INPUTS.json"]=pin(input_raw)
commonpins["build_adapters.py"]=pin(raw(Path(__file__)))
repro={"schema":"p196-three-successor-native-adapter-reproduction-v1","status":"PASS",
       "command":"python3 build_adapters.py","inputs":INPUT_PIN,"builder":commonpins["build_adapters.py"],
       "checks_passed":len(checks),"adapters":output_summary,"common_files":commonpins,
       "all_portable_files":all_output_pins,
       "qualification":"Deterministic DATA-only construction and full local byte readbacks. The existing flexible native preparation helper is inspected as data and is not executed. No accepted object bodies, runtime or provider originals are read.",
       "native":0,"provider_original_acquisitions":0,"ref_mutations":0}
write_exact(D/"REPRODUCTION.json",js(repro))
print(js({"status":"PASS","checks":len(checks),"adapters":output_summary,
          "report":pin(js(report)),"reproduction":pin(js(repro))}))

