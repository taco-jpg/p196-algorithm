#!/usr/bin/env python3
"""Build a detached DATA-review packet; no provider, proof, or Git mutation."""
from pathlib import Path
import base64, binascii, gzip, hashlib, json

P=Path(__file__).resolve().parent
OUT=P/"review_packet"
OUT.mkdir(exist_ok=True)
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),
            "crc32":format(binascii.crc32(b)&0xffffffff,"08x")}
def enc(x):return (json.dumps(x,ensure_ascii=False,indent=2)+"\n").encode()
def write(name,b):
    f=OUT/name;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
    return {"file":name,**pin(b),"mode":"100644"}
def obj(name,x):return write(name,enc(x))
def j(path):return json.loads(path.read_text())

transport={"schema":1,"codec":"gzip bytes carried as canonical base64 split parts; each part has one terminal LF","items":{}}
def pack(label,name,b):
    zipped=gzip.compress(b,compresslevel=9,mtime=0)
    text=base64.b64encode(zipped).decode("ascii");parts=[]
    for i,offset in enumerate(range(0,len(text),131072)):
        parts.append(write("data/"+label+".part"+str(i).zfill(3)+".base64",(text[offset:offset+131072]+"\n").encode()))
    transport["items"][label]={"decoded_file":name,"decoded":pin(b),"compressed":pin(zipped),
        "canonical_base64_characters":len(text),"parts":parts}
    return transport["items"][label]

context_files=[]
for sub in ("authority","git","saved_metadata"):
    context_files.extend(x for x in sorted((P/sub).rglob("*")) if x.is_file())
context_files.extend(P/n for n in ("ORIGINAL_CUSTODY_WHOLE_BINDINGS.json","PREPARATION_HISTORY.json"))
context={"schema":1,"files":{f.relative_to(P).as_posix():f.read_text() for f in context_files}}
context_raw=json.dumps(context,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()
pack("context","ORIGINAL56_CONTEXT.json",context_raw)
report=j(P/"final/INDEPENDENT_DATA_REPORT.json")
assert report["failed"]==0 and report["check_count"]==23835
pack("current_report","INDEPENDENT_DATA_REPORT.json",(P/"final/INDEPENDENT_DATA_REPORT.json").read_bytes())
derived=j(P/"final/INDEPENDENT_DERIVED_EVIDENCE.json")
pack("derived","INDEPENDENT_DERIVED_EVIDENCE.json",(P/"final/INDEPENDENT_DERIVED_EVIDENCE.json").read_bytes())
pack("initial_report","INITIAL_DATA_REPORT.json",(P/"run1/INDEPENDENT_DATA_REPORT.json").read_bytes())
write("VERIFY_ORIGINAL56.py",(P/"VERIFY_ORIGINAL56.py").read_bytes())
for n in ("INITIAL_VERIFY_ORIGINAL56.py","VERIFIER_INITIAL_FREEZE.json","VERIFIER_SELECTOR_CORRECTION.json"):
    write("history/"+n,(P/"history"/n).read_bytes())
write("history/PREPARATION_HISTORY.json",(P/"PREPARATION_HISTORY.json").read_bytes())
write("WHOLE_INPUT_READS.json",(P/"final/WHOLE_INPUT_READS.json").read_bytes())
obj("DATA_TRANSPORT.json",transport)
context_binding=obj("REPRODUCTION_INPUT_BINDINGS.json",{"schema":1,"files":[
    {"file":f.relative_to(P).as_posix(),**pin(f.read_bytes()),"mode":"100644"} for f in context_files],
    "original_custody":j(P/"ORIGINAL_CUSTODY_WHOLE_BINDINGS.json"),
    "original_custody_commit":"b12865accda83f91cac2cdaa06e65a5f2dc1d9c2",
    "original_custody_root":"research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225",
    "all_originals_saved_before_review":True,"provider_original_requests_in_reproduction":0})
types=derived["complete_public_types"]
obj("COMPLETE_PUBLIC_TYPES.json",{"schema":1,"targets":types,"original_binders":17,"original_premises":14,
    "conclusion_implications":5,"initial_LF_preserved":True,"first_successful_only":True})
control=j(P/"authority/active/INDEPENDENT_CONTROL_REVIEW.json")
native=derived["native"]
review={
 "schema":1,
 "status":"PASS_ORIGINAL56_FIRST_ENDPOINT_DATA_REVIEW_FAILED_AGGREGATE_PRESERVED",
 "P196":"UNDECIDED",
 "reviewer":"root/cap_continuation",
 "review_kind":"Independent verification of saved original DATA and recommendation to Root; no native admission issued by reviewer.",
 "original":{"head":"b496fe94715f2c634f7a104bd5d25d176bedacca","run":52036712608,"job":160895761513,"attempt":1,
    "workflow_id":469774693,"branch":"research/f86-fourteen-three-fifteenth-seventeenth-native-20261225",
    "aggregate_status":"failure","actual_native_processes":4,"planned_max_native_processes":6,
    "scope":{"accepted_inputs":56,"new_modules":2,"new_endpoints":2,"native_stages":6},
    "LOG":{"attempts_by_Root":1,"closed":True,"whole":{"bytes":7824228,"sha256":"83bbbf956571d32781377dcd90ac18fa847f911987f42b0e53c39e8089ca60c4","git_blob_sha1":"dd67f9ea0272676d33646f354e34def134641d48"}},
    "ART":{"attempts":0,"artifact_id":17946748129,"metadata_bytes":44206320,"metadata_sha256":"9c6bd02623cda6af0f70fe7885af19f847df2752f48816422cd8a13a77d8169c","complete_original_archive_read":False}},
 "saved_custody":{"repository":"taco-jpg/p196-algorithm","commit":"b12865accda83f91cac2cdaa06e65a5f2dc1d9c2",
    "tree":"d945c14005e487746414995ecfec93bb32f277ee","parent":"ab706c949d031dab9b17451f9e8b9ac842e9f2c3",
    "root":"research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225",
    "packet_tree":"b5c9a3e5f04ef12313bfee6508967cfdacca4660","new_whole_bodies":19,"inherited_saved_metadata_bodies":4,
    "current_packet_blobs":23,"exact_new_additions":19,"all23_current_whole_bytes_bound":True},
 "active_controls":{"head":"b496fe94715f2c634f7a104bd5d25d176bedacca",
    "root":"research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-native-20261225",
    "packet_tree":"e694a9ca9a2a14988834b67282f8b28526b5eadd","whole_git_rows":2813,
    "frozen_candidate":"0068b11efcc18411b5d5deb28f9e1ac8768a1d1e","frozen_packet":"7452cdebd82221de9523ffe6899254ddbc42298c",
    "active_pins_sha256":"8ffba23d90687b311c6ef2f8695b5d63687eb8d4c69250748267dcc45cf12ce7",
    "operative_control_review_sha256":"d3092cf33b20f4ec4c0701c3cd7d4147b1c7c3efeb615836ac97ab86a5a250f5",
    "genuine_current_control_candidate":control["candidate"],"approved_frozen_task":control["approved_frozen_task"],
    "only_two_active_packet_changes":["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"],
    "permitted_finalization_projection_exact":True,"workflow_exact_reviewed_copy":True,
    "code_sha256":control["approved_code_sha256"],"native_body":control["reviewed_control_changes"]["exact_native_body"],
    "original_resource_limits":control["approved_limits"],"current_claim_live_status_not_inferred_by_reviewer":True},
 "projection":{"whole_log_reparsed_independently":True,"frames":254,"file_records":12,"chunk_records":241,"complete_indices":1,
    "complete_members":12,"total_member_bytes":5754105,"every_chunk_canonical_base64_size_offset_sha":True,
    "every_whole_member_size_sha_git_crc":True,"saved_published_original_equality":True,
    "completion":derived["projection"]["completion"],
    "original_mode_qualification":"The original workflow's original_zip_mode field is stat.S_IMODE(external_attr >> 16). All projected members report permissions 420; no full raw external ZIP mode is inferred."},
 "export_manifest":derived["export"],
 "successful_prefix":{"module":types[0]["module"],"endpoint":types[0]["endpoint"],
    "scope":{"new_modules":1,"full_endpoints":1,"actual_successful_stages":3},
    "source":types[0]["source"],"audit":types[0]["audit"],"object":native["first_object"],
    "object_member":"r64-fourteen-three-fifteenth-seventeenth-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.olean",
    "source_review_commit":"c5af71e85a981f36c2637736b7a00b943dac03da",
    "source_review_sha256":"16e54dc2edfd10f5f0531fa659ad4d10304846318772c367cc1633fff4f4c9d8",
    "original_binders":17,"original_premises":14,"conclusion_implications":5,
    "complete_source_type":types[0]["complete_source_type"],"complete_literal_audit_type":types[0]["complete_literal_audit_type"],
    "axioms":["propext","Classical.choice","Quot.sound"],"trace_sha256":None,"canonical_replay_key":None,
    "compiled_object_unchanged_across_replay_audit_and_later_failure":True,
    "recommendation":"Root may admit this exact original first module/endpoint and object in the existing 56-input branch context. This review does not issue that admission."},
 "failed_successor":{"module":types[1]["module"],"endpoint":types[1]["endpoint"],
    "source":types[1]["source"],"audit":types[1]["audit"],"source_review_commit":"ff53e43fd23d9938c9502ffd681e6db540cd6e56",
    "compile_returncode":1,"compile_seconds":30.796466412,"complete_error_log":{"bytes":17560,
    "sha256":"74db00ceba10bc40197573ae2dff05ea8206dcfc0018467013ad807bf83768d4",
    "git_blob_sha1":"492ed0988c1b1f82d460d12be7411d92dc5114a9"},
    "object":None,"official_replay":"not_attempted","imported_audit":"not_attempted",
    "native_acceptance":None,"trace_sha256":None,"canonical_replay_key":None,
    "failed_elaboration_diagnostics_not_promoted":True},
 "actual_stages":native["stages"],
 "accepted_runtime_boundary":{"accepted_inputs":56,"complete_provider_manifest_bound":True,"complete_original_object_snapshot_and_links_joined":True,
    "accepted_inputs_restore_only":True,"source_graph":{"nodes":58,"project_edges":95,"standard_edges":5},
    "runtime_original_records":5145,"runtime_actual_entries":5151,"runtime_regular_files":4672,"hydrator_parent_directories":6,
    "runtime_expected_records_sha256":native["runtime_records_sha256"],
    "before_and_each_actual_stage_and_failure_guards_passed":True,
    "accepted56_objects_freshly_rehashed_by_this_reviewer":False,"runtime_binaries_freshly_read_by_this_reviewer":False,
    "basis":"Complete immutable accepted manifest and runtime inventory, original native guards, genuine source/control joins, and exact saved original receipts.",
    "old_source_compilations":0,"old_replays":0,"canonical_key_updates":0,"version_probes":0,"canonical_activation":False},
 "independent_data_verification":{"check_count":23835,"failed":0,"checker":{"file":"VERIFY_ORIGINAL56.py",**pin((P/"VERIFY_ORIGINAL56.py").read_bytes())},
    "report":transport["items"]["current_report"],"derived_evidence":transport["items"]["derived"],
    "input_context":transport["items"]["context"],"input_bindings":context_binding,
    "original_native_execution_repeated":False,"root_decoder_executed":False},
 "preserved_failures":{"root_original_decoder_stack_error":"The original RegExp.test/decodeB64 stack failure and exact corrected Root decoder remain in the parent custody. This review uses independent chunk-level Python base64 decoding.",
    "reviewer_initial_data":{"checks":23835,"failed":6,"report":transport["items"]["initial_report"],
       "correction_file":"history/VERIFIER_SELECTOR_CORRECTION.json","groups":5,"whole_initial_checker_retained":True,
       "original_or_candidate_changed":False},
    "inspection_only_history":"history/PREPARATION_HISTORY.json"},
 "role_disclosure":{"original_intake_and_custody_author":"Root64",
    "prior_current_source_reviewer":"root/cap_continuation reviewed c5af and ff53.",
    "prior_f1_control_reviewer":"root/cap_continuation reviewed the original f1 candidate at 72428a30.",
    "f2_authority_amendment_author":"root/cap_continuation authored only the separate strict f1-to-f2 authority amendment.",
    "f2_control_reviewer":"Root64 independently reviewed the current 0068 amendment; its exact operative genuine report is bound.",
    "current_review_independence":"Independent saved-original DATA reconstruction and semantic joins; no reliance on Root's decoder result as a substitute for reconstruction."},
 "qualifications":derived["evidence_limits"],
 "native_acceptance":None,"native_acceptance_owner":"Root64","ref_changes":0,
 "provider_original_requests":0,"project_or_native_execution":0,"main_changes":0,
 "global_union_count_claimed":False
}
obj("INDEPENDENT_ORIGINAL_DATA_REVIEW.json",review)
readme="""# Independent actual56 original DATA review

The first ThreeFifteenth endpoint completed compile, official replay and its complete imported audit. The later Seventeenth compile failed; the aggregate remains failed. Root owns admission of the exact successful prefix.

Reproduction uses only saved files:

    python REPRODUCE_ORIGINAL56.py REVIEW_PACKET ORIGINAL_CUSTODY_DIRECTORY OUTPUT_DIRECTORY

The wrapper decodes and hashes every transport part, authenticates all 45 context bodies, reconstructs the initial checker from the current checker and five exact inverses, then executes only the standalone DATA verifier. It compares all three complete outputs byte-for-byte with the published original reports. It never executes a project/controller/helper/native source or requests an original provider.

The original custody directory is the exact 19 new files at b12865accda83f91cac2cdaa06e65a5f2dc1d9c2 / research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225. Four inherited saved metadata bodies are in the encoded context. The whole original LOG and the complete 12 projected files are mandatory, including the 4,708,448-byte original object.

All 23,835 current checks pass. The six initial reviewer-only selector failures, full initial report/checker and five reversible corrections remain preserved. No original evidence or native candidate changed.

Coverage is explicit: 254 console records; 241 complete chunks; 12 full members; a 2,938-entry export manifest; 2,813 actual bootstrap Git identities; 2,807 present bootstrap records; six historical omissions; 56 accepted input snapshots/links; 5,145 pinned runtime records and 5,151 original runtime entries. The mode field records permission bits only. No complete ZIP, unprojected archive member bytes, old accepted object bytes, or runtime binary bytes are claimed freshly read in this review.
"""
write("README.md",readme.encode())
obj("REPRODUCTION_RECIPE.json",{"schema":1,"entrypoint":"REPRODUCE_ORIGINAL56.py",
    "command":"python REPRODUCE_ORIGINAL56.py REVIEW_PACKET ORIGINAL_CUSTODY_DIRECTORY OUTPUT_DIRECTORY",
    "data_checker":"VERIFY_ORIGINAL56.py","transport_manifest":"DATA_TRANSPORT.json",
    "context_whole_bodies":len(context_files),"context_total_bytes":sum(f.stat().st_size for f in context_files),
    "saved_original_custody_commit":"b12865accda83f91cac2cdaa06e65a5f2dc1d9c2",
    "input_body_execution":False,"network":False,"project_execution":False,"native_execution":False})
print(json.dumps({"review_packet":str(OUT),"files":len([x for x in OUT.rglob('*') if x.is_file()]),
    "main":pin((OUT/"INDEPENDENT_ORIGINAL_DATA_REVIEW.json").read_bytes()),
    "context_files":len(context_files),"context_bytes":sum(f.stat().st_size for f in context_files)},indent=2))
