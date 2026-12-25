import sys,json,pathlib,hashlib,zipfile
p=json.load(sys.stdin);root=pathlib.Path("/workspace/scratch/ffba608bf883/p196-runtime");pins=root/"root-pins34";out=root/"accepted488-preparation"
sha=lambda raw:hashlib.sha256(raw).hexdigest()
source=json.loads((pins/"source_attachment_binding.json").read_bytes())
controller=json.loads((pins/"controller_publication_binding.json").read_bytes())
expected={}
for r in source["actual_tree_file_readbacks"]:
    expected["published_sources/"+r["relative_path"]]={"bytes":r["bytes"],"sha256":r["sha256"]}
for r in controller["all_file_bindings"]:
    path=r["path"];name="published_controls/workflow.yml.txt" if path==controller["workflow_path"] else "published_controls/"+path.removeprefix(controller["controller_prefix"]+"/")
    assert path==controller["workflow_path"] or path.startswith(controller["controller_prefix"]+"/")
    expected[name]={"bytes":r["utf8_bytes"],"sha256":r["sha256"]}
archive=root/"original34/P196_Completion34_Original_51794174954.zip"
with zipfile.ZipFile(archive) as z:
    raw=z.read("published_controls/intake_publication_binding.json")
assert len(raw)==764921 and sha(raw)=="d77e2d3b8c36ab1daa645e141a6e4d723bbb6a4d668673bfb44fc3fed838f83b"
assert expected["published_controls/intake_publication_binding.json"]=={"bytes":len(raw),"sha256":sha(raw)}
prior=json.loads(raw);assert prior["file_count"]==894 and prior["commit"]=="3b119c690b6470094ff5f678a76012abd8a295bb"
for r in prior["files"]:expected["published_intake/"+r["relative_path"]]={"bytes":r["bytes"],"sha256":r["sha256"]}
assert len(expected)==1387
custody=json.loads((root/"original34/library_custody_receipt.json").read_text())
recorded={name:pin["sha256"] for name,pin in p["receipts"].items()}
recorded.update({"plan.json":p["plan_sha256"],"accepted486.json":p["accepted_manifest_sha256"],"trusted_build.py":p["trusted_build_sha256"]})
inputs={
"schema":"p196-accepted488-original34-metadata-recovery-inputs/v1","status":"EXACT_LOCAL_READER_INPUTS_AWAITING_ROOT_REVIEW",
"repository":"taco-jpg/p196-algorithm","original_run":51794174954,"original_job":160122233004,"original_head":"7dbb458041370d69ac7d9c9b98fcb3d6021eb12a",
"artifact":{"id":17852346797,"bytes":496036075,"sha256":"7c2ef9d240a5281231fe24d728afd8b1201cf504439ef26fc1255508297ec599"},
"accepted486_core_sha256":"90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee","accepted488_core_sha256":"910d97066c6dcccb92f58b4fb3bcd524320f50a17dff3e123452d26ff948e42c",
"original_gate_sha256":p["gate_sha256"],
"expected_counts":{"blocked":21,"endpoint_audits":6,"failed":4,"passed":2,"prior_accepted_pairs":486,"prior_history_members":5439,"published_controls":28,"published_intake":894,"published_sources":465,"requested_endpoint_audits":57,"stdout_receipts":11,"targets":27,"zip_members":8756},
"expected_published_files":expected,"original_receipt_pins":{n:{"bytes":r["bytes"],"sha256":r["sha256"]} for n,r in p["receipts"].items()},"recorded_member_hashes":recorded,
"exact_root_members":["plan.json","accepted486.json","intake.json","prepare_status.json","reuse_prepare_status.json","static_review_validation.json","static_review_validation.log","trusted_build.py"],
"original_terminal_commit":"6bb44cfdafdd2ad03e2ed4bf69ad0f4508774e08","original_terminal_tree":"842179eb026d662200d775e807035e1f4d4d3ae5",
"root_original_review_blob":"b6f11da9f38581b529099a6ac8a07b69e4d238c3","root_original_review_sha256":"aa53a7e67afe871cad5a067cf2df66437831e0709fca8d298eedd344cc0f96b0",
"root_exact488_core_blob":"db3ac44aa9317338a565c95b35d619107adaabf8",
"source_publication":{"commit":source["commit"],"tree":source["tree"],"prefix":source["prefix"],"subtree":source["subtree"]},
"controller_publication":{"commit":controller["commit"],"tree":controller["tree"],"prefix":controller["controller_prefix"],"subtree":controller["controller_subtree"]},
"prior_custody":{"original_transfer_calls":1,"backing_file_id":"file_0000000045dc91f591e83619d97902f7","local_zip_full_sha256_verified":True,"library_file_id":custody["library_file_id"],"library_create_calls":1},
"recovery_reason":"Read the authenticated existing local original34 archive after native restoration. No new GitHub transfer or hosted workflow. The predecessor reader is retained with cohort identifiers, local-context label and the reviewed164MiB aggregate text bound only.",
"counts_origin":"Actual original central directory; no speculative counts.",
"prior_intake_binding_preparation_read":{"member":"published_controls/intake_publication_binding.json","bytes":len(raw),"sha256":sha(raw),"CRC_checked":True,"separate_from_main_reader_budget":True},
"reader_report_scope":"original_library_saved=false and original_backing_file_reused_or_replaced=false describe transfers/saves performed by the reader itself; the pre-existing successful custody record is separate.",
"compiler_calls":0,"checker_calls":0,"intake_calls":0,"accepted_rows_calls":0,"numeric_queries":0,"new_original_proof_execution":False,"accepted_count_changed":False}
path=out/"inputs.json";assert not path.exists();payload=(json.dumps(inputs,sort_keys=True,indent=2)+"\n").encode();path.write_bytes(payload)
(out/"original_receipt_pins.json").write_text(json.dumps(p["receipts"],sort_keys=True,indent=2)+"\n")
print(json.dumps({"path":str(path),"bytes":len(payload),"sha256":sha(payload),"publication_pins":len(expected),"receipt_pins":len(p["receipts"]),"recorded_pins":len(recorded),"original_archive_transfer_calls_this_preparation":0,"object_reads":0}))

