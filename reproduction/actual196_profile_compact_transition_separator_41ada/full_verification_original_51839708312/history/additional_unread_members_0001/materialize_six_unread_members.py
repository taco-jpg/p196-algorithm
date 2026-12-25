import hashlib, json, pathlib, zipfile

ROOT = pathlib.Path("/tmp/p196_compact_repair1_original_intake_51834679383")
ARCHIVE = ROOT / "original_artifact.zip"
DEST = ROOT / "previously_unread_recovery_0001"
SELECTIONS = json.loads("[{\"name\":\"execution_context.json\",\"path\":\"workspace/scratch/41adaf5a294f/profile_compact_transition_separator/repair1_verification/execution_context.json\",\"bytes\":34495,\"sha256\":\"15824200fcccb4424674ce1e7a33054e807715c0781169978e9e2d938aab95f1\",\"crc32\":\"ec585f41\",\"original_strict_plan_pin\":{\"sha256\":\"15824200fcccb4424674ce1e7a33054e807715c0781169978e9e2d938aab95f1\",\"bytes\":34495}},{\"name\":\"compile_new_module.py\",\"path\":\"workspace/scratch/41adaf5a294f/profile_compact_transition_separator/repair1_verification/stages/00_ProfileCompactTransitionSeparator/harness/compile_new_module.py\",\"bytes\":8245,\"sha256\":\"2d6623da15d7cbe2aa9ee8cf318e0cbbe0492beb39876669e6f85b284e7c58e5\",\"crc32\":\"9b7d5f21\",\"original_strict_plan_pin\":{\"sha256\":\"2d6623da15d7cbe2aa9ee8cf318e0cbbe0492beb39876669e6f85b284e7c58e5\",\"bytes\":8245}},{\"name\":\"endpoint_plan.json\",\"path\":\"workspace/scratch/41adaf5a294f/profile_compact_transition_separator/repair1_verification/stages/00_ProfileCompactTransitionSeparator/harness/endpoint_plan.json\",\"bytes\":803,\"sha256\":\"80547f27bea039b1d101f258004e2df2f6858bc9d66ade2ff4e40df0e0507dcc\",\"crc32\":\"457a05fd\",\"original_strict_plan_pin\":{\"sha256\":\"80547f27bea039b1d101f258004e2df2f6858bc9d66ade2ff4e40df0e0507dcc\",\"bytes\":803}},{\"name\":\"execution_inputs.json\",\"path\":\"workspace/scratch/41adaf5a294f/profile_compact_transition_separator/repair1_verification/stages/00_ProfileCompactTransitionSeparator/harness/execution_inputs.json\",\"bytes\":462964,\"sha256\":\"17537ad60c86043da7d57e4ddb3dcb4b67bb657444a45cbbe342bc80aebe6cfa\",\"crc32\":\"7638888c\",\"original_strict_plan_pin\":{\"sha256\":\"17537ad60c86043da7d57e4ddb3dcb4b67bb657444a45cbbe342bc80aebe6cfa\",\"bytes\":462964}},{\"name\":\"import_inventory.json\",\"path\":\"workspace/scratch/41adaf5a294f/profile_compact_transition_separator/repair1_verification/stages/00_ProfileCompactTransitionSeparator/harness/import_inventory.json\",\"bytes\":68751,\"sha256\":\"e837cd53875d361edc99241c8883fe34af65525b8ecad83fc81f65e8fe0c3b92\",\"crc32\":\"72e4f028\",\"original_strict_plan_pin\":{\"sha256\":\"e837cd53875d361edc99241c8883fe34af65525b8ecad83fc81f65e8fe0c3b92\",\"bytes\":68751}},{\"name\":\"batch_stage_authorization.json\",\"path\":\"workspace/scratch/41adaf5a294f/profile_compact_transition_separator/repair1_verification/stages/00_ProfileCompactTransitionSeparator/official_gate/batch_stage_authorization.json\",\"bytes\":752,\"sha256\":null,\"crc32\":\"1f9631a2\",\"original_strict_plan_pin\":null}]")
EXPECTED_ARCHIVE_SHA = "29023f3a64540cadb7393aec70d9387738ca7183109fbfbbb33bfb4d344e21ad"
EXPECTED_ARCHIVE_BYTES = 6696560

def require(value, message):
    if not value:
        raise RuntimeError(message)

def dump(path, value):
    with path.open("x", encoding="utf-8") as output:
        json.dump(value, output, indent=2)
        output.write("\n")

DEST.mkdir(exist_ok=False)
prior = json.loads((ROOT / "archive_intake_receipt.json").read_text())
require(prior["status"] == "PASS_EXACT_ORIGINAL_DIAGNOSTIC_CUSTODY_ONLY", "Original verified archive receipt")
require(prior["archive_sha256"] == EXPECTED_ARCHIVE_SHA and prior["archive_bytes"] == EXPECTED_ARCHIVE_BYTES, "Exact original archive identity")
require(ARCHIVE.stat().st_size == EXPECTED_ARCHIVE_BYTES, "Retained archive size")
require(len(SELECTIONS) == 6 and len({x["path"] for x in SELECTIONS}) == 6, "Exactly six authorized unread members")
prior_selected = {x["original_path"] for x in prior["selected"]}
require(not any(x["path"] in prior_selected for x in SELECTIONS), "No completed member body reread")
dump(DEST / "started.json", {"status":"AUTHORIZED_SIX_UNREAD_MEMBER_MATERIALIZATION_STARTING","original_artifact_id":17867569133,"original_run_id":51834679383,"provider_reacquisitions":0,"new_full_inventory_scans":0,"original_stdout_fetches":0,"original_stdout_decodes":0,"proof_calls":0})
rows = []
try:
    with zipfile.ZipFile(ARCHIVE, "r") as archive:
        for index, expected in enumerate(SELECTIONS):
            entry = archive.getinfo(expected["path"])
            require(not entry.is_dir(), "Selected original regular file")
            require(entry.file_size == expected["bytes"], "Original selected member size")
            require(format(entry.CRC, "08x") == expected["crc32"], "Original retained directory CRC")
            payload = archive.read(entry)
            require(len(payload) == expected["bytes"], "Selected body byte count")
            digest = hashlib.sha256(payload).hexdigest()
            if expected["sha256"] is not None:
                require(digest == expected["sha256"], "Original strict-plan member digest")
            path = DEST / (str(index).zfill(2) + "_" + expected["name"])
            with path.open("xb") as output:
                output.write(payload)
            rows.append({"original_path":expected["path"],"local_path":str(path),"bytes":len(payload),"sha256":digest,"prior_strict_plan_sha256":expected["sha256"],"prior_directory_crc32":expected["crc32"]})
    receipt = {"schema":"p196-compact-repair1-six-unread-member-custody-v1","status":"PASS_SIX_PREVIOUSLY_UNREAD_ORIGINAL_MEMBERS","authorization":"Root explicit six-member materialization from the retained verified ZIP","original_artifact_id":17867569133,"original_run_id":51834679383,"original_source_commit":"c3e49d72d80b7e64ad46624290da422532ba4418","archive_sha256":EXPECTED_ARCHIVE_SHA,"archive_bytes":EXPECTED_ARCHIVE_BYTES,"files":rows,"member_body_reads":6,"completed_member_body_rereads":0,"provider_reacquisitions":0,"new_full_inventory_scans":0,"cached_zip_opens_for_selected_name_lookups":1,"cumulative_cached_zip_opens":2,"original_stdout_fetches":0,"original_stdout_decodes":0,"compiler_calls":0,"checker_calls":0,"source_recompiles":0}
    dump(DEST / "receipt.json", receipt)
    print(json.dumps({"status":receipt["status"],"files":rows}))
except BaseException as error:
    dump(DEST / "failure.json", {"status":"STOPPED_NO_AUTOMATIC_RETRY","error_class":type(error).__name__,"message":str(error),"completed_new_member_bodies":rows,"proof_calls":0})
    raise
