#!/usr/bin/env python3
"""Seal exact local review artifacts. Never import or execute subject code."""
import ast
import hashlib
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
AUTHOR = BASE / "native636"
OUT = Path(__file__).resolve().parent

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}

def write(name, value):
    p = OUT / name
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(value,indent=2)+"\n")

def adopt(relative, destination):
    data = (AUTHOR / relative).read_bytes()
    p = OUT / destination
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(data)
    assert p.read_bytes() == data
    return {"author_path":relative,"peer_path":destination,**pin(data)}

validation = json.loads((OUT/"independent_validation.json").read_text())
assert validation["status"] == "PASS" and validation["check_count"] == validation["passed"] == 6402
author_map = (AUTHOR/"COMPLETE_AUTHOR_MAP.json").read_bytes()
assert pin(author_map)["sha256"] == "2b25ddf2ebe7f38820607d001da38373a616105f883adfb617f0738d6ed1fefd"
binding = json.loads((AUTHOR/"AUTHOR_BINDING.json").read_text())
adopted = []
for rel in [
    "provider/copy_original635_selected317.py","provider/copy635_spec.json",
    "controls/run_new_targets.py","controls/restore_runtime36.py","controls/workflow.template.yml.txt",
    "controls/target_plan.json","controls/controls_manifest.json","controls/runtime_provider_metadata.json",
    "controls/action_pins.json","controls/provider_inputs/original635.json","controls/root_authority/ROOT_SCOPE.json",
    "preparation/execution_delta.json","preparation/subject_pins.json",
    "preparation/actual_base_publication_authentication.json",
    "preparation/baseline/provider/copy_original634_selected313.py",
    "preparation/baseline/controls/run_new_targets.py","preparation/baseline/controls/restore_runtime36.py",
    "preparation/baseline/controls/workflow.template.yml.txt",
    "controls/adopted_peers/native635_cap_full_review.json","controls/adopted_peers/native635_cap_binding.json",
    "controls/adopted_peers/native635_root_actual_gate.json","controls/adopted_peers/target_01_repair_tail53.json",
    "controls/adopted_peers/target_01_prior_cap366.json","controls/adopted_peers/target_01_repair_tail_binding.json",
    "preparation/history/provider_draft_a4155/correction.json",
    "preparation/history/provider_draft_a4155/copy_original635_selected317.py.txt",
    "preparation/history/data_validator_qualification/correction.json",
]:
    adopted.append(adopt(rel,"inputs/"+rel))
write("input_identity_index.json",{"schema":"p196-native636-cap-read-input-index/v1","author_map":pin(author_map),"full_copied_texts":adopted,"all_other_full_inputs":validation["read_inputs"],"reused_complete_bank":"Exact116-file sealed author map; unchanged banks are resolved by full identity."})

provider_findings = {
    "require":"Literal fail-closed assertion helper, adopted from the complete executed635 review.",
    "sha":"Literal byte SHA256 helper, adopted at exact identity.",
    "encoded":"Literal deterministic UTF-8 JSON serialization including final LF.",
    "file_sha":"Literal bounded-block file digest routine.",
    "canonical_local":"Literal canonical absolute local path and no-symlink-ancestry enforcement.",
    "member_name":"Literal canonical POSIX archive-name validation; traversal, absolute and noncanonical names fail.",
    "read_pinned_json":"Literal whole-byte hash-before-JSON-load path.",
    "safe_error":"Literal bounded error formatting and known-token redaction.",
    "verify_inputs":"Authenticates the entire pinned bank, accepted652/four original prefix results, prior313 payloads, all317 tuples/imports/suffixes, runtime and executed layouts before reading a token.",
    "copy_selected_member":"Exact regular selected members only. Body-open and streamed-byte counters update before writes. Only the exact runtime gets the560416578-byte exception. Exclusive destinations, size/hash checks, chmod0444 and rehash; consumers separately stat-check actual mode.",
    "copy635":"One pinned download, whole ZIP size/hash, all-entry path/type/encryption/expanded-size checks, unique635 suffixes with one prefix, then selected copies. Ordinary failure retains partial evidence without a ready-gate result.",
    "main":"Fresh canonical private work disjoint from immutable packet; no overwrite or alternate provider."}

harness_findings = {
    "require":"Fail-closed assertions.","sha":"Whole-file digests on execution inputs/outputs.",
    "canonical":"Canonical paths and no-symlink ancestry.","read_json":"Pinned full bytes before JSON parsing.",
    "write":"Deterministic evidence serialization.","copy_new":"Exclusive staging and exact-byte verification.",
    "inspect_pairs":"Exact staged pair files, counts and digests.","memory_available":"Actual available-memory gate.",
    "tools_unchanged":"Pinned Lean/checker/builder/runtime-manifest rehashes.",
    "original_receipt":"Only receipts generated by the future new execution, retaining path/digest linkage.",
    "verify_success":"Compile and same-object official checker success, exact source/object/tool hashes, audit-name set, allowed axioms and strict exit-code types.",
    "verify_providers":"Typed receipt/current-job checks,317 tuples/634 actual files, actual0444 modes, exact manifests, first-observed prefix/CRC and the single saved runtime, before and after use.",
    "inspect_sources":"Sole repaired source, full direct imports and frozen options.",
    "inspect_completed":"Rehashes successful new-object snapshots; only one target exists.",
    "validate_authority":"Rebuilds exact317 transitive closure, rejects already-accepted targets and compares complete tuples/catalog/closure.",
    "run":"Attempt1/fresh paths.317 pairs staged; literal builder loaded with empty automatic-target argv and rebound paths. One repaired target once. Pre/post inputs, sources, tools and objects checked; failed postcheck downgrades success. Root retains acceptance.",
    "main":"Fixed work/provider/runtime paths and pinned plan/manifest before run."}

runtime_findings = {
    "require":"Fail-closed assertions.","sha":"Whole-file hashing.","canonical":"Canonical fresh paths and no symlink ancestry.",
    "safe_error":"Bounded/redacted diagnostic formatting.","write":"Deterministic installation evidence.",
    "restore":"Same-job typed copy receipt, saved ZIP and actual0444 mode. Pinned installer90c197/token-free environment, unchanged resource guards. Exact installed tools/counts/manifest/bytes and final hashes gate success. No Lean/checker call or added download.",
    "main":"Fresh disjoint restore work, explicit copy635 path and fixed plan binding."}

body_rows = []
for rel, findings in [("provider/copy_original635_selected317.py",provider_findings),("controls/run_new_targets.py",harness_findings),("controls/restore_runtime36.py",runtime_findings)]:
    raw=(AUTHOR/rel).read_bytes(); text=raw.decode(); nodes=[n for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]
    assert {n.name for n in nodes} == set(findings)
    for n in nodes:
        body_rows.append({"file":rel,"function":n.name,"source_identity":pin(raw),"exact_ast_source_segment":pin(ast.get_source_segment(text,n).encode()),"result":"PASS_FULL_BODY_READ_STATIC_ONLY","finding":findings[n.name]})
write("complete_body_findings.json",{"schema":"p196-native636-cap-full-function-review/v1","function_count":36,"provider_functions":12,"harness_functions":17,"runtime_functions":7,"functions":body_rows,"workflow":{"result":"PASS_COMPLETE_TEMPLATE_READ","finding":"Exact repo/branch/attempt1, readonly permissions, pinned actions/checkout, exact sparse roots, ordered preflight/copy/restore/build and always-upload. Only the new enclosing ZIP is excluded."},"subject_imports_or_execution":0})

findings = []
def finding(title, detail):
    findings.append({"number":len(findings)+1,"title":title,"result":"PASS","finding":detail})

finding("Fixed scope and actual authority", "The frozen base is9df3bf616add0d8539184959d627095923b93bb9/tree57a89605138472eed9e0bce7ab668d06495c1f43, accepted652. Only repaired failed old635 target5 is a target: one module, nine theorem bodies and eight audits. The first four original635 results are saved inputs649–652. No later research module or accepted proof replay is added.")
finding("Complete current text custody", "The9280419-byte map and54490-byte binding match the fixed handoff. All116 section files, all three manifests and51 actual sparse siblings were read and compared to complete text, SHA256, Git-blob identity and byte counts. The binding covers8581483 payload bytes. This is local static review, not a fresh remote candidate observation.")
finding("Full predecessor adoption", "The complete29852-byte Cap3701 native635 report and9445-byte binding were read and adopted unchanged. The actual executed635 Root gate is separately pinned. Four old executables were compared at executed identities; unchanged builder, preflight, installer, downloader and action-pin files remain literal. No accepted proof is reassessed.")
finding("All executable deltas inverted", "All96 executable hunks were checked at both old and new coordinates: provider45, harness28, runtime8 and workflow15. Each set reconstructs complete current bytes and recovers complete executed635 bytes in reverse. No source outside those exact transformations is substituted.")
finding("All metadata deltas inverted", "All12 metadata records, including plan, selection, catalog, closure, manifests, runtime metadata, inventory, spec, core and acceptance serialization, were checked hunk by hunk in both directions against retained bytes. These checks establish custody/migration consistency; original acceptance is adopted from Root, not re-created.")
finding("Exact full dependency closure", "An independent DFS over all652 core tuples from the repaired target's actual direct imports yields exactly317 modules. Every selected ordinal, full import list and source/object hash matches core and closure. Dependencies precede dependents, the target is not accepted, and accepted614 is outside this closure.")
finding("Literal prior313 and actual four additions", "Every prior313 tuple and both member payload identities/bytes remain exact. Archive roots are deliberately rebased to actual executed635 staging. Only649–652 are added; each matches its original first-four plan record, successful source/object hash, object bytes/path and current core tuple. Failed target5 is excluded from saved inputs.")
finding("Original artifact and historical roots", "Artifact17947780056 is pinned to run52037595427/job160898581164/attempt1, head4a4d07c5fa53e70c05009dd16b7774d251cf9864 and1026860409 bytes. All634 proof suffixes use p196_native635_five_ten_sources_remaining/lean. Runtime suffix p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip derives from the actual old plan's original634 dictionary entry.")
finding("Provider input authentication", "All12 functions were read, with eight utilities literal to executed635. verify_inputs authenticates the spec and entire pinned bank before reading a token. Core652, acceptance648→652, four exact ordinals, False whole-batch flags and failed position5 are enforced. Root's original-log endpoint stays closed; only retained metadata is consumed.")
finding("One bounded enclosing download", "The unchanged904ed downloader is the only transport implementation. One attempt requires a fresh destination and exact artifact size/hash/status. ZIP size/hash is checked before member inspection and rehashed after copying. No fallback, nested archive execution, original log acquisition or accepted gate replay appears.")
finding("All-entry archive validation", "Before selected bodies are copied, the provider checks at most10000 entries, canonical unique names, regular/directory consistency, no encryption and every entry's expanded size. The exact artifact-specific expanded bound is1026860409 bytes, with Root authorization and executed compression0 layout retained. The64MiB source/object guard is unchanged.")
finding("Unique suffixes and first observation", "All635 suffixes must resolve uniquely under one common prefix. Full prefix, member modes and CRCs are not claimed observed in this static packet. Only the exact runtime gets the560416578-byte exception. Unselected member bodies are not opened by the copy loop.")
finding("Streamed copy and integrity", "Each open increments the body counter; each block increments byte counters before writing. The634 proof-body total is230679447 bytes; runtime gives635 bodies/791096025 bytes. Exclusive destinations, exact size/digest, chmod0444 and rehash apply. Both consumers stat-check actual readonly mode; the provider does not claim a post-chmod mode stat.")
finding("Failure and partial evidence", "Ordinary exception handling retains the completed ZIP, selected files, partial member manifest and failure receipt. Streamed counters include a partially copied member; pair manifests include only completed pairs. Pre-main failure, external termination or inability to write evidence can prevent a final receipt. Such state cannot pass downstream typed success checks. No retry is introduced.")
finding("Transport and native guards", "The copy free-space requirement is exactly 1026860409 + 791096025 + 67108864 = 1885065298 bytes. The full native resource dictionary is literal to executed635: 8 GiB address space, 1200-second CPU and wall guards, -j1, one CPU slot and 4M heartbeats, with unchanged real memory/tmpfs/disk gates. No memory or runtime improvement is asserted for the proof repair.")
finding("Consumer receipts and same-job binding", "Harness and runtime use strict identity-of-types plus value equality, including False flags and integer counters. They authenticate current run/attempt/head/ref, all 317 modules and 634 copied files, exact prefix/CRC/manifest relationships and the single runtime archive. Actual modes, bytes and digests are checked rather than trusted from receipt strings.")
finding("Pinned saved-runtime restoration", "All seven runtime bodies were read. The same 560416578-byte ZIP, 90c197 installer, Lean/checker hashes and runtime manifest are retained. No additional download or Lean/checker call occurs during restoration. The pinned installer runs with a token-free environment, fresh paths and unchanged resource/timeout gates. Installed counts, 1829387837 regular bytes and final hashes must match.")
finding("Exact source and repair authority", "The sole 12688-byte 4ba50 source matches the plan and complete repair map; nine bodies, eight audits, imports and 4M options are pinned. Full Tail53 is adopted for three proof fragments in one body, with full prior Cap366 source authority. The old b847 failure was a 4M whnf diagnostic and does not isolate an internal tactic. Current source is uncompiled in this review.")
finding("One new compile/checker attempt", "All 17 harness bodies were read. The literal trusted builder is imported with empty automatic-target argv, explicit ROOT/RUNTIME/LEAN/CHECKER/ENV rebinding and a token-free execution environment. Only repaired4ba50 is attempted, once. The 317 saved pairs are input bytes; none is a compiler or official-checker target.")
finding("Audits and postchecks", "A pass requires compile exit0, official kernel replay exit0 on the same object, exact audit names and allowed axioms, and unchanged source/tool/object hashes. Provider/input/source/tool/verified-object checks surround execution and run afterward. A failed postcheck downgrades nominal success. Evidence is recorded without appending accepted authority.")
finding("Workflow invocation and permissions", "The entire template was read: one exact repository/branch/attempt1 selector, readonly contents/actions, exact github.sha checkout, pinned actions, no persisted credentials and two sparse directories. Current manifest validation precedes copy, restore and the sole native step. All job/step timeouts are literal to executed635.")
finding("Upload retention and sole exclusion", "The always-upload step retains copied inputs, runtime ZIP, controls, receipts and partial evidence with hidden files, compression0 and 90-day retention. Its only negated path is p196_native636_original635_copy317/P196_Original635_52037595427.zip, the new enclosing download. No source/object/runtime ZIP or evidence file is otherwise excluded or deleted.")
finding("Recorded ancestry and owner boundary", "Root's exact observation contains 68 inherited workflows. Every prior67 path/blob/size tuple remains, and the only addition matches the executed635 workflow. Proposed636 is absent, giving prospective69. Root retains the fresh candidate/tree/trigger/branch-existence gate and activation. This peer makes no fresh remote selector claim.")
finding("Preserved preparation history", "The unexecuted a415 draft's one stale original633 dictionary key is preserved and inverted exactly to current original634. The runtime suffix was already correct. The author's short-versus-qualified audit-name adapter correction is retained with no subject edit. Earlier native635 reconstruction history remains in the adopted full peer.")
finding("Reviewer adapter history", "The first independent validator passed 6388 checks, then rejected its own illustrative typed-receipt assertion using the variable name actual. The actual consumers use receipt.get(key) and copy_receipt.get(key), both with type identity and value equality. Full failed script/result are preserved. The assertion was bound to those actual expressions; all 6402 checks then passed. No subject changed.")
finding("Result and limits", "PASS_FULL_STATIC_CONTROL_REVIEW. No current provider, harness, runtime, workflow, source or manifest correction is requested. All 36 Python functions and the complete workflow were read; predecessor/repair authorities were adopted and exact current bindings verified. No provider/archive/runtime/native/ref/original-endpoint action occurred. Native acceptance and observed member identities remain pending Root's execution and intake.")

delta = json.loads((AUTHOR/"preparation/execution_delta.json").read_text())
metadata_delta = json.loads((AUTHOR/"preparation/metadata_delta.json").read_text())
write("delta_summary.json",{
    "executable_records":{k:{"baseline":v["baseline"],"current":v["current"],"hunks":len(v["changes"]),"whole_forward_and_inverse_independently_checked":True} for k,v in delta["records"].items()},
    "metadata_records":[{"baseline_path":r["baseline_path"],"current_path":r["current_path"],"baseline":r["baseline"],"current":r["current"],"hunks":len(r["changes"]),"whole_forward_and_inverse_independently_checked":True} for r in metadata_delta["records"]],
    "full_metadata_delta_identity":pin((AUTHOR/"preparation/metadata_delta.json").read_bytes()),
    "full_metadata_text_available_in_exact_author_map":True})

report = {
    "schema":"p196-native636-cap-full-control-peer/v1",
    "date_context":"2026-12-23","reviewer":"left_cap_formalization","author":"environment_recovery",
    "status":"PASS_FULL_STATIC_CONTROL_REVIEW_NATIVE_PENDING",
    "fixed_author_packet":{"path":str(AUTHOR/"COMPLETE_AUTHOR_MAP.json"),**pin(author_map)},
    "fixed_author_binding":{"path":str(AUTHOR/"AUTHOR_BINDING.json"),**pin((AUTHOR/"AUTHOR_BINDING.json").read_bytes())},
    "scope":binding["scope"],"base":binding["base"],"candidate":binding["candidate"],
    "subject_identities":json.loads((AUTHOR/"preparation/subject_pins.json").read_text())["files"],
    "review_coverage":{
        "full_provider_functions":12,"full_harness_functions":17,"full_runtime_functions":7,
        "complete_workflows":1,"full_executable_inverse_records":4,
        "exact_executable_hunks":sum(len(r["changes"]) for r in delta["records"].values()),
        "full_metadata_inverse_records":12,
        "exact_metadata_hunks":sum(len(r["changes"]) for r in metadata_delta["records"]),
        "author_files":116,"actual_sparse_siblings":51,
        "complete_body_review_file":"complete_body_findings.json",
        "independent_static_checks":6402,"full_findings":len(findings)},
    "findings":findings,
    "adopted_authority":{
        "native635_full_cap3701_report":"inputs/controls/adopted_peers/native635_cap_full_review.json",
        "native635_full_binding":"inputs/controls/adopted_peers/native635_cap_binding.json",
        "actual_executed635_root_gate":"inputs/controls/adopted_peers/native635_root_actual_gate.json",
        "current_repair_full_tail53":"inputs/controls/adopted_peers/target_01_repair_tail53.json",
        "unchanged_original_complete_cap366":"inputs/controls/adopted_peers/target_01_prior_cap366.json",
        "independence":"Env authored the current controls. Cap read every execution function and full workflow, authenticated current data/inverses, and adopted full635 authority. Tail reviewed current4ba50 independently. Cap's earlier366 source review is disclosed as prior authorship, not counted as a new proof review."},
    "source_or_control_corrections":[],"open_findings":[],
    "execution":{"subject_import":0,"provider":0,"downloader":0,"archive":0,"runtime_restore":0,
                 "preflight":0,"compiler":0,"checker":0,"accepted_replay":0,"original_endpoint":0,
                 "original_console":0,"workflow_activation":0,"ref":0,"git_publication":0},
    "validation":{"path":"independent_validation.json",**pin((OUT/"independent_validation.json").read_bytes()),
                  "all_pass":True,"author4333_checks_separate_not_executed":True},
    "conclusion":"The fixed native636 packet passes complete independent static source/control/delta/authority review. Root may use this for its separate final candidate gate. No native success or acceptance is asserted."}
write("review.json",report)
write("README.json",{
    "status":report["status"],"main_report":"review.json","validator":"validate_independent.py",
    "validation":"independent_validation.json","complete_body_review":"complete_body_findings.json",
    "new_scope":"Fixed 1 target / 8 audits / 317 saved inputs; accepted652 base.",
    "author_inputs":"Exact native636 map2b25ddf2; all116 files and51 sparse siblings read.",
    "no_subject_execution":True,"git_identities":"Computed local identities only; no Git object, commit or ref was created."})

fresh_author = []
for row in binding["files"]:
    relative = row["section"]+"/"+row["path"]
    actual = pin((AUTHOR/relative).read_bytes())
    assert all(actual[k] == row[k] for k in actual)
    fresh_author.append({"path":relative,**actual})
fresh_sparse=[]
for row in binding["candidate_sparse_files"]:
    actual=pin((AUTHOR/"sparse_snapshot"/row["path"]).read_bytes())
    assert all(actual[k] == row[k] for k in actual)
    fresh_sparse.append({"path":row["path"],**actual})
write("AUTHOR_UNCHANGED_READBACK.json",{
    "status":"PASS","author_files":fresh_author,"sparse_siblings":fresh_sparse,
    "subject_changes":0,"readback_kind":"Complete local bytes after independent review"})

excluded={"LOCAL_BINDING.json","COMPLETE_PEER_MAP.json","FINAL_READBACK.json"}
files={p.relative_to(OUT).as_posix():p.read_text() for p in sorted(OUT.rglob("*")) if p.is_file() and p.name not in excluded}
rows=[{"path":rel,**pin(text.encode())} for rel,text in files.items()]
peer_binding={
    "schema":"p196-native636-cap-peer-local-binding/v1","status":report["status"],
    "author_map":pin(author_map),"report":pin((OUT/"review.json").read_bytes()),
    "files":rows,"file_count":len(rows),"total_bytes":sum(r["bytes"] for r in rows),
    "all_complete_texts_read_back":True,"subject_changes":0,"native_or_provider_execution":0,
    "git_identity_state":"COMPUTED_NOT_CREATED"}
write("LOCAL_BINDING.json",peer_binding)
files["LOCAL_BINDING.json"]=(OUT/"LOCAL_BINDING.json").read_text()
peer_map={
    "schema":"p196-native636-cap-complete-peer-map/v1","status":report["status"],"files":files,
    "file_count":len(files),"total_bytes":sum(len(t.encode()) for t in files.values()),
    "binding":pin((OUT/"LOCAL_BINDING.json").read_bytes()),"all_file_texts_complete":True}
write("COMPLETE_PEER_MAP.json",peer_map)
actual_map=json.loads((OUT/"COMPLETE_PEER_MAP.json").read_text())
for rel,text in actual_map["files"].items():
    assert (OUT/rel).read_bytes() == text.encode()
final={
    "status":"PASS_ALL_CURRENT_PEER_TEXTS_EXACT","peer_files":len(files),"peer_bytes":peer_map["total_bytes"],
    "author_files_unchanged":116,"sparse_siblings_unchanged":51,
    "map":pin((OUT/"COMPLETE_PEER_MAP.json").read_bytes()),
    "binding":pin((OUT/"LOCAL_BINDING.json").read_bytes()),"report":pin((OUT/"review.json").read_bytes()),
    "independent_checks":6402,"full_findings":len(findings),"source_or_control_changes":0,
    "execution":report["execution"]}
write("FINAL_READBACK.json",final)
print(json.dumps(final,indent=2))
