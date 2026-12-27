from pathlib import Path
import json,hashlib,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def read(rel):return json.loads((O/rel).read_text())
def put(rel,d):
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True);b=(json.dumps(d,indent=2)+"\n").encode()
 if p.exists():assert p.read_bytes()==b,rel
 else:p.write_bytes(b)
 return pin(b)
names=["data_checks","code_inverse_checks","field_checks","binding_checks"]
summaries=[]
for n in names:
 rel="preparation/validation/"+n+".json";d=read(rel)
 assert d["status"]=="PASS" and d["error"] is None and all(x["pass"] for x in d["checks"])
 summaries.append({"path":rel,"checks":d["check_count"],"status":d["status"],**pin((O/rel).read_bytes())})
assert sum(x["checks"] for x in summaries)==4333
validation=put("preparation/author_validation.json",{
 "schema":"p196-native636-author-static-validation-summary/v1","status":"PASS_CURRENT_SUBJECTS_STATIC_ONLY",
 "independent_of_subject_execution":True,"check_count":4333,"results":summaries,
 "additional_documentary_work":"Twelve complete metadata forward/inverse serializations are bound separately. Snapshot and final file readbacks are custody checks and are not added to the 4333 count.",
 "historical_nonpassing_author_attempts":["preparation/history/provider_draft_a4155/correction.json","preparation/history/data_validator_qualification/correction.json","preparation/history/read_only_inventory_adapter.json"],
 "execution":{"subject_import":0,"subject_call":0,"provider":0,"downloader":0,"preflight":0,"lean":0,"checker":0,"archive":0,"object":0,"original_endpoint":0,"ref":0}})
subjects=["provider/copy_original635_selected317.py","provider/copy635_spec.json","controls/run_new_targets.py","controls/restore_runtime36.py","controls/workflow.template.yml.txt","controls/target_plan.json","controls/controls_manifest.json","controls/accepted317_closure.json","provider/selected317_pairs.json","controls/provider_catalog.json","controls/provider_inputs/original635.json","controls/source/RootEightPhaseFortyThreeSevenFiveExclusion.lean"]
put("preparation/subject_pins.json",{"schema":"p196-native636-fixed-subject-pins/v1","files":[{"path":p,**pin((O/p).read_bytes())} for p in subjects]})
plan=read("controls/target_plan.json");inv=read("controls/inherited68_workflow_inventory.json")
assert len(inv)==68
findings=[
 {"id":"A01","area":"Executed predecessor","finding":"The provider, harness, runtime consumer, workflow and their literal tools are anchored to the executed635 candidate 4a4d07c5fa53e70c05009dd16b7774d251cf9864. The complete Root candidate binding and full Cap3701 report are included. No unexecuted635 draft is used as an executable baseline."},
 {"id":"A02","area":"Accepted authority","finding":"The current authority is the exact652 catalog published at9df3bf616add0d8539184959d627095923b93bb9. The original635 acceptance admits exactly649,650,651,652 and retains the failed whole-batch status. Four original successful pairs are reused as bytes; no successful theorem is scheduled again."},
 {"id":"A03","area":"Exact closure","finding":"The target import walk selects exactly317 existing accepted pairs: all previous313 in the same order, plus649 through652. Both source and object identities and imports match the current652 catalog. Accepted614 is outside this closure and its separate provider is not used."},
 {"id":"A04","area":"Only new target","finding":"The sole planned target is RootEightPhaseFortyThreeSevenFiveExclusion at4ba50cfdf25d8a2a35672e7a0879fdbaccd99d062a9f566acf899d54e2c31797,12688 bytes, nine bodies and eight audits. The full Tail53 repair review and full original Cap366 review are attached. The exact three-fragment inverse restores failedb847; all public interfaces and eight other bodies remain literal. The repaired source is not yet compiled."},
 {"id":"A05","area":"Original transport","finding":"The new provider is pinned to original635 artifact17947780056, run52037595427, job160898581164, attempt1,1026860409 bytes and SHA6d96b204c6ee535e75b9134c442fae030851c1576d235f5d27a445e189338ce7. Its full selected bodies total791096025 bytes. The transport and expanded-directory bounds are artifact-specific; no generic unbounded increase is made."},
 {"id":"A06","area":"Historical roots","finding":"All selected proof suffixes use p196_native635_five_ten_sources_remaining/lean. The saved runtime suffix is p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip. The consumed executed plan's historical provider dictionary key is original634. No archive prefix or CRC is asserted before the future authorized ZIP-directory observation."},
 {"id":"A07","area":"Archive and path guards","finding":"Canonical fresh destinations, disjoint roots, non-symlink ancestry, exact whole ZIP identity, complete directory-name/type/duplicate/size validation,10000-member and64MiB proof-member limits are inherited. Only the separately pinned560416578-byte runtime ZIP has its existing exception. Nested archives are not opened. Selected source/object destination bytes and readonly modes are checked by the unchanged copy logic."},
 {"id":"A08","area":"Provider accounting","finding":"The provider selects634 proof members totaling230679447 bytes and one runtime ZIP, hence635 selected bodies totaling791096025 bytes. The exact disk-free threshold1885065298 bytes includes the enclosing ZIP, selected bytes and the unchanged64MiB margin. Its receipt continues to deny new acceptance and proof execution."},
 {"id":"A09","area":"Native resources","finding":"All native resource values remain literal:8GiB address-space limit,1200-second CPU/wall bounds, one CPU,-j1 and the4M heartbeat source option. Existing preinstall and prebuild memory/tmpfs/disk guards, runtime checks, trusted builder and official checker behavior are unchanged."},
 {"id":"A10","area":"Harness selection and acceptance","finding":"The harness verifies the complete current provider receipt, selected catalog and staged identities before its one planned target. It preserves ordered source dependencies, pre/post binding, exact original builder-receipt serialization, compiler/checker status and axiom audits. Failed or interrupted work retains its partial report; the author packet makes no future success claim."},
 {"id":"A11","area":"Runtime reuse","finding":"The runtime consumer remains a copy consumer of the exact selected saved runtime ZIP. Its transport artifact/receipt labels advance to original635 while installation and resource checks remain literal. There is no new runtime download route or lowered guard."},
 {"id":"A12","area":"Workflow retention","finding":"The workflow changes only the native636 paths, single target, exact input-manifest pin and original635 transport labels. Pinned checkout/setup/upload actions and all failure-retention behavior remain literal. Its sole negative upload path excludes only the newly downloaded P196_Original635_52037595427.zip; selected proof files, runtime ZIP, controls, receipts and original partial evidence remain retained."},
 {"id":"A13","area":"Actual base ancestry","finding":"The current inventory consists of68 exact path/blob rows read by Root from the actual9df3bf61 publication and compared to the executed635 tree. The author rebinds those complete supplied bytes and publication evidence without claiming a new remote tree inspection. A future native636 candidate would add one workflow for69; Root still owns its actual tree/trigger/ref authentication."},
 {"id":"A14","area":"Complete reversibility","finding":"The executable delta contains complete forward/inverse edits for provider45, harness28, runtime8 and workflow15 hunks. Twelve complete metadata serialization inverses are separately included. They preserve historical authority and do not reverse an acceptance decision. Literal builder/installer/downloader/preflight bytes and reusable utility bodies were checked by the static author validator."},
 {"id":"A15","area":"Draft and validator history","finding":"The unexecuted a415 provider draft had one stale executed-plan dictionary key; the exact one-site correction to original634 is preserved and current5935 is the sole subject. The first author validator compared short print names to fully qualified audit names; only its adapter changed. The initial raw-list inventory inspection and exact-copy final-LF normalization are preserved as author custody history. None was a native/provider run."},
 {"id":"A16","area":"Scope and ownership","finding":"This packet is inactive source and metadata. Root alone may construct and authenticate the final candidate, create its fresh branch and acquire its one original result. Existing original635 and all earlier original consoles remain closed. The author has made no payload, archive, object, provider, compiler, checker, preflight or ref action."}
]
report={
 "schema":"p196-native636-complete-static-author-report/v1","status":"PASS_AUTHOR_STATIC_ONLY_INDEPENDENT_CONTROL_PEER_PENDING",
 "author":"environment_recovery","native_acceptance":652,
 "base":{"commit":"9df3bf616add0d8539184959d627095923b93bb9","tree":"57a89605138472eed9e0bce7ab668d06495c1f43","inherited_workflows":68},
 "scope":{"targets":1,"bodies":9,"audits":8,"accepted_pairs":317,"source_bytes":12688,"proof_files":634,"proof_bytes":230679447,"runtime_bytes":560416578,"selected_bodies":635,"selected_bytes":791096025},
 "future_candidate":{"branch":"ci/ffba-five-exclusion-repair636-20261223","workflow":".github/workflows/ffba-five-exclusion-native636.yml","created":False,"activated":False,"prospective_workflows":69},
 "full_source_peer":{"name":"Tail53","path":"controls/adopted_peers/target_01_repair_tail53.json","adopted_prior":"controls/adopted_peers/target_01_prior_cap366.json","status":"PASS_SOURCE_REPAIR_UNCOMPILED"},
 "full_predecessor_peer":{"name":"Cap3701","path":"controls/adopted_peers/native635_cap_full_review.json","complete_findings":24,"full_report_and_binding_read":True},
 "findings":findings,"author_validation":validation,"author_static_checks":4333,
 "native_measurement":"No new runtime, compiler, checker, memory or performance observation exists for4ba50 or native636.",
 "all_original_acquisitions_closed":True,
 "execution":{"subject_import":0,"subject_call":0,"provider":0,"downloader":0,"preflight":0,"lean":0,"checker":0,"archive":0,"object":0,"original_endpoint":0,"ref":0}}
r=put("preparation/AUTHOR_REVIEW.json",report)
put("preparation/final_gate_scope.json",{
 "schema":"p196-native636-owner-review-boundary/v1","status":"INACTIVE_PENDING_INDEPENDENT_CONTROL_REVIEW_AND_ROOT_CANDIDATE_GATE",
 "fixed_base":"9df3bf616add0d8539184959d627095923b93bb9",
 "source_publication_is_separate":"aaff688c354a660a2cbbc611eaac9fc5c678c23f",
 "scope":{"targets":1,"audits":8,"accepted_pairs":317,"inherited_workflows":68,"prospective_workflows":69},
 "root_only":["Actual candidate tree and all current-path readbacks","All inherited workflow trigger exclusions","Fresh branch existence/run check and single activation","Original artifact or log acquisition and terminal acceptance"],
 "agent_completed":["Complete static source/control and metadata packet","Exact executable and metadata inverses","Full predecessor and source-peer adoption","Static author validation and local complete-text readback"],
 "no_future_acceptance_asserted":True,"no_current_native_execution":True})
print(json.dumps({"author_report":r,"checks":4333,"findings":len(findings),"subjects_fixed":len(subjects)}))
