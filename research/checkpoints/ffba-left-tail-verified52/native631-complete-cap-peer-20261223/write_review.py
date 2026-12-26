"""Seal the completed static peer; never imports execution subjects."""
from pathlib import Path
import hashlib, json
O=Path(__file__).resolve().parent
def load(n):return json.loads((O/n).read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),computed_git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(n,v):(O/n).write_text(json.dumps(v,indent=2)+'\n')
v=load('validation.json');fixed=load('fixed_inputs.json');findings=[]
def finding(area,path,text):findings.append(dict(id='F'+str(len(findings)+1).zfill(2),area=area,path=path,status='PASS_STATIC_REVIEW',finding=text))
finding('Provider authority','verify_inputs','The exact spec, eighteen complete input pins, core635 and Root original630 acceptance are bound before the download. The original run52016707711/job160831334931/attempt1 has six accepted prefix results630-635. The seventh failed target is outside the accepted catalog and selected saved objects. No original evidence was reacquired.')
finding('Six-result migration','verify_inputs','All294 previous accepted source/object/import tuples remain literal. Exactly six original positions1-6 are added as ordinals630-635. Each new source identity, object identity and size agrees with the accepted record and actual original plan. The failed seventh source is not treated as accepted.')
finding('Complete selection and closure','verify_inputs and validate_authority','The independent dependency traversal of all18 targets yields exactly300 accepted inputs in order. All600 proof-member path/size/hash/mode records match those tuples and original locations; no accepted module is a new compiler or checker target.')
finding('Actual retained paths','verify_inputs','Proof bodies use p196_native630_prefix_ports_remaining/lean. The saved runtime uses the distinct historical p196_native630_original629_copy294/runtime suffix. Full archive prefix and CRC remain unobserved until the one exact archive is downloaded; no prefix or CRC is inferred from a former run.')
finding('Transport size guards','verify_inputs and copy630','The selected proof total202850250 plus the existing560416578-byte runtime is763266828 bytes in601 bodies. Artifact17939186893 is pinned to961084896 bytes and its exact digest. The authorized expanded-member bound equals that artifact size;10000 archive entries,64MiB proof members and the exact runtime-size exception remain. The whole-directory expansion sum includes unselected entries.')
finding('Archive structure and selected bodies','copy630','All directory names, duplicate paths, Unix types, encryption flags, entry counts and expanded sizes are checked before selected bodies open. Every selected canonical suffix must resolve once under one common first-observed prefix. Only600 proof bodies and one runtime ZIP body may open; original logs and an old enclosing archive are not selected.')
finding('Byte-copy and failure custody','copy_selected_member, copy630 and main','Fresh exclusive writes, streamed size limits, SHA256 checks, rereads and0444 modes are retained. The pinned downloader is called at most once; its inherited incomplete-download cleanup is unchanged. Completed ZIPs, copied bodies, partial manifests and sanitized failure receipts remain. This provider performs no installer, compiler, checker or intake work.')
finding('Receipt and inventory consumer','verify_providers','The harness binds the full provider input manifest, script, receipt expectations, zero counters and current job. All ordered tuples, original suffixes, first-observed common prefix, CRC observations, exact copied byte sizes/hashes and0444 modes are checked. Both the complete600-file proof inventory and the separate saved runtime are authenticated again after the native sequence.')
finding('Exact remaining cohort','validate_authority, inspect_sources and run','Target1 is exactly10c4 with the full independent Root48 repair review. The remaining17 complete target records are literal original630 targets8-24. All18 source bytes/imports/options and88 planned audit names match. The six accepted prefix targets are not replayed, and newer7150/4723 research is outside this frozen cohort.')
finding('Fresh staging','copy_new and run','The600 accepted bodies are copied read-only into a fresh exact workspace, then all18 new sources are separately pinned and copied. Existing target objects or original receipt directories cause failure. Input, provider, runtime and output roots are canonical, symlink-free and mutually disjoint.')
finding('Per-target predecessor integrity','inspect_pairs, inspect_sources, inspect_completed and run','Accepted inputs, every target source, runtime tools, the builder and all successfully completed new predecessor objects are checked around each target. A new predecessor is available only after its own original compile, same-object official checker and audits pass. Its object becomes read-only before subsequent use.')
finding('Original success criteria','verify_success and original_receipt','The current original receipt, source snapshot, compiler/checker commands, current object, tools and original log hashes must agree. Every planned qualified audit name and axiom set must match the unchanged allowlist. This checks newly emitted objects only, with no replay of an old accepted target.')
finding('First-failure boundary','run and main','The first failed or incomplete target stops the sequence without retry. Active-target originals, complete successful-prefix results and partial evidence are retained. Post-binding failures invalidate success. There is no automatic catalog append or automatic whole-batch acceptance.')
finding('Runtime input authority','restore','Runtime restoration consumes the already copied exact ZIP through the same provider receipt and same new job. It checks the historical member suffix, observed prefix/CRC, size/hash/mode and transport artifact. There is no second download or compiler/checker execution in this consumer.')
finding('Runtime installation and post-checks','restore','Fresh runtime destinations, real disk/tmpfs checks and credential removal remain. The unchanged installer must return the exact installed manifest,5116-entry inventory,1829387837 file bytes and pinned Lean/checker paths and hashes with zero proof/tool counters. The ZIP and provider receipt are reauthenticated after installation.')
finding('Resource mechanisms','trusted_build and retained execution helpers','The complete resource dictionary is literal from executed630:8GiB address-space,1200-second CPU and wall limits,one affinity slot,-j1,4M heartbeats and unchanged memory/disk/tmpfs preflights. The actual builder, preflight, installer, downloader and action pins are byte-identical and adopted through the complete prior peer; no limit is weakened.')
finding('Workflow activation boundary','workflow.template.yml.txt','The exact repository, reserved branch and attempt1 guard remain. Checkout uses the triggering SHA, disabled credential persistence, fetch-depth1 and pinned actions. Permissions are read-only and concurrency does not cancel an existing original. Final candidate, ref, trigger compatibility and activation remain Root responsibilities.')
finding('Workflow execution order','workflow.template.yml.txt','Preflight precedes one provider copy, saved-runtime restoration and the ordered18-target native stage. Always-upload evidence follows. All job and step timeouts, action pins and the sparse directory layout are preserved;67 actual sibling bodies match the sealed current inputs.')
finding('Exact upload-only exclusion','workflow.template.yml.txt','The only negative upload path is p196_native631_original630_copy300/P196_Original630_52016707711.zip. This excludes the enclosing downloaded archive from upload; it does not delete it. Copied inputs, saved runtime ZIP, controls, receipts, source snapshots, logs and partial state remain included. Hidden files,compression0 and90-day retention remain.')
finding('Whole execution inverse','provider/source_delta.json and preparation/execution_delta.json','All81 provider,42 harness,10 runtime and32 workflow changed lines match complete old/new text in both directions. Eight provider utility bodies and five fixed execution files remain literal. The exact original630 candidate authentication was additionally adopted to bind each baseline to its full executable publication path, rather than a same-named peer snapshot.')
finding('Actual ancestry','inherited63_workflow_inventory.json','Every path/Git/byte triple agrees with Root retained live evidence for base4f63fe36/tree db51878e:63 inherited workflows. The prior62 triples are unchanged and only the actual executed630 workflow is added. The final candidate must preserve63 and add only631, for64 total. This peer performed no remote tree retrieval or final inherited-trigger review.')
finding('Source repair authority','target_01_repair_root_peer.json','The complete Root48 review of10c4 and complete original Cap287 review are adopted unchanged. Env authored the new explicit-name context edits; Root independently reviewed those edits while retaining Cap287 as original mathematical authority. All source headers, four other bodies, trace, alias and audits remain as recorded. No new proof review or measured repair-performance claim is made here.')
finding('Complete packet preservation','LOCAL_BINDING.json and COMPLETE_RECOVERY_MAP.json','All96 section files totaling5357269 bytes match their full text map and current hashes; all67 actual sparse siblings are exact. Complete source peer, authority, parent, artifact and workflow metadata are bound. No author subject file was modified by the reviewer.')
finding('Observation limits and reviewer history','validation.json and history/metadata_adapter_history.json','The initial reviewer adapter expected a former closure count field and former candidate schema; both were corrected to the exact current metadata. The candidate selector was narrowed to full publication paths because a peer snapshot shared a basename. All initial scripts and notes remain. These were reviewer metadata errors, not subject execution failures. Current artifact prefix/CRC, restoration, native success and acceptance remain unobserved.')
assert len(findings)==24 and v['status']=='PASS' and v['failed']==0
report={
 'schema':'p196-native631-cap-complete-static-peer/v1',
 'date':'2026-12-23',
 'author':'environment_recovery',
 'reviewer':'left_cap_formalization',
 'status':'PASS_COMPLETE_STATIC_PROVIDER_CONTROL_REVIEW_NATIVE_PENDING',
 'source_correction_required':False,
 'author_map':fixed['author_map'],
 'author_binding':fixed['author_binding'],
 'fixed_execution_inputs':dict(provider=fixed['provider'],controls=fixed['controls']),
 'scope':fixed['scope'],'authority':fixed['authority'],'artifact':fixed['artifact'],'candidate':fixed['candidate'],
 'complete_read_scope':load('source_read_scope.json'),
 'full_predecessor_adoption':{
  'native630_full':pin((O/'adopted_native630_full_review.json').read_bytes()),
  'checks':2871,'complete_execution_findings':24,
  'root_gate':pin((O/'adopted_native630_root_gate.json').read_bytes()),'root_checks':1655,
  'both_complete_reports_read':True,
  'actual_executed_candidate':pin((O/'adopted_executed630_actual_candidate.json').read_bytes()),
  'candidate_authentication_origin':'Retained Root actual candidate record; exact four executable publication paths checked locally, no fresh remote or original access.'},
 'repair_review':{
  'complete_report':pin((O/'adopted_10c4_repair_review.json').read_bytes()),'checks':48,
  'prior_original_report':pin((O/'adopted_original_fb88_cap287.json').read_bytes()),'prior_checks':287,
  'new_author':'environment_recovery','new_reviewer':'Root',
  'original_author':'Root','original_independent_reviewer':'left_cap_formalization',
  'both_complete_reports_adopted':True,'new_mathematical_reproof_claimed':False},
 'independent_validation':{k:value for k,value in v.items() if k not in ['checks_detail','execution','scope']},
 'complete_execution_path_findings':findings,
 'resources':load('reviewed_execution/target_plan.json')['resources'],
 'ancestry_evidence':{
  'origin':'Complete retained Root live-tree metadata',
  'identity':pin((O/'actual_ancestry_evidence.json').read_bytes()),
  'base':'4f63fe36f617404d5f5a03d9a2604026bf37861e',
  'tree':'db51878efb81482b5544b06739df218d621a880d',
  'inherited':63,'new':1,'candidate_total':64,'peer_remote_retrieval':False,
  'final_candidate_and_trigger_check_owner':'Root'},
 'history':load('history/metadata_adapter_history.json'),
 'limitations':[
  'No current provider, payload, archive, installer, compiler, checker, original-log or original-endpoint operation occurred.',
  'Current source and controls remain unexecuted by this reviewer. No success, measured resource improvement or new acceptance is inferred.',
  'The six accepted results630-635 are adopted from complete Root authority metadata; their closed originals were not independently reacquired.',
  'Root supplied live ancestry is checked as retained evidence. Final actual candidate bindings, inherited trigger compatibility, fresh ref/run absence and activation remain Root-owned.',
  'Computed Git identities describe exact local bytes and do not claim remote publication.'],
 'execution':{k:0 for k in ['subject_import','subject_execution','author_validator','provider','payload','archive','runtime_installer','compiler','checker','original_log','original_endpoint','remote_base_read','ref','workflow_activation']},
 'open_objections':[]}
save('review.json',report)
print(json.dumps({'report':pin((O/'review.json').read_bytes()),'checks':v['checks'],'findings':len(findings)},indent=2))
