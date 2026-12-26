"""Write the completed independent static review; no subject execution."""
from pathlib import Path
import hashlib, json, re
O=Path(__file__).resolve().parent
P=O.parent/'native632'
def load(p):return json.loads(p.read_text())
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'computed_git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
v=load(O/'validation.json');fixed=load(O/'fixed_inputs.json')
findings=[]
def finding(i,title,paths,text):
 findings.append({'id':i,'status':'PASS','title':title,'complete_paths_read_or_exactly_adopted':paths,'finding':text})
finding(1,'Accepted636 authority is consumed before transport',[
 'provider/copy_original631_selected301.py: verify_inputs',
 'provider/core636.json','provider/original631_acceptance.json','preparation/root_authority/ROOT_SCOPE.json'],
 'The provider first authenticates the specification and all pinned inputs, then checks exactly636 unique accepted tuples. The complete supplied core equals the Root intake file, its first635 tuples are literal, and only ordinal636 is appended. The original run52021080606/job160845363268/attempt1/candidate8f4d442a are checked. The supplied acceptance records only original target1, not the failed batch or target2. No current code appends an accepted tuple or reruns the original acceptance assessment.')
finding(2,'One-result migration uses the exact new receipt shape',[
 'provider/copy_original631_selected301.py: verify_inputs','provider/source_delta.json',
 'provider/original631_target_plan.json','provider/original631_acceptance.json'],
 'The actual prefix migration is635 to636 and300 to301 selected inputs. The new provider requires accepted_ordinals=[636], successful positions=[1], and the exact source/object/import tuple from original target1. The old provider expected whole_batch_acceptance=None; the supplied new acceptance has the booleanFalse, and the current provider requires that exactFalse. This is an explicit receipt-shape change preserved in the complete82-line provider inverse. The failed a0aa target remains outside accepted authority and outside the selected input catalog.')
finding(3,'All301 tuples and602 proof-member pins are exact and ordered',[
 'provider/selected301_pairs.json','provider/prior_selected300_pairs.json',
 'controls/accepted301_closure.json','controls/provider_catalog.json',
 'controls/run_new_targets.py: validate_authority'],
 'Every selected module, ordinal, import list, source SHA and object SHA matches core636. All300 previous tuples remain literal and exactly one admitted original target is added. All602 source/object member paths, byte counts, readonly modes and digests are checked, with no unobserved full archive path asserted. Ordinals are increasing and every P196 import precedes its dependent. Independent traversal of all17 new target imports obtains precisely this301-pair closure, with no surplus or missing accepted input.')
finding(4,'Original631 layout and the historical runtime suffix agree',[
 'provider/copy631_spec.json','provider/evidence/original_workflow.yml.txt',
 'provider/evidence/original_run_new_targets.py.txt','provider/evidence/original_restore_runtime36.py.txt',
 'provider/evidence/original_candidate_binding.json'],
 'Proof-member suffixes use p196_native631_two_zero_following_remaining/lean. The saved runtime suffix remains p196_native631_original630_copy300/runtime/P196_Completion36_Runtime_51818078399.zip. These are the executed original631 roots, not the new632 output roots. The full old workflow, harness, runtime and provider bodies match their actual candidate Git identities in Root202 authority. The original always-run upload retains both required roots with compression0. No original archive or console was opened during this review.')
finding(5,'Artifact-specific byte bounds retain the existing mechanisms',[
 'provider/copy631_spec.json','provider/transport_bound_authorization.json',
 'provider/copy_original631_selected301.py: verify_inputs and copy631'],
 'The exact enclosing artifact is17940148702,974848941 bytes, SHA55338a7b. The existing enclosing-size expansion rule is instantiated at974848941, and the disk minimum is974848941+763917591+64MiB=1805875396. The expanded-byte sum covers all ZIP entries, including unselected entries. The10000-entry cap,64MiB proof-member cap, exact560416578-byte runtime exception, canonical path/type checks and encryption rejection remain unchanged. The new archive prefix and CRC values remain unobserved until a future exact provider copy.')
finding(6,'Member resolution admits only the603 fixed bodies',[
 'provider/copy_original631_selected301.py: member_name, copy_selected_member, copy631'],
 'The whole downloaded ZIP must match its exact size and digest before ZIP inspection. Every directory entry is checked for canonical relative naming, uniqueness, permitted regular/directory type and absence of encryption. Each reviewed suffix must resolve uniquely and all selected members must share one observed archive prefix. Only602 proof bodies and the one exact runtime ZIP body are opened; the runtime exception does not apply to any other member. Per-member and total streamed byte limits, final digests, readonly mode and postwrite rehashes remain explicit.')
finding(7,'Fresh-copy failure paths preserve partial custody',[
 'provider/copy_original631_selected301.py: canonical_local, safe_error, copy631, main',
 'provider/historical_inventory_downloader.py'],
 'The work directory must be new, canonical, free of symlink ancestry and disjoint from packet inputs. Copy destinations use exclusive creation and are never overwritten. The fixed historical downloader is reused unchanged with one attempted exact artifact download; its existing incomplete-download policy is retained. A copy failure preserves the completed ZIP, selected files, partial member manifest and failure receipt. Error reporting retains the existing redaction of network exception details. Eight utility bodies and the complete downloader identity match the previously reviewed executed baseline.')
finding(8,'Provider receipts are checked against actual copied files',[
 'controls/run_new_targets.py: verify_providers and inspect_pairs','controls/target_plan.json',
 'controls/provider_inputs/original631.json','controls/provider_catalog.json'],
 'The harness checks the provider script and all input pins, exact receipt field types/values, zero execution counters and the same job identity. It compares all301 observed member rows with the ordered catalog, verifies first-observed prefix/CRC metadata, and rehashes the exact readonly602-file inventory. The runtime archive must have the same original archive prefix and exact pinned identity. The plan requires603 opened bodies and763917591 copied bytes, distinct from203501013 proof bytes. All provider inputs, receipts and saved runtime are checked again after the target loop.')
finding(9,'The exact remaining cohort is 17 targets and 84 audits',[
 'controls/target_plan.json','provider/original631_target_plan.json',
 'controls/source/','controls/run_new_targets.py: validate_authority'],
 'The first remaining module is the reviewed 7c7989 direct-proof repair of failed a0aa. Its module, imports, five-body count, public audit names, options and source filename match old target2. Every record for old631 targets3 through18 is literal; their order is unchanged. All 17 source files, direct imports and 84 audit names match the plan, totaling235178 source bytes. No accepted module is scheduled as a compile/checker target. Later mathematical sources are absent, and the saved runtime is not a Lean target.')
finding(10,'Fresh staging contains only exact accepted inputs and new sources',[
 'controls/run_new_targets.py: canonical, copy_new, inspect_sources, run, main'],
 'All packet, provider, runtime and output roots must be canonical and disjoint. The new work directory is fresh. Exactly602 accepted source/object files are copied and their inventory is checked before the17 new sources are added. Each new source is size/hash/import checked, copied readonly, and its target object must be absent. Existing target receipts or objects prohibit a new attempt. The staged accepted sources and objects are never passed as compile or kernel-replay targets.')
finding(11,'Each target requires verified same-run predecessors',[
 'controls/run_new_targets.py: inspect_pairs, inspect_sources, inspect_completed, tools_unchanged, run'],
 'Before each target, the harness rehashes all accepted inputs, all new sources, tools, builder and completed predecessor objects. The completed prefix length must equal the target index. Every new predecessor is admitted only after its original compile, same-object checker and audit verification, then retained readonly. Memory is checked before each invocation. Post-target and final checks repeat the input/source/tool/predecessor bindings; unattempted target objects must remain absent. No earlier accepted input is rebuilt or replayed.')
finding(12,'Original success requires both native stages and exact audits',[
 'controls/run_new_targets.py: original_receipt and verify_success',
 'controls/trusted_build.py','controls/target_plan.json'],
 'The trusted builder is unchanged and pinned. The harness binds the original module/source/object/runtime identities, exact compile command with -j1, and official kernel replay command for the same module. Both step exit codes must be integer zero. Source snapshot and original logs are checked against the original receipt; exact expected audit names must appear once with only the inherited allowed axiom set. This future success path does not itself append catalog authority. No claim about actual current compilation or audits is made by this static review.')
finding(13,'The first failed or incomplete target stops the batch',[
 'controls/run_new_targets.py: run exception and finally paths'],
 'The active-target record and batch report are written before the single builder call. A failed or missing original receipt stops the target loop; no retry is present. The successful prefix, active receipt when available, logs, objects and partial state remain. Final provider/staging checks can downgrade the status if a bound input changed. A complete batch requires exactly17 original targets and84 audits, while any partial prefix remains subject to Root intake. The code makes no automatic acceptance or global theorem claim.')
finding(14,'Runtime restoration consumes the same copied ZIP',[
 'controls/restore_runtime36.py: restore and main','controls/run_new_targets.py: run',
 'controls/target_plan.json: runtime and providers'],
 'The runtime consumer does not download another archive. It checks the same current-job provider receipt, exact saved runtime relative path, historical archive suffix, common prefix, observed CRC, readonly mode, size and SHA. The plan binds original631 transport while retaining the original runtime artifact17860608186/run51818078399 identity. Before and after installation, the provider receipt and runtime ZIP remain hash-bound. The harness subsequently checks that this exact receipt and ZIP supplied its runtime restoration.')
finding(15,'Pinned installation and installed inventory checks remain literal',[
 'controls/restore_runtime36.py: restore','controls/install_runtime36.py',
 'controls/historical_inventory_downloader.py','controls/target_plan.json: runtime'],
 'The complete installer and downloader bytes are unchanged from the reviewed executed631 baseline. Restoration requires a fresh runtime root and retains the existing disk/tmpfs checks. It invokes only the pinned installer through Python isolation, with tokens removed and the existing1200-second installer timeout. The resulting receipt must report no proof/tool/network execution and exactly5116 manifest entries,5118 installed entries and1829387837 regular-file bytes. Manifest, Lean binary and checker binary hashes remain exact. This is retained installation logic, not an installer execution by the reviewer.')
finding(16,'All native resource guards are unchanged',[
 'controls/target_plan.json: resources','provider/original631_target_plan.json: resources',
 'preparation/execution_delta.json','controls/trusted_build.py','controls/validate_static.py'],
 'The complete resource dictionary equals the executed631 dictionary: 8589934592-byte address-space cap,1200-second CPU and wall limits, one CPU slot, Lean -j1 and4000000 heartbeats. The pre-install memory/tmpfs/disk guards and pre-build8858370048-byte available-memory guard are literal. Trusted builder, static preflight, installer, downloader and action pins are exact unchanged files. Only the artifact-specific transport size and its derived disk requirement change. No measured performance benefit for the proof repair is inferred.')
finding(17,'Workflow activation remains a single reserved branch and attempt',[
 'controls/workflow.template.yml.txt','controls/action_pins.json'],
 'The inactive workflow has the exact reserved632 push branch and a matching repository/ref/run_attempt==1 job guard. Checkout uses the exact triggering SHA, depth1 and no persisted credentials. Actions remain pinned to the same commit IDs; permissions are contents:read and actions:read. The concurrency setting does not cancel an active run. This reviewer has created no workflow, candidate commit, ref or run. Final candidate authentication and any single activation remain Root-owned.')
finding(18,'Execution order and sparse packet paths are complete',[
 'controls/workflow.template.yml.txt','controls/controls_manifest.json',
 'preparation/sparse_checkout_attachment_readback.json','controls/validate_static.py'],
 'The full workflow orders static preflight, exact original631 copy, saved-runtime restoration and the17-target harness before always-run retention. Each step names the matching fixed script, plan/spec/manifest hash and work root. Both actual sparse-checkout sibling prefixes are present. All66 sparse sibling files have exact current bytes and agree with the packet map. The unchanged preflight source authenticates the declared inputs and ASTs before any provider/tool execution. Timeout values and shell pipefail handling remain literal.')
finding(19,'Only the new enclosing ZIP is excluded from upload',[
 'controls/workflow.template.yml.txt','preparation/upload_exclusion.json'],
 'There is exactly one negative upload entry: p196_native632_original631_copy301/P196_Original631_52021080606.zip under runner.temp. The copied602 proof files, saved runtime ZIP, provider receipts/manifests, runtime evidence, all new original target evidence, controls and partial outputs remain included. The exclusion changes upload selection only; it does not delete the downloaded ZIP or permit another acquisition. Always-run upload, compression0, hidden-file inclusion and90-day retention remain unchanged.')
finding(20,'Complete forward and inverse deltas match the executed baseline',[
 'provider/source_delta.json','preparation/execution_delta.json',
 'provider/history/copy_original630_selected300.py','provider/evidence/original_candidate_binding.json'],
 'Independent line comparison accounts for all82 provider,42 harness,10 runtime and32 workflow changed lines. Each declared before/after line matches, full forward application recovers current bytes, and full inverse recovers the actual executed631 bytes. The old four bodies are authenticated against the complete Root202 candidate file map. All12 current provider functions,17 harness functions,7 runtime functions and the complete workflow were read. Eight unchanged provider utilities and five unchanged execution/control files are byte-identical; no subject code was imported or run.')
finding(21,'Actual ancestry is64 inherited workflows plus one new632',[
 'controls/inherited64_workflow_inventory.json',
 'preparation/root_authority/actual_base64_workflow_inventory.json',
 'preparation/root_authority/executed631_candidate_binding.json'],
 'The base is accepted636 commit0a5fcaf3/treef9f56298, not the earlier execution parent. All64 inherited workflow path/Git/size/type rows match Root supplied actual-base evidence. The prior63 inventory is an exact subset, and its sole added entry is the actual executed631 workflow with the correct full-body Git hash. No632 workflow exists in that base. The expected candidate total is65. Existing trigger-body authority is adopted from complete prior Root reviews plus the newly read631 workflow; no fresh remote tree or trigger scan is claimed by Cap. Root retains the final actual-candidate gate.')
finding(22,'Complete source-review authority is attached without new proof credit',[
 'controls/adopted_peers/target_01_repair_cap_peer.json',
 'controls/adopted_peers/target_01_prior_cap343.json',
 'preparation/adopted_source_peer/COMPLETE_PEER_MAP.json',
 'controls/source/RootEightPhaseFortyThreeTwoLateZero.lean'],
 'The exact Cap95 repair report and complete original Cap343 report are attached. The repaired14284-byte source matches SHA7c7989 and computed Git08e543dc. The prior proof review established only two direct Nat cancellation/simplification replacements, with all five headers, three predicates/audits and four other bodies unchanged. Accepted636 supplies the exact10c4 dependency through Root single-original intake. The repair remains uncompiled; this control review does not repeat or enlarge its mathematical review. Historical source authorship and prior authority remain separately identified.')
finding(23,'The complete frozen packet and all current executable pins match',[
 'COMPLETE_RECOVERY_MAP.json','LOCAL_BINDING.json','provider/SECTION_MANIFEST.json',
 'controls/SECTION_MANIFEST.json','preparation/SECTION_MANIFEST.json'],
 'All96 packet files totaling5377367 bytes were fully read and matched against their complete map texts and exact identities. The5810380-byte map and42847-byte binding match the supplied frozen pins. All current provider, specification, harness, runtime, plan, workflow and controls-manifest pins match the fixed handoff and their embedded hash references. The reviewer saved exact current execution texts and complete deltas in the peer packet. No subject file was changed. All counts describe local complete-byte checks, not remote publication or native acceptance.')
finding(24,'Review boundaries and observation limits are explicit',[
 'adopted_native631_full_review.json','adopted_native631_root_gate.json',
 'adopted_executed631_actual_candidate.json','validation.json'],
 'The full prior Cap2847 report with24 execution-path findings, Root1699 static gate and Root202 actual executed-candidate authority are adopted by exact complete text. Current independent validation passes2854 checks in one completed run; no source/control correction is requested. The current archive prefix and CRC remain unobserved, all old consoles remain closed, and no provider/payload/installer/compiler/checker/ref call occurred. Author validation counts are reported separately and not relabeled as independent checks. The selected source repair, overall batch and all later mathematical sources acquire no native acceptance from this report.')
assert v['status']=='PASS' and v['checks']==2854 and len(findings)==24
for f in findings:
 for key in ('title','finding'):
  f[key]=re.sub(r'\b(exactly|all|All|The|the|Only|only|with|and|from|before|after|requires|totaling|passes|readonly|original target|ordinal)(?=\d)',r'\1 ',f[key])
  f[key]=f[key].replace('64MiB','64 MiB').replace('compression0','compression 0')
report={
 'schema':'p196-native632-complete-independent-control-peer/v1',
 'date':'2026-12-23','author':'environment_recovery','reviewer':'left_cap_formalization',
 'status':'PASS_COMPLETE_STATIC_SOURCE_API_EXECUTION_PATH_REVIEW_NATIVE_UNEXECUTED',
 'source_correction_required':False,
 'author_map':fixed['author_map'],'author_binding':fixed['author_binding'],
 'fixed_execution_inputs':{n:pin(P/n) for n in [
  'provider/copy_original631_selected301.py','provider/copy631_spec.json',
  'controls/run_new_targets.py','controls/restore_runtime36.py',
  'controls/workflow.template.yml.txt','controls/target_plan.json','controls/controls_manifest.json']},
 'scope':fixed['scope'],'authority':fixed['authority'],'artifact':fixed['artifact'],'candidate':fixed['candidate'],
 'complete_read_scope':load(O/'source_read_scope.json'),
 'full_predecessor_adoption':{
  'complete_Cap2847':pin(O/'adopted_native631_full_review.json'),
  'complete_Root1699':pin(O/'adopted_native631_root_gate.json'),
  'complete_actual_Root202':pin(O/'adopted_executed631_actual_candidate.json'),
  'complete_reports_read':True,'unchanged_execution_mechanisms_adopted_by_exact_identity':True},
 'repair_review':{
  'full_current_Cap95':pin(O/'adopted_7c798_repair_review.json'),
  'full_original_Cap343':pin(O/'adopted_original_a0aa_cap343.json'),
  'source_sha256':'7c7989f3f34d36661cb0230f2072193dff4874584214a5dc757aa7cedcccec87',
  'source_bytes':14284,'complete_reports_adopted':True,
  'native_status':'UNCOMPILED_REPAIR_PENDING_NEW_ORIGINAL',
  'independence':'The current repair and provider/control delta were authored by Env. Cap reviews their exact changes independently. This gate adopts older mathematical reports and gives no additional proof credit to Cap-authored historical suppliers.'},
 'independent_validation':{
  'checks':v['checks'],'passed':v['passed'],'failed':v['failed'],
  'groups':v['groups'],'record':'validation.json','completed_runs':1,
  'source_inverse_counts':v['source_inverse_counts'],'reviewer_adapter_failures':[],
  'author_validation_count_separate':3886},
 'complete_execution_path_findings':findings,
 'resources':load(P/'controls/target_plan.json')['resources'],
 'ancestry_evidence':{
  'base_commit':'0a5fcaf3cc16fe04a7c3813cccda0d068c2caf09',
  'base_tree':'f9f56298af4ff5f00120c81f63f0281595c611be',
  'inherited_workflows':64,'expected_total_after_one_new_workflow':65,
  'complete_root_actual_inventory':pin(O/'actual_ancestry_evidence.json'),
  'remote_read_by_reviewer':False,'final_candidate_gate_owner':'Root'},
 'native_status':{'accepted_authority':636,'current632_execution':False,
  'current_repair_accepted':False,'batch_accepted':False,'automatic_catalog_append':False},
 'observation_limits':[
  'Archive prefix, CRC and downloaded contents remain unobserved in this review.',
  'All original consoles remain closed; only already supplied Root acceptance/candidate metadata was reused.',
  'No runtime, provider, source proof, original intake or accepted object was executed or reassessed.',
  'Actual candidate creation, final tree/ref checks, activation and original intake belong to Root.',
  'The exact boolean False receipt field is a disclosed new input shape, not a whole-batch acceptance.'],
 'execution':v['execution']}
(O/'review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'report':pin(O/'review.json'),'checks':v['checks'],'findings':len(findings)},indent=2))
