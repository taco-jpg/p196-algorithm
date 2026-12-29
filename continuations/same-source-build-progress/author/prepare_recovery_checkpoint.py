import copy,datetime,json,pathlib,sys
sys.path.insert(0,'/workspace/p196-root301-work')
from p196_io import ROOT,identity,encode,save
from git_objects import git,write_blob,make_tree,list_tree,create_commit
oldhead='0d45a23514320aaae901701b9930b3e2451ded50'
out=ROOT/'recovery-next/progress-source-api';out.mkdir(parents=True,exist_ok=True)
old=json.loads((ROOT/'recovery-next/previous-tree.json').read_bytes())
oldindex=json.loads((ROOT/'artifact-index-0d45.json').read_bytes());index=copy.deepcopy(oldindex)
entries=copy.deepcopy(old);cp=json.loads((ROOT/'checkpoint-0d45.json').read_bytes())
assert cp['artifacts']==oldindex
for path,pin in oldindex.items():assert old[path]['sha']==pin['git_blob']
def add(path,raw):
    pin=identity(raw)
    if path in index:assert index[path]==pin,path
    if path in entries:assert entries[path]['sha']==pin['git_blob'],path
    index[path]=pin;entries[path]={'mode':'100644','type':'blob','sha':write_blob(raw)}
def addfile(path,local):add(path,pathlib.Path(local).read_bytes())
def adddir(prefix,local):
    for p in sorted(pathlib.Path(local).rglob('*')):
        if p.is_file():addfile(prefix+'/'+p.relative_to(local).as_posix(),p)
for name in ['failed-full-peer-review.json','failed-full-peer-evidence-index.json','failed-full-peer-evidence-part0.json','failed-full-peer-evidence-part1.json','failed-full-peer-evidence-part2.json','failed-full-Root-own-checks.json','failed-full-Root-DATA-adoption.json']:
    addfile('native-original-custody/failed-full-133a/'+name,ROOT/name)
adddir('accounting/C43-single-readme',ROOT/'accounting-C43')
adddir('docs-instantiation/current-full-fourteen-values',ROOT/'docs32/current-source')
for d in ['draft-stale-fixture','draft-premature-fixture-launch']:
    adddir('docs-instantiation/current-full-fourteen-values/history/'+d,ROOT/'docs32'/d)
for name in ['build_docs32_current.py','seal_docs32_source.py','docs32/failed-fixture-observation.json','docs32/run_fixtures.cjs','docs32/run_fixture_process.py']:
    addfile('docs-instantiation/current-full-fourteen-values/author/'+name.replace('/','-'),ROOT/name)
adddir('continuations/same-source-build-progress',ROOT/'native-continuation')
for name in ['prepare_native_continuation.py','review_native_continuation.py','bind_native_controller.py','host_native_controller.py','git_objects.py','prepare_recovery_checkpoint.py']:
    addfile('continuations/same-source-build-progress/author/'+name,ROOT/name)
adddir('intake/main28-actual-ancestry-and-growing-words',ROOT/'Main28')
adddir('checkpoint-preparation/unpublished-local-progress-source',ROOT/'recovery-next/progress-source')
addfile('checkpoint-history/'+oldhead+'/CHECKPOINT.json',ROOT/'checkpoint-0d45.json')
add('checkpoint-history/'+oldhead+'/README.md',git(['cat-file','blob',old['README.md']['sha']]))
native=ROOT/'native-continuation';pin=lambda path:identity((ROOT/path).read_bytes())
cp['previous_checkpoint']={'commit':oldhead,'tree':'9aa97fece8312884df7e06c23edd335f56f8d1ac','checkpoint':pin('checkpoint-0d45.json')}
cp['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
cp['status']='PHYSICAL_MIGRATION_CONTINUES_NATIVE_AND_FINAL_PUBLICATION_PENDING';cp['acceptance_complete']=False
cp['mathematical_status']='P196 UNDECIDED';latest=cp['latest_continuation']
latest.setdefault('recovery_history',[]).append({'previous_head':oldhead,'previous_full_original_custody':latest.get('full_original_custody'),'previous_outstanding':latest.get('outstanding')})
latest['full_original_custody']={'status':'COMPLETE_FAILED_FULL_DATA_INDEPENDENTLY_REVIEWED_ROOT_ADOPTED','DATA':'133a57c1bb1466f95dc61274253054d689a2a635','tree':'8d4b64f597b7934af2737daabd837ea4b3910929','independent_review':pin('failed-full-peer-review.json'),'root_adoption':pin('failed-full-Root-DATA-adoption.json'),'one_original_ZIP_consumed':True,'original_LOG_requests':0,'scope_closed':True,'native_acceptance':False}
latest['accounting_C43']={'status':'ROOT_ACCEPTED_SOURCE_ONLY','source':pin('accounting-C43/SOURCE.json'),'root_review':pin('accounting-C43/Root-review.json'),'root_evidence':pin('accounting-C43/Root-evidence.json'),'actual_final_map':None}
latest['docs32_current']={'status':'COMPLETE_SOURCE_23_CASES_213_CHECKS_ALL14_ACTUAL_VALUES_NULL','source':pin('docs32/current-source/SOURCE.json'),'index':pin('docs32/current-source/INDEX.json'),'fixture':pin('docs32/current-source/fixture-result.json'),'independent_review':None,'actual_instantiation':None,'carrier_whole':pin('docs32/current-source/combined-carrier.template.json'),'hosting_receipt_pending':True}
controller=json.loads((native/'controller-API-preparation.json').read_bytes())
latest['native_continuation_current']={'status':'EXACT_CONTROLLER_CREATED_INDEPENDENT_ACTUAL_REVIEW_PENDING','source':pin('native-continuation/SOURCE.json'),'binding':pin('native-continuation/derived-binding.json'),'Root_SOURCE':pin('native-continuation/Root-SOURCE-approval.json'),'Root_INPUT':pin('native-continuation/Root-INPUT-approval.json'),'independent_SOURCE':pin('native-continuation/independent-source-review.json'),'authority':pin('native-continuation/authority.json'),'controller':controller['commit'],'tree':controller['tree'],'parents':controller['ordered_parents'],'leaves':36,'all_fresh_replays_required':7492,'accepted_unchanged_required':0,'activation':None,'native_acceptance':False}
latest['Main28_pending']={'source':pin('Main28/SOURCE.json'),'index':pin('Main28/INDEX.json'),'actual_canonical_composition':None,'addition_count':923,'modification_count':1,'deletion_count':0}
latest['outstanding']=['Activate separately approved exact-source compilation-progress continuation; complete all7492 fresh official replays and five audits.','Integrate fixed Main28 and exact maintenance/navigation corrections.','Close current native consumer, Docs32 independent review and Final11 source joins.','Produce and install final exact migration map; regenerate current catalog and authoritative backlog links.','Pass all focused and complete canonical gates; independent final review; publish main with fresh expected-head nonforce update; inspect actual published tree.']
latest['maintenance_navigation_observation']={'canonical':'519f1ffb5a9a4868c71b824c4a32bb43157fd259','reviewer':'568','serotine_event':15846,'four_missing_archive_links_in':'docs/MAINTENANCE.md','correction_pending':True}
cp['artifacts']=dict(sorted(index.items()));cp['recovery_preservation']={'prior_artifact_paths':7787,'current_artifact_paths':len(index),'new_artifact_paths':len(set(index)-set(oldindex)),'removed_prior_artifact_paths':0,'all_prior_tuples_unchanged':True,'native_acceptance':False}
raw=encode(cp);(out/'CHECKPOINT.json').write_bytes(raw);entries['CHECKPOINT.json']={'mode':'100644','type':'blob','sha':write_blob(raw)}
readme=('''# Repository reorganization recovery

P196 remains unresolved. Canonical candidate: `519f1ffb5a9a4868c71b824c4a32bb43157fd259`, tree `018c02a9838fca4323db63120d76270a2e1e3cdc`. This custody branch is not main publication.

Read CHECKPOINT.json / latest_continuation for current state. Earlier evidence remains immutable and historical. Complete failed-run DATA has independent review and Root adoption. Timeout is not proof acceptance. The separately reviewed continuation reuses authenticated compilation artifacts only; all 7,492 fresh official replays and five audits remain mandatory.

Current Docs32 SOURCE passed 23 regression cases and 213 checks; all fourteen actual native fields remain null. C43 accounting source is accepted. Fixed Main28 research intake is prepared. Four observed maintenance archive links remain open.

Root301 owns canonical/main/recovery and finite execution grants; assembly fence26 and transport fence28 apply. Never modify Automation_a15a4b0f9740819180b231eff52adb6a. Other research remains on owned branches.

Native verification, final consumer/documentation closure, exact migration map, catalog/reference/reproduction gates, independent final review, main publication and published-tree inspection are outstanding. No completed reorganization is claimed.
''').encode()
(out/'README.md').write_bytes(readme);entries['README.md']={'mode':'100644','type':'blob','sha':write_blob(readme)}
tree=make_tree(entries);assert list_tree(tree)==entries
for path,entry in old.items():
    if path not in ('CHECKPOINT.json','README.md'):assert entries[path]==entry,path
parents=[oldhead,'133a57c1bb1466f95dc61274253054d689a2a635',controller['commit']]
commit=create_commit(tree,parents,'Preserve current migration source, exact native continuation, and fixed research intake')
intent={'schema':'p196.root301.recovery-publication-intent.v1','branch':'p196-custody/reorganization-recovery-3e1fb6659c2e','expected_head':oldhead,'commit':commit,'tree':tree,'parents':parents,'checkpoint':identity(raw),'README':identity(readme),'old_artifacts':7787,'current_artifacts':len(index),'all_prior_artifacts_preserved':True,'main_updated':False,'native_acceptance':False,'activation':None}
(out/'publication-intent.json').write_bytes(encode(intent));(out/'artifact-index.json').write_bytes(encode(index))
print(json.dumps(intent,sort_keys=True),flush=True)
