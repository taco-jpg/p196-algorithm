#!/usr/bin/env python3
"""Close source/control metadata, not an executable foundation preparation."""
from pathlib import Path
import ast,hashlib,json
P=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling/native11_foundation_prepare_v1')
C='research/ci/e8_native11_foundation_prepare_v1'
def pin(path,rel=None):
 b=path.read_bytes();return {'path':rel or path.relative_to(P).as_posix(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def write(name,obj):
 p=P/name
 with p.open('x') as f:json.dump(obj,f,indent=2,sort_keys=True);f.write('\n')
 return pin(p)
source=pin(P/'source/hosted_foundation_prepare.py');plan=pin(P/'plan.json');workflow=pin(P/'workflow.yml')
static=json.loads((P/'STATIC_FILES.json').read_text());reconciliation=json.loads((P/'SOURCE_RECONCILIATION.json').read_text())
contract={
 'schema':'e8-native11-foundation-prepare-source-contract-v1',
 'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_NOT_INVOKED',
 'source':source,'plan':plan,'workflow':workflow,'static_inputs':pin(P/'STATIC_FILES.json'),
 'publication_parent':'214f7dcea88ceb3d9529424e7802456962013070',
 'branch':'research/e8-native11-foundation-prepare','workflow_path':'.github/workflows/research-e8-native11-foundation-prepare.yml',
 'execution_scope':[
  'restore: reconstruct exact base243 and actual615 delta from existing opaque parts; verify nonshallow BASE checkout and exact original daff bundle; original dd5 restore plus original b00.recovered only.',
  'prepare: run exact reviewed722595 D3 stage once; original bba then87ff discover and validate80 original passed leaves and emit6 pending source modules; create actual-only staging spec from outputs; invoke exact reviewed72d5 once.',
  'freeze: unchanged catalog --write/--check, explicitly reused104 historical tests only with unchanged tools tree, unchanged unflagged verify.py --changed daff with zero selected modules; freeze recorded source delta into fresh local branch and one-BASE Git v2 bundle.'
 ],
 'actual_input':json.loads((P/'plan.json').read_text())['accepted_input'],
 'target_scope':{'modules':31,'literal_modules':23,'proof_modules':8,'printed_endpoints':14,
  'order':'22 exact literal chunks; original-name facade; unchanged Tree4; unchanged Production4; actual five D3 group summaries; actual final D3 summary',
  'data4_literal_endpoints':0,'d3_total':78964,'d3_parameter':'NeutralNineCap.EightBulkDepthChainProduction.D2Inverse',
  'd4_source_leaf_targets':0,'all_new_targets_uncompiled':True,'new_acceptance_claimed':False},
 'mutations':{
  'source_checkout':'Fresh YAML-provided nonshallow BASE checkout, changed to exact bundle-only daff commit before staging.',
  'single_existing_source_replacement':'Never-accepted f298 Depth4 literal -> exact e8a facade, only after exact original backup is installed by72d5.',
  'new_paths':'Only actual72d5 writes and research_catalog.OUTPUTS; original inherited source/control/evidence preserved, including failed99 evidence.',
  'git':'Only owned fresh source checkout: local branch/index/commit and bundle creation after validation; no remote writes, refs or publication.',
  'accepted_input':'Restored exact615 tree remains immutable; no b00.main, original receipt rewriting, inherited proof repeat or input-object repair.'},
 'resource_bounds':{'cpu_affinity_count':1,'address_space_bytes':8589934592,'cpu_seconds_per_phase':1200,
  'wall_seconds_per_phase':1260,'external_term_grace_seconds':30,'step_minutes':22,'job_minutes':100,
  'catalog_address_space_bytes':536870912,'verify_address_space_bytes':2147483648,
  'maximum_listed_step_minutes':93,
  'nested_cleanup':'New parent command grants15 seconds after SIGTERM, then5 seconds after SIGKILL. Original nested722595 uses5+5; total parent grace<=20 inside unchanged external30. Phase CPU/wall bounds unchanged.'},
 'source_validation':{
  'catalog_outputs':'Read exact tuple from original research_catalog.OUTPUTS with ast.literal_eval; never alter catalog source.',
  'maintenance_tests':'Reuse original104 PASS receipt7fc31 and exact stdout/stderr only if original/current tools tree7a2212 and tools diff empty. No fresh maintenance-test invocation.',
  'canonical':'Original python3 tools/verify.py --changed daff without report-json; only research checkpoint/CI evidence and catalog outputs may change. Require actual0 selected modules/0 endpoints and PASS.',
  'no_runtime':'No Lean release download, compiler, checker, finite predicate or graph call.'},
 'failure_preservation':[
  'Exclusive phase receipts record original failures; one original first-attempt GitHub API guard before restoration.',
  'Always upload owned evidence, restore action/metadata, full D3 stage, actual staging bundle, stager receipts, source delta, actual commit/bundle/receipt.',
  'Fallback upload only scoped source changes if preparation starts but freeze fails, retaining original failed source backup and partial fresh paths.',
  'Record actual upload ID/digest; final success requires all three phases plus main artifact and receipt artifact success.',
  'No retries, fake completed stager outputs, guessed assembly/source hashes or synthetic original615 receipt.'
 ],
 'preserved_baseline':{'source_sha256':'b9787900f41cb343c357bc438f46ee0389e5fb83222163fcf1f2333eda8c6802',
  'workflow_sha256':'7f878791f615d8e87fcdcb411b7562242ddf2eddf60a22d1595ff7182f0de81c',
  'unchanged_functions':reconciliation['unchanged_function_names'],'exact_source_inverse':True,'exact_workflow_inverse':True},
 'not_performed':{'driver_import_or_invocation':0,'helper_or_stager_invocation':0,'source_assembly_invocation':0,
  'full615_local_restore':0,'compiler_checker_predicate_query_calls':0,'repo_writes':0,'publication_or_activation':0},
 'review_division':{'frontier_audit':'Complete source/plan/YAML transport/resource/process/preservation review.',
  'periodic_gluing':'Actual spec binder and31-target staging/source-validation/freeze ABI against72d5.'}}
contract_pin=write('CONTRACT.json',contract)
direct=[{'source':str(P/'source/hosted_foundation_prepare.py'),'destination':C+'/hosted_foundation_prepare.py',**{k:source[k] for k in ('sha256','bytes')}},
 {'source':str(P/'plan.json'),'destination':C+'/plan.json',**{k:plan[k] for k in ('sha256','bytes')}},
 {'source':str(P/'workflow.yml'),'destination':contract['workflow_path'],**{k:workflow[k] for k in ('sha256','bytes')}},
 {'source':str(P/'STATIC_FILES.json'),'destination':C+'/STATIC_FILES.json',**{k:pin(P/'STATIC_FILES.json')[k] for k in ('sha256','bytes')}}]
for row in static['files']:direct.append({'source':str(P/row['path']),'destination':C+'/'+row['path'],**{k:row[k] for k in ('sha256','bytes')}})
published=json.loads((P/'plan.json').read_text())
inherited=list(published['helpers'].values())+[x['parts_manifest'] for x in published['artifacts'].values()]+[published['source']['bundle'],published['original_intake']['plan']]
mapping=write('PUBLICATION_MAP.json',{'schema':'e8-native11-foundation-prepare-publication-map-v1',
 'status':'SOURCE_ONLY_NO_PUBLICATION','parent_commit':contract['publication_parent'],'direct_files':direct,
 'direct_file_count':len(direct),'direct_file_bytes':sum(x['bytes'] for x in direct),'inherited_exact_descriptors':inherited,
 'opaque_parts':'All base243 parts remain inherited from originalprefix6; all13 actual615 parts/reassembler inherit214f7d; do not reupload or regenerate.',
 'history_contract_review_archive':'Root preserves complete closed source/history packet separately; not an execution input and not included in frozen runner plan.'})
readme='''# Native11 foundation source preparation\n\nThis closed packet is source-only. No driver, restored intake, source assembler, stager, compiler, checker or proof was invoked during preparation.\n\nThe three future phases restore the exact original615 intake, compose already accepted D3 certificates into six pending source modules, and stage/freeze the31-target foundation. The23 literal modules retain zero mathematical endpoints. Tree4, Production4 and the six D3 summaries still require their later strict proof gate.\n\nThe only preexisting source replacement is the never-accepted Depth4 literal f298 with its reviewed e8a facade, after the original is saved byte-for-byte. Original accepted inputs and failed native10 provenance remain intact.\n\n`PUBLICATION_MAP.json` gives exact direct source-to-repository paths. Publish above214f7d to inherit all13 actual615 opaque parts and existing base/runtime-independent metadata controls. The actual source commit, tree, plan and one-BASE bundle are future outputs and are not guessed here.\n\nCLI (each phase once, same fresh hosted roots):\n\n```sh\npython3 research/ci/e8_native11_foundation_prepare_v1/hosted_foundation_prepare.py PHASE --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/research/ci/e8_native11_foundation_prepare_v1/plan.json" --plan-sha256 PLAN_SHA256 --root "$RUNNER_TEMP/e8-native11-foundation-prepare" --source-repo "$GITHUB_WORKSPACE/e8-foundation-prepare-source"\n```\n\nPHASE is `restore`, then `prepare`, then `freeze`. The exact plan digest and unchanged external1260-second TERM/30-second KILL-grace wrapper are in `workflow.yml`. Source validation reuses the historical104-test PASS only with the exact unchanged tools tree; catalog and canonical changed-only checks run on the actual new source snapshot and must select zero proof modules.\n'''
(P/'README.md').write_text(readme)
files=[pin(p) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ('SOURCE_PACKET.json','READBACK.json')]
packet=write('SOURCE_PACKET.json',{'schema':'e8-native11-foundation-prepare-source-packet-v1',
 'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_NOT_INVOKED','source':source,'plan':plan,'workflow':workflow,
 'contract':contract_pin,'publication_map':mapping,'files':files,'file_count':len(files),'bytes':sum(x['bytes'] for x in files),
 'source_or_workflow_execution':0,'new_proof_acceptance':False})
for row in files:assert pin(P/row['path'])==row
readback=write('READBACK.json',{'status':'EXACT_SOURCE_PACKET_READBACK_PASS','packet':packet,'members':len(files),
 'bytes':sum(x['bytes'] for x in files),'driver_imports_or_invocations':0})
print(json.dumps({'source':source,'plan':plan,'workflow':workflow,'contract':contract_pin,'mapping':mapping,'packet':packet,'readback':readback},sort_keys=True))
