"""Bind the observed tree-only correction without importing execution code."""
from common import *
BEFORE=BASE/'native629'
old_map=read_json(BEFORE/'COMPLETE_RECOVERY_MAP.json')
require(identity(text(BEFORE/'COMPLETE_RECOVERY_MAP.json'))['sha256']=='4ba364d5f675c3a6c47e88425c90502978db3d467742e42c04477917207bdc4f','Preserved complete first draft')
old_manifest=read_json(BEFORE/'controls/controls_manifest.json')
new_manifest=read_json(ROOT/'controls/controls_manifest.json')
old_rows={r['path']:r for r in old_manifest['files']}
new_rows={r['path']:r for r in new_manifest['files']}
require(set(old_rows)-set(new_rows)=={'inherited62_workflow_inventory.json'},'Only erroneous inventory removed')
require(set(new_rows)-set(old_rows)=={'inherited61_workflow_inventory.json'},'Only corrected inventory added')
unchanged=[]
for name in sorted(set(old_rows)&set(new_rows)):
 require(old_rows[name]==new_rows[name],'Unchanged execution manifest row:'+name)
 require((BEFORE/'controls'/name).read_bytes()==(ROOT/'controls'/name).read_bytes(),'Literal control input:'+name)
 unchanged.append({'path':name,**identity((ROOT/'controls'/name).read_bytes())})
provider=[]
for name,value in old_map['sections']['provider']['files'].items():
 require(value.encode()==(ROOT/'provider'/name).read_bytes(),'Literal complete provider:'+name)
 provider.append({'path':name,**identity(value)})
old_workflow=text(BEFORE/'controls/workflow.template.yml.txt')
new_workflow=text(ROOT/'controls/workflow.template.yml.txt')
old_hash=identity(text(BEFORE/'controls/controls_manifest.json'))['sha256']
new_hash=identity(text(ROOT/'controls/controls_manifest.json'))['sha256']
require(old_workflow.count(old_hash)==1 and new_workflow.count(new_hash)==1,'One manifest literal')
require(old_workflow.replace(old_hash,new_hash)==new_workflow,'Only workflow manifest literal changed')
require(new_workflow.replace(new_hash,old_hash)==old_workflow,'Exact inverse to sealed workflow')
current=read_json(ROOT/'controls/inherited61_workflow_inventory.json')
observed=read_json(ROOT/'preparation/root_authority/actual_base61_workflow_inventory.json')
require(current['files']==observed['files'] and len(current['files'])==61,'Exact Root observed61')
require('.github/workflows/ffba-target-pairs-native628.yml' not in {r['path'] for r in current['files']},'Do not reintroduce628')
for name in ['run_new_targets.py','restore_runtime36.py','target_plan.json']:
 require((ROOT/'controls'/name).read_bytes()==(BEFORE/'controls'/name).read_bytes(),'Primary executable/plan literal:'+name)
record={
 'schema':'p196-native629-actual-base-ancestry-correction/v1',
 'status':'COMPLETE_NARROW_METADATA_CORRECTION_STATIC_ONLY',
 'observed_problem':'The first author draft conflated the separately executed628 commit parent with the workflow tree of fixed accepted628 base1a2dbb05. Root read the exact base contents and found61, not62, workflows.',
 'actual_base':{'commit':AUTHORITY_COMMIT,'root_observation':identity(text(ROOT/'preparation/root_authority/actual_base61_workflow_inventory.json')),'inherited_workflows':61,'after_one_new629_workflow':62,'executed628_workflow_inherited':False},
 'preserved_first_draft':{'local_path':str(BEFORE),'map':identity(text(BEFORE/'COMPLETE_RECOVERY_MAP.json')),'binding':identity(text(BEFORE/'LOCAL_BINDING.json')),'old_inventory':identity(text(BEFORE/'controls/inherited62_workflow_inventory.json')),'native_or_ref_action':False,'remote_author_publication':False},
 'corrected_inventory':identity(text(ROOT/'controls/inherited61_workflow_inventory.json')),
 'execution_consumption':'validate_static.py checks manifest-listed file bytes and hashes but does not interpret inherited workflow counts. The provider, run harness, runtime consumer and target plan do not read this inventory.',
 'manifest_delta':{'before':identity(text(BEFORE/'controls/controls_manifest.json')),'after':identity(text(ROOT/'controls/controls_manifest.json')),'removed_row':old_rows['inherited62_workflow_inventory.json'],'added_row':new_rows['inherited61_workflow_inventory.json'],'all_other_rows_literal':True},
 'workflow_delta':line_inverse(old_workflow,new_workflow),
 'unchanged_control_files':unchanged,'unchanged_provider_files':provider,
 'scope_resources_and_inputs_unchanged':{'targets':25,'audits':105,'accepted_pairs':293,'provider':'0e73c2de478df489c19bdefeb9d5f743a6616c5184e6c1fe810dd1c71384e617','harness':'181bc3399d12cad71b76ba67a5ad4af4b9c51ddc5164a0a27cc373909940eb55','runtime':'ab9a4b15d8a59427e1ed03b5c11a98f85b1371262e021543ed3845590452e54a','plan':'28f97e541e53c43529fbdf9f89466d95f8fd14a175858e1a5505cbc8b938a41d'},
 'peer_boundary':'The original complete Cap2291 report is preserved. Its previous ancestry conclusion is qualified by this observed61 correction. A separate exact metadata delta review is required; no execution or proof decision changed.',
 'subject_execution':False,'native':False,'ref':False,'remote_publication':False}
put('preparation/ancestry_correction.json',record)
print(js({'unchanged_control_inputs':len(unchanged),'unchanged_provider_files':len(provider),'workflow_changed_lines':len(record['workflow_delta']['edits']),'correction':identity(text(ROOT/'preparation/ancestry_correction.json'))}))
