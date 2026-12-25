from pathlib import Path
import json,hashlib
base=Path('/workspace/scratch/ffba608bf883');out=base/'provenance/completion36_assembly/draft'
j=lambda a:json.dumps(a,ensure_ascii=False,indent=2)+'\n'
h=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:json.loads((out/p).read_text())
m=read('manifest.json');sv=read('selection_validation.json');checks=[]
def check(n,p):checks.append({'name':n,'passed':bool(p)});assert p,n
prior=json.loads((base/'provenance/completion35_assembly/source35_file_bindings.json').read_text())
for r in prior:
 p=out/'history/completion35'/r['path'];b=p.read_bytes()
 check('Original633 '+r['path'],h(b)==r['sha256'] and len(b)==r['utf8_bytes'])
check('Original633 count',len(prior)==633)
old=read('history/completion35/source_interface_review.json')
oldbindings=[dict(r,path='history/completion35/'+r['path'],adoption_scope='Exact prior35 mathematical/provenance review, retained without reexecution') for r in old['adopted_review_bindings']]
bindings=oldbindings+m['independent_reviews']
for r in bindings:check('Review SHA '+r['path'],h((out/r['path']).read_bytes())==r['sha256'])
coverage=[]
for r in m['targets']:
 oldcov=next((x for x in old['module_review_coverage'] if x['module']==r['module']),None)
 prior_reviews=[] if oldcov is None else [dict(x,path='history/completion35/'+x['path']) for x in oldcov.get('reviews',[])]
 current=[x for x in m['independent_reviews'] if r['module'] in x['modules']]
 if current:
  for rev in current:check('Review binds current '+r['module'],r['source_sha256'] in (out/rev['path']).read_text())
 coverage.append({'module':r['module'],'source_sha256':r['source_sha256'],'source_scope':r['provenance']['scope'],'original_status':r['provenance']['original_completion35_status'],'reviews':prior_reviews+current,'own_successor_gate':'PENDING'})
projection=[{k:r[k] for k in ['module','source_path','target_source_path','source_sha256','source_utf8_bytes','imports','endpoints']} for r in m['targets']]
root_review=read('reviews/root_selection_review.json')
check('Root selected-source review pin',h((out/'reviews/root_selection_review.json').read_bytes())=='3855fe4fabada5d6d6401d49f9c6b0748cf87fbc8824ae4c1e6859b55165cda7')
for name,pin in root_review['bindings'].items():check('Root selection binding '+name,h((out/name).read_bytes())==pin)
root_adoption={'review_path':'reviews/root_selection_review.json','review_sha256':h((out/'reviews/root_selection_review.json').read_bytes()),'checks_path':'reviews/root_selection_checks.json','checks_sha256':h((out/'reviews/root_selection_checks.json').read_bytes()),'passed':375,'scope':'Exact mathematical selection and source metadata; final custody, intake, immutable source transport and controller remain pending.'}
validation={'schema':'p196-completion36-source-data-validation/v1','status':'PASS_LOCAL_SOURCE_SELECTION_AND_PRIOR_HISTORY_FINAL_CONTEXT_PENDING','execution_context':'LOCAL_NODE_AND_PYTHON_TEXT_HASH_METADATA_ONLY','selection_checks':sv['passed'],'history_review_checks':len(checks),'checks':checks,'source_utf8_bytes':sv['source_utf8_bytes'],'modules':24,'endpoints':61,'accepted_pairs':501,'direct_accepted_dependencies':13,'registry_roots':sv['roots'],'accepted_modules_selected':0,'all13_original35_passes_excluded':True,'original_failure_repairs':3,'original_blocked_exact':13,'reviewed_new_sources':8,'all_public_endpoint_headers_complete':True,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'intake_calls':0,'all_selected_native_gates':'PENDING'}
(out/'data_validation.json').write_text(j(validation))
aggregate={'schema':'p196-completion36-source-interface-review/v1','status':'DRAFT_SOURCE_TRANSPORT_AND_INTERFACE_FINAL_CONTEXT_PENDING','reviewer':'/root/left_tail_research','source_revision':1,'execution_context':'LOCAL_NODE_AND_PYTHON_TEXT_HASH_METADATA_ONLY','accepted501_core_sha256':m['accepted501_core_sha256'],'accepted_context':m['accepted_context'],'scope':m['scope'],'manifest_sha256':h((out/'manifest.json').read_bytes()),'registry_sha256':h((out/'registry.json').read_bytes()),'validation_sha256':h((out/'data_validation.json').read_bytes()),'accepted_direct_dependencies':m['accepted_direct_dependencies'],'adopted_review_bindings':bindings,'module_review_coverage':coverage,'source_bindings':projection,'source_packet':{'planned_prefix':'research/checkpoints/ffba-left-tail-verified52/completion36-source-20261224','selected_modules':24,'endpoint_audits':61,'accepted_direct_dependencies':13,'new_roots':5,'roots':sv['roots'],'source_utf8_bytes':sv['source_utf8_bytes']},'source_commit_binding':{'status':'PENDING_ORIGINAL35_CUSTODY_AND_FINAL501_PARENT','actual_tree_readbacks_required':True},'all_selected_proof_checks':'PENDING','p196_decided':False,'limitations':'All mathematical peer reviews are adopted exactly. This draft has no final accepted501 intake publication or original35 custody binding, no compiler/checker/intake execution, and no branch or runtime activation.'}
aggregate['independent_root_selection_adoption']=root_adoption
(out/'source_interface_review.json').write_text(j(aggregate))
(out/'README.md').write_text('# Completion36 fixed mathematical selection\n\n24 modules and61 endpoint audits: three reviewed original35 failure repairs,13 byte-unchanged original35 blocked sources, and eight independently reviewed new sources. All501 accepted modules are excluded from proof execution. The24-source DAG has13 direct accepted imports and five terminal roots.\n\nThe complete633-file frozen35 packet and current source/receipt/log/review lineages are preserved. Current selection and copied-history validation executed locally in Node/Python as text/hash metadata only. Historical context labels remain unchanged inside prior packets.\n\nFinal original35 artifact custody, metadata-recovery bindings, the reviewed501 intake publication, and actual immutable source-tree binding remain pending. No theorem, checker, intake adapter, accepted object or numeric query was executed during assembly. The optional toolchain exporter is a separate controller-output proposal, not a selected mathematical module.\n')
files=[{'path':p.relative_to(out).as_posix(),'sha256':h(p.read_bytes()),'utf8_bytes':p.stat().st_size} for p in sorted(out.rglob('*')) if p.is_file() and p.name!='inventory.json']
(out/'inventory.json').write_text(j({'schema':'p196-completion36-source-draft-inventory/v1','status':'DRAFT_FINAL_CONTEXT_PENDING','files':files,'file_count_excluding_inventory':len(files)}))
final=[{'path':p.relative_to(out).as_posix(),'sha256':h(p.read_bytes()),'utf8_bytes':p.stat().st_size} for p in sorted(out.rglob('*')) if p.is_file()]
(base/'provenance/completion36_assembly/draft_file_bindings.json').write_text(j({'status':'LOCAL_EXACT_DRAFT_NO_IMMUTABLE_PUBLICATION','files':final}))
print(j({'selection_checks':sv['passed'],'history_review_checks':len(checks),'file_count':len(final),'utf8_bytes':sum(r['utf8_bytes'] for r in final),'aggregate_sha256':h((out/'source_interface_review.json').read_bytes()),'validation_sha256':h((out/'data_validation.json').read_bytes())}))
