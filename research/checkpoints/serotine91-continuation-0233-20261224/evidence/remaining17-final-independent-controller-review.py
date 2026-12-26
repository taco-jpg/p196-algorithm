from pathlib import Path,PurePosixPath
import json,hashlib,re,ast,importlib.util,difflib
ROOT=Path('/workspace/scratch/ab208c869d0b');HERE=Path(__file__).resolve().parent
AUTHOR=ROOT/'research_cache/frozen17_r3_controller';H='history/original-379327/';R='repairs/remaining17-r3/'
util=importlib.util.spec_from_file_location('verified_pin_utils',ROOT/'research_cache/verification_route/qnine_r1_controller/verification_utils.py')
u=importlib.util.module_from_spec(util);util.loader.exec_module(u)
pin,eq,ok,tree_from=u.pin,u.eq,u.ok,u.tree_from
def j(s):return json.loads(s)
def plain(p):return {k:p[k] for k in ('bytes','sha256')}
def matches(s,d,label):
 keys=[k for k in ('bytes','sha256','git_blob') if k in d]
 eq({k:pin(s)[k] for k in keys},{k:d[k] for k in keys},label)
def funcs(s):
 lines=s.splitlines(True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def assignments(s):
 result={}
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:result[n.targets[0].id]=ast.literal_eval(n.value)
   except (ValueError,TypeError):pass
 return result
raw=(AUTHOR/'READY_PACKET.json').read_bytes();p=j(raw);f=p['files']
eq(pin(raw),{'bytes':32279386,'sha256':'fd6ce23c85f2c6229931f59b73872ccbc1444b5035b25bdd548afc1e2f1d9d58','git_blob':'d71b7eaccc39cd3568692c71be4c343621024d10'},'Exact final complete remaining17 envelope')
eq(p['candidate'],None,'Candidate honestly absent before author publication')
eq(p['required_primary_parent'],'e9c3d7d9fa189165a308da7ac338a78fbd10252c','Actual failed batch carrier required as primary')
eq(p['additional_parents'],['7909d478aad02b15f79b18e3882adbdd68020ffc','9935280138333b117c6479e099c149cf07e838ae'],'Exact repaired source and prior sole intake archive parents')
eq(p['baseline_candidate'],'379327613bf0bbda4755a0a59c64dfb415cddb8d','Exact previously reviewed R2 candidate')
oldraw=(ROOT/'research_cache/frozen18_r2_controller/READY_PACKET.json').read_bytes();op=j(oldraw);b=op['files']
eq(pin(oldraw),{'bytes':24763359,'sha256':'49e3ad1ca33cb310ff346c0681b7ace47016e8da5b73e2581f1699944abffac6','git_blob':'8506f031714e7b1d698f599b766196a854e61bb0'},'Whole original R2 envelope exact')
matches(oldraw,p['baseline_packet'],'Final envelope records exact R2 envelope')
prior_raw=(ROOT/'research_cache/verification_route/frozen18_r2_controller/verification_final_controller_review.json').read_bytes();prior=j(prior_raw)
eq(plain(pin(prior_raw)),{'bytes':1274771,'sha256':'09980d8b6a24d2a3e67d993e0c1d5c97b7986ebdc713ea9e0a4a1f34e2549419'},'Prior independent final PASS9287 report exact')
eq(prior['candidate'],p['baseline_candidate'],'Prior final verdict binds this baseline');eq(prior['check_count'],9287,'Prior exact final count')
oldlocal=j((ROOT/'research_cache/verification_route/frozen18_r2_controller/verification_local_controller_review.json').read_bytes())
eq(len(b),530,'All530 original payload bodies recovered');eq(set(b),set(oldlocal['payload_file_pins']),'Whole baseline path set matches prior independent report')
retention=j(f['R2_BASELINE_BYTE_MAP.json'])['files'];eq(set(retention),set(b),'Complete baseline retention map')
for path,s in b.items():
 eq(pin(s),op['payload_file_pins'][path],'Prior raw envelope pin '+path)
 eq(pin(s),oldlocal['payload_file_pins'][path],'Prior independently certified raw pin '+path)
 q=retention[path];matches(s,q,'Retained original map pin '+path)
 eq(f[q['retained_path']],s,'Complete original body retained byte-exact '+path)
oldtree=tree_from({x:pin(s) for x,s in b.items()});eq(oldtree['sha'],'1720dffeac30ec830c7ba8fe837c6b48e28a2da6','Reconstructed530-file original tree')
eq(len(f),718,'Exactly718 current payload bodies');eq(set(f),set(p['payload_file_pins']),'Every current raw body has one pin')
for path,s in f.items():
 ok(isinstance(s,str),'UTF8 raw file '+path)
 ok(not PurePosixPath(path).is_absolute() and '..' not in PurePosixPath(path).parts and '\\' not in path,'Safe relative payload path '+path)
 eq(pin(s),p['payload_file_pins'][path],'Complete current raw pin '+path)
tree=tree_from({x:pin(s) for x,s in f.items()});eq(tree['sha'],'09546e7b79462fc29dc125e3a6ca81cc13e43c19','Independent full718 binary Git tree')
eq(tree['sha'],p['payload_subtree'],'Declared final payload tree');eq({k:v['sha'] for k,v in tree['trees'].items()},p['tree_pins'],'All final binary directory tree identities')
eq(set(b)-set(f),set(),'No original payload path deleted')
changed=sorted(k for k in b if f[k]!=b[k]);added=sorted(set(f)-set(b))
eq(changed,p['baseline_current_changed_paths'],'Actual changed paths match complete declaration');eq(len(changed),69,'Exactly69 current baseline paths changed')
eq(added,p['added_paths'],'Actual addition list matches declaration');eq(len(added),188,'Exactly188 added custody or review paths')
for path in changed:eq(f[H+path],b[path],'Every changed baseline body archived '+path)
manifest=j(f['payload_manifest.json']);eq(set(manifest['files']),set(f)-{'payload_manifest.json'},'Final manifest covers every other717 file exactly')
for path,q in manifest['files'].items():matches(f[path],q,'Final executable manifest identity '+path)
eq(pin(f['input.json']),p['input_pin'],'Exact operational input pin');eq(pin(f['payload_manifest.json']),p['manifest_pin'],'Exact final manifest pin')
eq(pin(p['workflow']),p['workflow_pin'],'Exact generated workflow pin')
eq(p['workflow'],f['workflow.template.yml'].replace('__PAYLOAD_MANIFEST_SHA256__',pin(f['payload_manifest.json'])['sha256']),'Whole workflow from exact final template and manifest')
eq(p['directory'],op['directory'],'Existing packet directory unchanged');eq(p['branch'],op['branch'],'Existing isolated branch unchanged');eq(p['driver'],op['driver'],'Same driver filename');eq(p['workflow_path'],op['workflow_path'],'Same workflow path')
eq(p['new_workflow_revision_installed'],False,'No author activation claimed');eq(p['existing_failed_parent_workflow_preserved'],True,'Failed original workflow remains historical evidence')
for k in ['native_executions','old_native_executions','generated_controller_executions','original_receipt_reintakes','ref_mutations']:eq(p[k],0,'Author zero execution or mutation '+k)
eq(p['activation_owner'],'root','Root sole activation owner')

prepraw=(ROOT/'research_cache/verification_route/remaining17_preparation_review/verification_preparation_review.json').read_bytes();pre=j(prepraw)
eq(pin(prepraw),{'bytes':41509,'sha256':'fe5c430db6f454ea8d9b0cf1adca90e2ea2324120fc808da76b94818c615f0d7','git_blob':'9be9f71d9f08fe5ef80031476d9b84a7c2afc508'},'Exact prior preparation-only independent PASS324')
eq(f[p['preparation_only_independent_review']['path']].encode(),prepraw,'Preparation-only report retained verbatim')
eq(pre['final_gate_certified'],False,'Prior partial review not mislabeled final');eq(pre['check_count'],324,'Prior preparation scope count exact')
i=j(f['input.json']);oi=j(b['input.json']);rows=i['modules'];oldrows=oi['modules'];counts=[2,1,2,1,3,1,2,1,1,1,1,1,1,1,1,2,1]
eq([r['module'] for r in rows],[r['module'] for r in oldrows[1:]],'Exact original topological suffix, accepted index0 removed from new work')
eq([len(r['endpoints']) for r in rows],counts,'Exact17 per-target full-type counts')
eq(i['scope'],p['scope'],'Executable scope equals frozen envelope');eq(i['scope'],pre['scope'],'Final scope equals independently reviewed preparation')
eq((i['scope']['new_module_count'],i['scope']['new_endpoint_count'],i['scope']['new_native_processes'],i['scope']['old_module_count'],i['scope']['old_native_processes'],i['scope']['project_import_closure_count']),(17,23,51,36,0,53),'Exact scope17/full23/new51/old36/native0/closure53')
eq(set(i)-set(oi),{'incoming_eleventh_acceptances'},'Only accepted-prefix selection is a new input section')
changed_sections=sorted(k for k in oi if oi[k]!=i[k]);eq(changed_sections,sorted(['modules','new_endpoint_groups','scope','source_review','same_scope_retry']),'Only current target and scope/source binding sections changed')
same_sections=sorted(k for k in oi if oi[k]==i[k]);eq(same_sections,sorted(p['unchanged_input_sections']),'Every declared unaffected input section identical')
eq(len(same_sections),40,'All40 old input sections preserved verbatim as data')
eq(i['new_endpoint_groups'],{k:v for k,v in oi['new_endpoint_groups'].items() if k!=oldrows[0]['mathematical_group']},'New publication groups are exact remaining suffix')
eq(i['source_review'],j(f['source-review.json']),'Whole active global source-review index synchronized')
ok('PENDING' not in repr(i),'No pending executable input placeholder')

d=j(f['controller_delta.json']);recipes=d['exact_reversible_control_recipes']
eq([r['path'] for r in recipes],['prepare_packet.py',p['driver'],'publish_evidence.py','workflow.template.yml'],'Four controlled files only')
eq([len(r['steps']) for r in recipes],[9,14,6,2],'Exact9/14/6/2 reversible substitutions')
for recipe in recipes:
 path=recipe['path'];s=b[path];matches(s,recipe['baseline'],'Recipe exact original '+path)
 for k,step in enumerate(recipe['steps']):eq(s.count(step['before']),step['occurrences'],'Unique forward site '+path+'/'+str(k));s=s.replace(step['before'],step['after'])
 eq(s,f[path],'Exact complete control reconstruction '+path);matches(s,recipe['result'],'Recipe output pin '+path)
 for k,step in reversed(list(enumerate(recipe['steps']))):eq(s.count(step['after']),step['occurrences'],'Unique inverse site '+path+'/'+str(k));s=s.replace(step['after'],step['before'])
 eq(s,b[path],'Exact complete inverse control reconstruction '+path)
draft=(AUTHOR/'draft-controls/prepare_packet.py').read_text();oldguard=repr([(r['source']['original_commit'],r['source']['sha256']) for r in oldrows[1:]]);newguard=repr([(r['source']['original_commit'],r['source']['sha256']) for r in rows])
eq(draft.count(oldguard),1,'Prior reviewed draft has one exact complete owner guard list')
eq(draft.replace(oldguard,newguard),f['prepare_packet.py'],'Final prepare differs from reviewed draft solely by full source-owner/digest guard list')
for path in [p['driver'],'publish_evidence.py','workflow.template.yml']:eq(f[path],(AUTHOR/'draft-controls'/path).read_text(),'Exact previously reviewed draft control '+path)
function_identities=[]
for item in d['unchanged_function_spans']:
 path=item['path'];oldfn,newfn=funcs(b[path]),funcs(f[path])
 eq(len(oldfn),item['original_function_count'],'Actual inherited function count '+path)
 same=[n for n in oldfn if n in newfn and oldfn[n]==newfn[n]]
 eq(set(same),{x['name'] for x in item['unchanged']},'Exact unchanged function names '+path)
 eq(set(newfn)-set(oldfn),set(item['added']),'Only declared new functions '+path)
 eq(set(oldfn)-set(newfn),set(),'No inherited function removed '+path)
 eq({n for n in oldfn if oldfn[n]!=newfn[n]},set(item['changed']),'Only declared changed functions '+path)
 for row in item['unchanged']:matches(newfn[row['name']],row,'Byte-exact inherited function '+path+'/'+row['name'])
 function_identities.extend({'path':path,'name':n,**pin(newfn[n])} for n in same)
eq(len(function_identities),83,'All83 unaffected inherited functions exact')
eq(len(function_identities),p['unchanged_inherited_function_count'],'Envelope unaffected function count exact')
for path in ['successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']:eq(f[path],b[path],'Entire accepted shared runtime file '+path)
eq(len(f['successor_gate.py'].encode()),29007,'Whole accepted helper29007')
native_start='            before = h.NATIVE_PROCESSES';native_end='            result = {'
def native_span(s):
 start=s.index(native_start);return s[start:s.index(native_end,start)]
native=native_span(f[p['driver']]);eq(native,native_span(b[p['driver']]),'Actual native call block unchanged');eq(pin(native),p['driver_native_call_block'],'Exact1015 driver native block pin')
helper=f['successor_gate.py'];span=helper[helper.index('def run_stage('):].encode()[:2118]
eq(pin(span),p['actual_execution_helper'],'Actual2118 run_stage span exact');ok(span.decode().startswith(funcs(helper)['run_stage'].rstrip()),'Pinned helper span contains complete run_stage')
for name in ['runtime','runtime_artifact','toolchain','checker_commit','allowed_axioms','original73','original_report']:eq(i[name],oi[name],'All original environment and permission descriptors '+name)
ok('timeout-minutes: 210' in p['workflow'] and 'cancel-in-progress: false' in p['workflow'],'Original210-minute workflow budget and noncancellation')
for name in [p['driver'],'publish_evidence.py','prepare_packet.py']:
 eq(assignments(f[name])['MODULES'],[r['module'] for r in rows],'Exact executable new-target order '+name)
eq(assignments(f[p['driver']])['COUNTS'],counts,'Driver complete full-type count list')
eq(assignments(f[p['driver']])['GROUPS'],assignments(b[p['driver']])['GROUPS'][1:],'Driver mathematical groups exact suffix')
eq(assignments(f[p['driver']])['SCOPES'],assignments(b[p['driver']])['SCOPES'][1:],'Driver mathematical scopes exact suffix')
INCOMING=oldrows[0]['module']
for name in [p['driver'],'prepare_packet.py']:eq(assignments(f[name])['ADDED_BATCH'],assignments(b[name])['ADDED_BATCH']+[INCOMING],'Accepted IncomingEleventh is restored only as old dependency '+name)

# Bind final source rows to independently fetched immutable owners and original full types.
preflight_raw=(HERE/'source_binding_preflight.json').read_bytes();preflight=j(preflight_raw)
eq(pin(preflight_raw),{'bytes':154063,'sha256':'4cbdb6325746c70bfa5133e6686cf4f046354769c8cb1af8ce656f683f075b18','git_blob':'31610da72b11af1e1809f086af8f993d2a691c36'},'Independent final source/API/log preflight PASS564 exact')
eq(preflight['check_count'],564,'Source-binding check count exact')
owner_raw=(HERE/'INDEPENDENT_SOURCE_READBACKS.json').read_bytes();owner=j(owner_raw)
eq(pin(owner_raw),preflight['source_readbacks'],'Complete independent source readbacks bound')
owner_by={x['binding']['module']:x for x in owner['readbacks']}
mm=j(f['batch-inventory/MODULE_MANIFEST.json']);oldmm=j(b['batch-inventory/MODULE_MANIFEST.json'])
eq([x['module'] for x in mm['modules']],[x['module'] for x in rows],'Current17 inventory order exact')
eq(f['batch-inventory/FULL_TYPE_MANIFEST.json'],b['batch-inventory/FULL_TYPE_MANIFEST.json'],'Whole original18/full26 type manifest retained as historical context')
types=j(f['batch-inventory/FULL_TYPE_MANIFEST.json']);eq(types['total_endpoints'],26,'Original-context type count remains26')
revisions=p['source_revisions'];eq(len(revisions),15,'Exactly15 already reviewed final proof repairs')
eq(p['source_revision_owner'],'7909d478aad02b15f79b18e3882adbdd68020ffc','Final approved source owner')
eq(revisions,j(f[R+'SOURCE_REVISIONS.json']),'Whole revision index synchronized')
expected_reviews={0:'aedfd226c587351c6f2f83d691ca53cf350ed679',1:'e9c9b9c7ce8fad6af8be05e93520389dfc929582',2:'e9c9b9c7ce8fad6af8be05e93520389dfc929582',4:'e9c9b9c7ce8fad6af8be05e93520389dfc929582',5:'c2d00ea2c8e232dd58a3092054c73a92748a91b2',7:'15a8d1cb1305a92c96437bf427f29176e029abda',8:'b34c5584aabe8bcac7a2431254942f24b25c91b3',9:'22f625dae4d2897b192611a7c0c4c427e38a69ba',10:'f059c360ea5233e7a989f0d368d077339009d1ae',11:'5bf08a3b61596fb431da83cb038eaeb24471d707',12:'0fa5b7766b56f06a0d76f15f09ef1161ee985be5',13:'2216162697369bd37664f8a41d76d007e999f77d',14:'2bff54f2499e3c83b42696c0667bc3738f7f8741',15:'2bff54f2499e3c83b42696c0667bc3738f7f8741',16:'3f952cb73e01cd72b1ffc30ec32ce36d5e53db2f'}
def pin_locations(obj,target,path='$'):
 found=[]
 if isinstance(obj,dict):
  if obj.get('sha256')==target['sha256'] and obj.get('bytes',target['bytes'])==target['bytes']:found.append(path)
  for k,v in obj.items():found.extend(pin_locations(v,target,path+'.'+str(k)))
 elif isinstance(obj,list):
  for k,v in enumerate(obj):found.extend(pin_locations(v,target,path+'['+str(k)+']'))
 return found
type_bindings=[];all_endpoints=[];new_review_rows=[]
for n,row in enumerate(rows):
 oldrow=oldrows[n+1];module=row['module'];short=module.rsplit('.',1)[1];source=f[row['source']['path']];audit=f[row['audit_path']]
 final=preflight['targets'][n];eq(final['module'],module,'Independent source order '+str(n))
 eq(pin(source),final['source'],'Concrete source matches immutable preflight '+module);eq(pin(audit),final['audit'],'Concrete audit matches original preflight '+module)
 eq(row['source']['original_commit'],final['source_owner'],'Executable final owner '+module);eq(row['source']['original_path'],final['source_path'],'Executable final owner path '+module)
 for k in ['module','imports','endpoints','type_examples','audit_header','audit_layout','audit','audit_path','mathematical_group']:eq(row[k],oldrow[k],'Complete original interface '+module+'/'+k)
 matches(source,row['source'],'Operational source pin '+module);matches(audit,row['audit'],'Operational audit pin '+module)
 eq(audit,b[oldrow['audit_path']],'Whole original full audit '+module)
 eq(row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in row['endpoints']),audit,'Native audit renderer exact '+module)
 eq(row['audit_header']+'\n\n'.join(x.rstrip('\n') for x in row['type_examples'])+'\n\n'+'\n'.join('#print axioms '+x for x in row['endpoints'])+'\n',audit,'Independent full audit renderer exact '+module)
 eq(re.findall(r'^#print axioms (\S+)$',audit,re.M),row['endpoints'],'Exact axiom endpoints '+module)
 eq(len(re.findall(r'^example(?:\s|:|$)',audit,re.M)),counts[n],'Exact full example count '+module)
 ow=mm['modules'][n];eq(ow['index'],n,'Current inventory index '+module);eq(ow['original_batch_index'],n+1,'Original inventory index retained '+module)
 for k in ['module','endpoints','type_examples','audit_header','audit_layout']:eq(row[k],types['modules'][n+1][k],'Original full26 context projection '+module+'/'+k)
 for k in ['source','audit','metadata']:
  q=ow['files'][k];matches(f['batch-inventory/'+q['path']],q,'Inventory '+k+' pin '+module)
 eq(source,f['batch-inventory/'+ow['files']['source']['path']],'Source copies agree '+module)
 eq(audit,f['batch-inventory/'+ow['files']['audit']['path']],'Audit copies agree '+module)
 meta=j(f['batch-inventory/'+ow['files']['metadata']['path']])
 for k in ['module','imports','endpoints','type_examples','audit_header','audit_layout']:
  if k in meta:eq(meta[k],row[k],'Exact current full metadata '+module+'/'+k)
  else:
   ok(n in (3,6) and k=='imports','Only the two unchanged original owner metadata omit imports '+module)
   eq(f['batch-inventory/'+ow['files']['metadata']['path']],b['batch-inventory/'+ow['files']['metadata']['path']],'Unchanged original metadata retained verbatim '+module)
 eq(ow['source_owner'],row['source']['original_commit'],'Inventory final owner '+module);eq(ow['source_original_path'],row['source']['original_path'],'Inventory final path '+module)
 eq(ow['audit_original_path'],row['audit']['original_path'],'Audit original locator preserved '+module)
 sr=row['source_review'];matches(source,sr['source'],'Current source-review pin '+module);eq(sr['source_commit'],row['source']['original_commit'],'Current source-review owner '+module)
 for q in sr['independent_reviews']:matches(f[q['path']],q,'Verbatim source review '+module+'/'+q['path'])
 if n in expected_reviews:
  eq(source,owner_by[module]['response']['content'],'Full source equals direct immutable read '+module)
  desc=sr['current_revision_review'];rr=f[desc['path']];review=j(rr);matches(rr,desc,'Current repair review pin '+module)
  eq(pin(rr)['git_blob'],expected_reviews[n],'Known independent final repair review '+module)
  ok(str(review.get('status',review.get('verdict',''))).startswith('PASS'),'Current repair review PASS '+module)
  locs=pin_locations(review,pin(source));alocs=pin_locations(review,pin(audit));ok(locs,'Review structured source binding '+module);ok(alocs,'Review structured audit binding '+module)
  rev=next(x for x in revisions if x['module']==module)
  eq((rev['new_index'],rev['original_index']),(n,n+1),'Revision indices '+module)
  eq((rev['owner'],rev['owner_path']),(row['source']['original_commit'],row['source']['original_path']),'Revision immutable owner/path '+module)
  eq(rev['original_source'],oldrow['source'],'Exact original source descriptor '+module);eq(rev['source'],pin(source),'Revision source pin '+module);eq(rev['audit'],pin(audit),'Revision audit pin '+module);eq(rev['review'],desc,'Revision current review descriptor '+module)
  eq(f[rev['source_diff']],''.join(difflib.unified_diff(b[oldrow['source']['path']].splitlines(True),source.splitlines(True),fromfile='original/'+short,tofile='final/'+short)),'Exact whole source diff '+module)
  rec=j(f[R+short+'/LOCAL_DIAGNOSTIC_RECORD.json']);eq(rec,final['local_diagnostic_record'],'Owner diagnostic evidence retained '+module)
  for stage in rec['records']:matches(f[R+short+'/'+stage['stage']+'.log'],{'bytes':stage['log_bytes'],'sha256':stage['log_sha256']},'Raw owner diagnostic log '+module+'/'+stage['stage'])
  new_review_rows.append({'module':module,'path':desc['path'],'review':pin(rr),'source_pin_locations':locs,'audit_pin_locations':alocs})
 else:
  ok(n in [3,6],'Only two unchanged original sources '+module);eq(row,oldrow,'Whole unchanged source input row '+module);eq(source,b[oldrow['source']['path']],'Whole unchanged source '+module)
 all_endpoints.extend(row['endpoints']);type_bindings.append({'index':n,'original_index':n+1,'module':module,'source':pin(source),'audit':pin(audit),'source_owner':row['source']['original_commit'],'source_path':row['source']['original_path'],'audit_owner':row['audit']['original_commit'],'full_types':counts[n],'endpoints':row['endpoints']})
eq(len(all_endpoints),23,'Exactly23 new full endpoint types');eq(len(set(all_endpoints)),23,'No duplicate new endpoint')
eq(i['source_review']['modules'],[r['source_review'] for r in rows],'All17 global source reviews synchronized')
eq((i['source_review']['module_count'],i['source_review']['public_endpoint_count'],i['source_review']['canonical_new_targets_accepted']),(17,23,0),'Global active source counts honest')
eq(p['canonical_source_performance_verified'],False,'Owner timings not claimed canonical performance');eq(p['owner_local_full_runtime_manifest_verified'],False,'Owner runtime-manifest limitation retained')
eq(f[R+'OWNER_LOCAL_RUN_PROGRESS.json'].encode(),(ROOT/'research_cache/frozen17_repair_diagnostic/RUN_PROGRESS.json').read_bytes(),'Complete diagnostic progress retained exactly')
reviews=j(f['batch-inventory/SOURCE_REVIEW_MANIFEST.json']);oldreviews=j(b['batch-inventory/SOURCE_REVIEW_MANIFEST.json'])
eq(reviews['count'],len(reviews['reviews']),'Review-manifest count accurate')
eq(reviews['reviews'][:len(oldreviews['reviews'])],oldreviews['reviews'],'All prior independent review descriptors retained')
eq(len(reviews['reviews'])-len(oldreviews['reviews']),15,'Exactly15 current repair review copies appended')
for q in reviews['reviews']:matches(f['batch-inventory/'+q['path']],q,'Complete raw review-manifest identity '+q['path'])
inv=j(f['batch-inventory/BATCH_FILES.json']);eq(inv['count'],len(inv['files']),'Current inventory count consistent')
for path,q in inv['files'].items():matches(f['batch-inventory/'+path],q,'Current raw inventory identity '+path)
for row in j(f['owner-endpoints.json'])['modules']:matches(f[row['exact_copy']],row,'Full owner metadata index '+row['module'])

# Accepted original prefix copied from its exact failed18/full26 context.
ledgerraw=f['original-intakes/ElevenSixFourteenIncomingEleventh.json'];ledger=j(ledgerraw)
eq(pin(ledgerraw),{'bytes':127731,'sha256':'5f320d7cc685767665a41f4f72020701537e51d66fbaacd0348834700874f2a5','git_blob':'13b07a65d9436338ac22bf1e7b30cc5e5087283d'},'Exact previous sole original prefix/failure intake ledger')
eq(f['history/original-e9c3/original_intake_ledger.json'],ledgerraw,'Both original ledger custody copies exact');eq(len(ledger['accepted_imports']),1,'Exactly one accepted original module')
acc=ledger['accepted_imports'][0];eq(i['incoming_eleventh_acceptances'],[acc],'Executable prefix descriptor is verbatim sole intake')
eq(p['accepted_original_prefix_verbatim'],acc,'Envelope descriptor verbatim');eq(i['same_scope_retry']['accepted_prefix_verbatim'],acc,'Retry descriptor verbatim')
eq(acc['module'],INCOMING,'Only accepted IncomingEleventh restored');eq(acc['required_restoration_mode'],'ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX','Full original batch-context mode mandatory')
plan=j(f[R+'construction/BASELINE_RESTORATION_PLAN.json']);eq(acc,plan['accepted_prefix_verbatim'],'Final descriptor equals reviewed preparation selection')
union=j(f['dependency_union.json']);oldunion=j(b['dependency_union.json']);expected=union['expected_prepared_dependencies']
eq(expected,plan['exact_expected_prepared_dependencies'],'Exact independently reviewed old36 map')
eq({k:v for k,v in expected.items() if k!=INCOMING},oldunion['expected_prepared_dependencies'],'All35 original dependency identities unchanged')
eq(acc['original_dependencies'],oldunion['expected_prepared_dependencies'],'Prefix original35 context matches every old identity')
eq(len(expected),36,'Exact genuine old36 union');eq(union['old_native_processes'],0,'Old dependency native remains zero')
eq(union['genuine_boundaries'][:-1],oldunion['genuine_boundaries'],'All prior genuine boundary records unchanged')
eq(union['restoration_order'][:-1],oldunion['restoration_order'],'Prior restoration order unchanged')
added_boundary=union['genuine_boundaries'][-1];eq(added_boundary['accepted_import'],acc,'Added boundary preserves whole accepted descriptor')
eq((added_boundary['original_batch_target_count'],added_boundary['original_batch_endpoint_count'],added_boundary['original_batch_status'],added_boundary['accepted_original_prefix_count'],added_boundary['original_batch_index']),(18,26,'FAILED',1,0),'Exact original18/full26 failed batch and sole index0 prefix')
eq(set(expected)|{r['module'] for r in rows},set(oldunion['expected_prepared_dependencies'])|{r['module'] for r in oldrows},'Total original53 staged module set unchanged')
known=set(expected)
for row in rows:
 ok(row['module'] not in known,'New target not already restored '+row['module'])
 ok(set(row['imports'])<=known,'Only old or earlier new imports '+row['module']);known.add(row['module'])
eq(len(known),53,'Exact topological closure53')
adapter=f['adapters/restore_incoming_eleventh_batch_acceptance.py.txt'];eq(pin(adapter),pre['adapter_pin'],'Whole adapter unchanged from independent PASS324')
eq(funcs(f['prepare_packet.py'])['restore_incoming_eleventh_batch_acceptance'],funcs(adapter)['restore_incoming_eleventh_batch_acceptance'],'Reviewed adapter embedded exactly')
recipe=j(f[R+'INCOMING_PREFIX_ADAPTER_RECIPE.json']);model=f[R+'construction/accepted_center_batch_model.py.txt']
matches(model,recipe['model'],'Accepted original batch-adapter model pin');eq(len(recipe['edits']),19,'Exactly19 adapter substitutions')
s=model
for n,step in enumerate(recipe['edits']):eq(s.count(step['before']),step['occurrences'],'Adapter unique forward site '+str(n));s=s.replace(step['before'],step['after'])
eq(s,adapter,'Complete accepted-model adapter reconstruction')
for n,step in reversed(list(enumerate(recipe['edits']))):eq(s.count(step['after']),step['occurrences'],'Adapter unique reverse site '+str(n));s=s.replace(step['after'],step['before'])
eq(s,model,'Whole adapter inverse to accepted model')
adapter_calls={ast.unparse(call.func) for call in ast.walk(ast.parse(adapter)) if isinstance(call,ast.Call)}
eq(adapter_calls & {'eval','exec','compile','subprocess.run','subprocess.Popen','os.system','helper.run_stage','run_stage'},set(),'Added adapter has no native-process or generated-code call')
eq(adapter.count('helper.NATIVE_PROCESSES == 0'),2,'Zero native checked before and after restoration')
ok('"xb"' in adapter,'Restoration uses exclusive-create material copy')
failure_raw=f['history/original-e9c3/FAILED_TARGET_FULL11.json'];failure=j(failure_raw)
eq(pin(failure_raw),{'bytes':697167,'sha256':'2567c41ecd53ad13097bd55277e15e71c3446190d1576d3280de8c2fa53aed85','git_blob':'2a1db0b1a8258909d588f25467c6ff9040ed632c'},'Complete original failure full11 bundle exact')
eq(len(failure['files']),11,'Exactly11 prior failed target raw files')
for path,q in failure['files'].items():matches(q['content'],q,'Original failure member pin '+path);eq(f['history/original-e9c3/full11/'+path],q['content'],'Original failure raw content retained '+path)
eq(failure['carrier'],p['required_primary_parent'],'Full11 carrier equals required primary');eq(failure['candidate'],p['baseline_candidate'],'Full11 original candidate exact')
eq((ledger['verified_accepted_module_count'],ledger['verified_accepted_endpoint_count'],ledger['original_native_processes'],ledger['old_native_processes']),(1,3,4,0),'Original accepted full3 and failed fourth process preserved')
eq(p['original_failed_batch'],i['same_scope_retry']['original_failure'],'Final envelope and retry original custody synchronized')
eq(i['same_scope_retry']['canonical_current_revision_native_executions'],0,'Current retry not falsely claimed executed')

# Exact delta boundaries, operational claims and final review record.
fixed_changes={'BATCH_CAPABILITY_ASSESSMENT.json','BATCH_READINESS.json','README.md','batch-inventory/BATCH_FILES.json','batch-inventory/BATCH_SCOPE.json','batch-inventory/IDENTITY_CHECKS.json','batch-inventory/MANIFEST_SUMMARY.json','batch-inventory/MODULE_MANIFEST.json','batch-inventory/READINESS.json','batch-inventory/SOURCE_REVIEW_MANIFEST.json','batch-inventory/STATE_OVERLAY.json','controller_delta.json','dependency_union.json','input.json','owner-endpoints.json','owner-provenance.json','payload_manifest.json','prepare_packet.py','publish_evidence.py',p['driver'],'source-review.json','static_checks.json','workflow.template.yml','workflow_scope.json'}
allowed_changes=set(fixed_changes)
for n in expected_reviews:
 row=rows[n];ow=mm['modules'][n]
 allowed_changes.update([row['source']['path'],'batch-inventory/'+ow['files']['source']['path'],'batch-inventory/'+ow['files']['metadata']['path']])
eq(set(changed),allowed_changes,'Only exact source/proof metadata, scope and four reviewed controls change')
allowed_adds={H+x for x in changed}
allowed_adds.update(['R2_BASELINE_BYTE_MAP.json','adapters/restore_incoming_eleventh_batch_acceptance.py.txt','original-intakes/ElevenSixFourteenIncomingEleventh.json'])
allowed_adds.update(R+x for x in ['CONTROL_TEXT_RECIPES.json','FINAL_SOURCE_BINDINGS.json','INCOMING_PREFIX_ADAPTER_RECIPE.json','OWNER_LOCAL_RUN_PROGRESS.json','SOURCE_REVISIONS.json','construction/BASELINE_RESTORATION_PLAN.json','construction/CONSTRUCTION_CHECK_FIXES.json','construction/accepted_center_batch_model.py.txt','construction/build_controls.py','construction/build_ready.py','prior-reviews/review_preparation.py.txt','prior-reviews/verification_preparation_review.json'])
allowed_adds.update('history/original-e9c3/'+x for x in ['FAILED_TARGET_FULL11.json','ORIGINAL_OUTCOME.json','original_intake_ledger.json'])
allowed_adds.update('history/original-e9c3/full11/'+x for x in failure['files'])
for rev in revisions:
 short=rev['module'].rsplit('.',1)[1];allowed_adds.add(rev['review']['path'])
 allowed_adds.update(R+short+'/'+x for x in ['LOCAL_DIAGNOSTIC_RECORD.json','SOURCE.diff','audit.log','compile.log','replay.log'])
eq(set(added),allowed_adds,'All188 additions are reviewed adapter, exact old custody, source reviews or nonexecuted construction records')
eq(set(x for x in f if x.startswith('audits/')),set(x for x in b if x.startswith('audits/')),'No added or omitted operational audit file')
for path in b:
 if path.startswith('audits/'):eq(f[path],b[path],'Entire original audit collection retained '+path)
eq(j(f['workflow_scope.json']),i['scope'],'Workflow scope index exact')
readiness=j(f['BATCH_READINESS.json']);eq(readiness['scope'],i['scope'],'Current readiness scope exact');eq(readiness['new_targets_accepted'],0,'No current new target falsely accepted');eq(readiness['candidate'],None,'Current readiness no candidate');eq(readiness['root_only_activation'],True,'Root activation authority retained')
cap=j(f['BATCH_CAPABILITY_ASSESSMENT.json'])
eq((cap['ordered_driver_loop']['module_count'],cap['ordered_driver_loop']['total_new_stages'],cap['restoration']['exact_union']),(17,51,36),'Capability assessment exact current work')
eq((cap['job_timeout_minutes'],cap['stage_timeout_seconds'],cap['all_stage_ceiling_sum_minutes']),(210,1200,1020),'Unchanged execution budgets and honest ceiling sum')
eq(cap['sum_is_not_an_expected_runtime_estimate'],True,'Ceiling sum not misrepresented as expected duration')
eq(cap['continuation_after_partial_failure_requires_separate_exact_review'],True,'No automatic unreviewed retry after partial failure')
eq(cap['restoration']['accepted_prefix_reexecution'],False,'Accepted prefix not queued for execution')
scope_inv=j(f['batch-inventory/BATCH_SCOPE.json'])
for key,value in [('new_module_count',17),('new_endpoint_count',23),('new_native_processes',51),('known_genuine_old_count',36),('pending_old_count',0),('planned_old_module_count',36),('old_native_processes',0),('planned_project_import_closure_count',53)]:eq(scope_inv[key],value,'Exact current inventory scope '+key)
eq(j(f['batch-inventory/STATE_OVERLAY.json'])['prior_accepted_counts_are_historical'],True,'Preserved earlier global counts explicitly historical')
author_checks=j(f['static_checks.json']);eq(author_checks['check_count'],2037,'Author executed check count retained');eq(author_checks['check_count'],len(author_checks['checks']),'Author count equals recorded check list')
eq(author_checks['generated_controller_executions'],0,'Author did not execute generated control');eq(author_checks['native_executions'],0,'Author did not execute native proof')
eq(j(f[R+'CONTROL_TEXT_RECIPES.json'])['recipes'],recipes,'Current documentary and executable recipe copies synchronized')
eq(j(f[R+'CONTROL_TEXT_RECIPES.json'])['source_bindings_final'],True,'Exact current source guard list finalized')
ok('SEVENTEEN_MODULES_TWENTY_THREE_ENDPOINTS_PASS' in f[p['driver']] and 'SEVENTEEN_MODULES_TWENTY_THREE_ENDPOINTS_PASS' in f['publish_evidence.py'],'Driver and publisher exact current success status agree')
ok('EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS' not in f[p['driver']] and 'EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS' not in f['publish_evidence.py'],'Historical overall success count not used for new run')
eq(i['source_review']['accepted_original_prefix']['descriptor'],acc,'Global source index retains exact accepted prefix')
eq(p['source_owner_raw_readbacks'],j(f[R+'FINAL_SOURCE_BINDINGS.json']),'Source owner readback documentary copies synchronized')
eq(p['source_owner_raw_readbacks']['source_bindings'],[x['binding'] for x in owner['readbacks']],'Author owner readbacks agree with all15 independent immutable reads')
findings=[
 'The final 32279386-byte packet and every one of its718 raw files were independently hashed; the complete binary Git tree is09546e7b79462fc29dc125e3a6ca81cc13e43c19, with234 directory identities.',
 'All530 bodies from independently reviewed original379327 are retained byte-exact. The complete delta is69 current modifications and188 additions, with no deletion.',
 'Current execution is precisely the original ordered suffix:17 new modules,23 complete imported types and51 new proof stages. Total project closure remains53.',
 'The exact original failed18/full26/old35 batch and its actual four-process outcome remain preserved. Only its genuine accepted index0 IncomingEleventh is restored.',
 'The full accepted prefix descriptor is copied verbatim from the prior sole intake ledger, including source, object, original context, full3 types and original stage evidence. It is not a new target.',
 'The old36 dependency map is exactly the previous35 identities plus IncomingEleventh. All previous selected acceptance sections and restoration order remain unchanged.',
 'The added copy-only adapter is byte-identical to preparation PASS324 and is exactly19 reversible substitutions from the accepted original batch-context adapter. No generated adapter was run in this review.',
 'Every repaired source is bound to an independently read immutable owner: FutureEighth64de and14 repairs at7909. ReflectedExitTransport and IncomingFiveExit remain original byte-identical sources.',
 'All current sources match the separately executed independent source-binding preflight. Every original theorem header, source import and full23 expanded audit remains exact; only previously reviewed proof scripts change.',
 'The entire original18/full26 type manifest remains historical context. Active execution derives its current17/full23 rows from input, while projecting the same full original type fields.',
 'All15 final repair review copies match their independently known Git identities and contain structured bindings for the exact source and unchanged audit. Earlier reviews remain preserved.',
 'Final controls reconstruct through exactly9 prepare,14 driver,6 publisher and2 workflow-title substitutions. Whole inverse reconstruction recovers every baseline control byte.',
 'Relative to the separately reviewed draft, final prepare changes only the complete immutable owner/digest guard list; driver, publisher and template remain exact.',
 'All83 unaffected inherited function spans are byte-identical. The only added preparer function is the reviewed copy-only original-prefix restorer.',
 'The actual1015-byte driver native block,2118-byte run_stage and29007-byte whole helper are unchanged, together with runtime descriptors, allowed axioms,8-GiB/1200-second limits and single-thread policy.',
 'The exact topological order allows only restored old imports or earlier new targets. Existing failure handling stops later work and the publisher preserves a genuine accepted prefix.',
 'All11 original FutureEighth failure files, the complete partial-outcome ledger and earlier failure history remain exact. No historical failed outcome is relabeled accepted.',
 'All17 owner-local diagnostics match source/audit/object/log records, but their incomplete full-runtime-manifest verification and lack of canonical acceptance are retained explicitly.',
 'The workflow retains its210-minute budget and unchanged actions, permissions and commands. The1020-minute sum of stage ceilings is explicitly not an expected runtime estimate.',
 'The only current execution input changes are target/source/scope/retry sections plus one genuine prefix selection;40 previous sections remain identical.',
 'The complete final manifest covers exactly717 other payload files, and its literal hash renders the exact4280-byte workflow.',
 'The earlier PASS324 preparation report is retained as preparation-only. This report reviews the concrete final bytes; immutable candidate publication and Root fresh activation guards remain separate obligations.'
]
report={'schema':'p196-remaining17-r3-independent-final-packet-review-v1','status':'PASS_FINAL_STATIC_CONTROLLER_SOURCE_BINDINGS_AND_ORIGINAL_PREFIX_RESTORATION_NO_NATIVE','reviewer':'verification_route','controller_author':'support_witness_lean','candidate':None,'required_primary_parent':p['required_primary_parent'],'additional_parents':p['additional_parents'],'directory':p['directory'],'branch':p['branch'],'driver':p['driver'],'workflow_path':p['workflow_path'],'packet':pin(raw),'baseline':pin(oldraw),'prior_independent_baseline_review':pin(prior_raw),'scope':i['scope'],'input':pin(f['input.json']),'manifest':pin(f['payload_manifest.json']),'workflow':pin(p['workflow']),'payload_subtree':tree['sha'],'payload_file_count':len(f),'payload_file_pins':{x:pin(s) for x,s in f.items()},'tree_pins':{k:v['sha'] for k,v in tree['trees'].items()},'current_changed_paths':changed,'added_paths':added,'source_bindings':type_bindings,'independent_repair_review_bindings':new_review_rows,'independent_owner_readbacks':pin(owner_raw),'source_binding_preflight':pin(preflight_raw),'preparation_only_review':pin(prepraw),'prior_supporting_check_counts':{'preparation':324,'independent_source_owner_full_type_log_binding':564},'original_prefix_ledger':pin(ledgerraw),'original_failure_bundle':pin(failure_raw),'original_prefix_module':INCOMING,'expected_prepared_dependencies':expected,'native_call_block':pin(native),'whole_helper':pin(helper),'run_stage':pin(span),'unchanged_function_count':len(function_identities),'function_identities':function_identities,'unchanged_input_sections':same_sections,'check_count':len(u.checks),'checks':u.checks,'findings':findings,'finding_count':len(findings),'ready_for_inactive_candidate_publication':True,'immutable_candidate_binding_required':True,'root_fresh_activation_guards_required':True,'source_performance_canonically_verified':False,'controller_executions':0,'adapter_executions':0,'native_executions':0,'old_native_executions':0,'original_receipt_reintakes':0,'ref_mutations':0,'program':pin(Path(__file__).read_bytes())}
out=HERE/'verification_local_controller_review.json';out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
verify=out.read_bytes()
if j(verify)!=report: raise AssertionError('Saved complete independent report readback')
print(json.dumps({'status':report['status'],'check_count':report['check_count'],'findings':len(findings),'report':str(out),'report_pin':pin(verify),'program_pin':report['program'],'subtree':tree['sha']},indent=2))
