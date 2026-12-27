from pathlib import Path
import hashlib,json,re,stat,shutil
P=Path('/home/agent/cap_eight17_recursion_diagnostic_source_0001/packet')
B=Path('/home/agent/root_eight17_retry1_activation/packet')
O=Path('/home/agent/root_eight17_recdepth_source_review/packet')
C=[]
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def j(p):return json.loads(p.read_text())
def out(n,d):(O/n).write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def run():
 O.mkdir(parents=True,exist_ok=True)
 g=j(Path('/home/agent/root_eight17_recdepth_review_git_bindings.json'));tree=j(Path('/home/agent/root_eight17_recdepth_review_actual_tree.json'));blobs={r['path']:r for r in tree['tree'] if r['type']=='blob'}
 files={str(f.relative_to(P)):f for f in P.rglob('*') if f.is_file()}
 ck('exact29 current files',len(files)==len(g['rows'])==len(blobs)==29 and set(files)==set(blobs))
 for r in g['rows']:
  n=r['path'];f=files[n];s=sp(f.read_bytes());b=blobs[n]
  ck('whole fetched Git body '+n,r['full_actual_Git_text_equal'] is True and all(s[k]==r[k] for k in s))
  ck('actual Git mode blob bytes '+n,b['sha']==s['git_blob_sha1'] and b['size']==s['bytes'] and b['mode']=='100644')
  ck('regular local mode '+n,stat.S_ISREG(f.lstat().st_mode) and stat.S_IMODE(f.stat().st_mode)==0o644)
 manifest=j(P/'SOURCE_MANIFEST.json');ck('manifest28 nonself',len(manifest['rows'])==28 and {r['path'] for r in manifest['rows']}==set(files)-{'SOURCE_MANIFEST.json'})
 for r in manifest['rows']:ck('full manifest '+r['path'],all(r[k]==v for k,v in sp(files[r['path']].read_bytes()).items()) and r['mode']=='100644')
 ck('exact29 additions',len(g['actual_delta'])==29 and all(r['status']=='added' for r in g['actual_delta']) and {r['filename'] for r in g['actual_delta']}=={g['root']+'/'+n for n in files})
 d=j(P/'EXACT_SOURCE_DELTA.json');src=(P/d['diagnostic']['path']).read_bytes();old=(P/d['original']['path']).read_bytes();aud=(P/d['unchanged_audit']['path']).read_bytes();pins=j(B/'gate_pins.json');target=pins['targets'][0]
 ck('original exact failed native source',old==(B/target['source_file']).read_bytes())
 ck('complete unchanged original audit',aud==(B/target['audit_file']).read_bytes())
 before=b'set_option maxRecDepth 100000\n';after=b'set_option maxRecDepth 1024\n'
 ck('single exact option occurrence',old.count(before)==1 and src.count(after)==1)
 ck('complete forward source identity',src==old.replace(before,after,1))
 ck('complete inverse source identity',src.replace(after,before,1)==old)
 ck('no process limit increase',d['unchanged_process_limits']==pins['limits'] and 1024<100000)
 s=src.decode();a=aud.decode();endpoints=j(P/'ENDPOINTS.json')['endpoints'];ck('one endpoint',len(endpoints)==1);e=endpoints[0];prior=j(P/'original/STAGED_SOURCE_REVIEW.json');literal=e['literal_type']
 ck('full original17binders14premises',e['original_binders']==17 and e['original_premises']==14 and literal==e['audit_literal_type']==prior['literal_full_type'])
 ck('literal full types in source and audit',literal in s and literal in a)
 ck('all original audit arguments','t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in a)
 ck('Q9three remains allowed','1 ≤ Q (columnSum d L) L 9 ∧ Q (columnSum d L) L 9 ≤ 4' in literal and d['logical_scope']['Q9_3_still_allowed'] is True)
 ck('no proof escape',not re.search(r'\b(?:sorry|admit|native_decide)\b',s+a) and not re.search(r'(?m)^\s*(?:axiom|constant)\s',s+a))
 ck('full endpoint and axioms requested',('#check '+e['endpoint']) in a and ('#print axioms '+e['endpoint']) in a)
 pat=r'(?m)^(?:private |protected )?(?:theorem|lemma|def|structure|abbrev|inductive)\s+([^\s(:]+)';names=re.findall(pat,s);ck('all declaration names unchanged',names==re.findall(pat,old.decode()))
 imp=(P/'authority/ACCEPTED_INPUTS42.original.json').read_bytes();ck('entire original42authority unchanged',imp==(B/'accepted_imports.json').read_bytes());imports=json.loads(imp)['imports'];ck('42accepted no pending',len(imports)==42 and json.loads(imp)['pending_roots']==[] and json.loads(imp)['pending_producers']==[])
 for row,baseline in zip(imports,j(B/'accepted_imports.json')['imports']):ck('every original input field '+row['module'],row==baseline)
 closure=j(P/'EXACT_SOURCE_CLOSURE.json');ck('complete current closure unchanged',closure==j(B/'EXACT_SOURCE_CLOSURE.json'))
 ck('43nodes79project5Std',closure['accepted_inputs']==42 and closure['total_nodes']==43 and closure['project_edges']==79 and closure['standard_edges']==5 and closure['pending_dependency_modules']==[])
 ck('sole direct import unchanged',re.findall(r'(?m)^import (.+)$',s)==closure['direct_imports'])
 positions={name:i for i,name in enumerate(closure['topological_order'])};ck('43unique graph nodes',len(positions)==43 and set(positions)==set(closure['graph']))
 for name,deps in closure['graph'].items():
  for dep in deps:
   if dep in positions:ck('dependency order '+name+' -> '+dep,positions[dep]<positions[name])
 failure=j(P/'original/OUTCOME.json');ck('exact original retry1 failure',failure['original']['run_id']==51875381058 and failure['original']['job_id']==160381993161 and failure['original']['head_sha']=='75a60711d33dfbd8907c056723700d785fdbaa0a')
 ck('no false acceptance/localization',failure['endpoint_accepted'] is False and failure['new_object'] is None and failure['faulting_declaration']=='UNKNOWN_NO_PROGRESS_MARKERS' and failure['staged_replacement_resolved_crash'] is False)
 ck('exact36byte original log',(P/'original/compile.log').read_bytes()==b'\nStack overflow detected. Aborting.\n')
 api=j(P/'OFFICIAL_OPTION_API.json')
 for r in api['complete_sources']:ck('primary option API body '+r['path'],all(r[k]==v for k,v in sp((P/r['path']).read_bytes()).items()))
 rec=(P/'reference/lean4/src/Lean/Util/RecDepth.lean').read_text();core=(P/'reference/lean4/src/Lean/CoreM.lean').read_text();ck('Nat option registered','register_builtin_option maxRecDepth : Nat' in rec);ck('Core option and internal override','maxRecDepth.get' in core and 'withAtLeastMaxRecDepth' in core)
 report={'schema':1,'status':'PASS_UNCOMPILED','reviewer':'root64','review_kind':'Independent complete-body/type review of the one-option stricter recursion diagnostic.','candidate':{'repository':'taco-jpg/p196-algorithm','commit':g['candidate'],'tree':g['tree'],'sole_parent':g['sole_parent'],'root':g['root'],'packet_tree':'5ce98d4e36b678d8c4a15c22468322f5353f11ff'},'source':{'file':d['diagnostic']['path'],**sp(src)},'audit':{'file':d['unchanged_audit']['path'],**sp(aud)},'endpoint':e['endpoint'],'exact_source_scope':{'accepted_inputs':42,'pending_imports':0,'new_modules':1,'endpoints':1},'original_public_binders':17,'original_telescope_premises':14,'literal_full_type':literal,'full_audit_text':a,
 'independent_findings':['Only maxRecDepth100000 becomes1024. Complete forward/inverse checks preserve every mathematical body, import, original17/14 type and1775-byte audit.','Q9=3 remains permitted; no hidden premise, actual-prefix realization or contradiction is introduced.','All42 original input records and current43-node closure remain exact, including historical modes, null keys and provenance. No accepted proof was repeated.','Original retry1 failed with no object. The staged proof did not resolve the crash and no declaration is localized.','Primary Lean4.19 sources register maxRecDepth as Nat and install it in Core. Internal withAtLeastMaxRecDepth exists; useful localization from this stricter bound is possible but unobserved and not guaranteed. No OS/process limit increases.'],
 'accepted_input_review':{'graph_nodes':43,'project_edges':79,'standard_edges':5,'sole_direct_import':closure['direct_imports'][0],'all42_original_records_unchanged':True,'correct_current_order':closure['topological_order'],'no_pending_dependency':True},'original_failure':failure['original'],'option_delta':{'before':100000,'after':1024,'proof_bodies_changed':0,'complete_inverse':True},'authorship_and_independence':{'source_author':'cap_continuation','reviewer':'root64','disclosure':'Root suggested the stricter1024 diagnostic and previously reviewed controls. Cap authored this source packet and staged proof; root did not edit them. This is independent byte/type review, not independent discovery of the diagnostic idea. Historical prior mathematical review is retained; no failed theorem is accepted.'},'static_verification':{'check_count':len(C),'all_pass':True,'whole_git_bodies':29,'actual_git_mode_blob_size_rows':29,'exact_added_files':29},'limitations':{'full_new_module_native_acceptance':False,'performance_or_resource_fit_observed':False,'stack_overflow_localized':False,'exclusion_of_Q9_3':False,'actual_word_realizability_claim':False,'controller_invocations':0,'native_or_checker_invocations':0,'provider_or_artifact_acquisitions':0,'ref_actions':0},'P196_status':'UNDECIDED'}
 out('INDEPENDENT_SOURCE_REVIEW.json',report);out('INDEPENDENT_BINDINGS.json',{'schema':1,'checks':C,'actual_source_git_bindings':g,'actual_source_git_tree':tree,'source_manifest':manifest,'complete_original_inputs':json.loads(imp),'complete_current_closure':closure})
 shutil.copy2(__file__,O/'verify_source.py');out('PUBLICATION_BINDINGS.json',{'schema':1,'files':{str(f.relative_to(O)):sp(f.read_bytes()) for f in sorted(O.rglob('*')) if f.is_file() and f.name!='PUBLICATION_BINDINGS.json'},'self_excluded':True})
 root='research/checkpoints/f86-eight17-recdepth-independent-source-review-20261225';payload=[{'path':root+'/'+str(f.relative_to(O)),'type':'blob','mode':'100644','content':f.read_text()} for f in sorted(O.rglob('*')) if f.is_file()];p=Path('/home/agent/root_eight17_recdepth_source_review_payload.json');p.write_text(json.dumps(payload,ensure_ascii=False));print(json.dumps({'status':'PASS_UNCOMPILED','checks':len(C),'files':len(payload),'review':sp((O/'INDEPENDENT_SOURCE_REVIEW.json').read_bytes()),'payload_chars':len(p.read_text())}))
try:run()
except Exception as e:
 O.mkdir(parents=True,exist_ok=True);(O.parent/'REVIEW_ATTEMPT_FAILURE.json').write_text(json.dumps({'error':str(e),'checks':C,'source_unchanged':True,'native_processes':0},indent=2)+'\n');raise
