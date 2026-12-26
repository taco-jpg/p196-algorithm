from pathlib import Path
import json,hashlib,re,stat
P=Path('/home/agent/cap_five_nine_eighth_first_0001/packet');O=Path('/home/agent/root_five_nine_eighth_first_review_0001');O.mkdir(exist_ok=True);checks=[]
def need(x,s):
 checks.append({'check':s,'passed':bool(x)})
 if not x:raise AssertionError(s)
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def raw(n):return(P/n).read_bytes()
def txt(n):return raw(n).decode()
def obj(n):return json.loads(raw(n))
prefix='research/checkpoints/f86-five-nine-eighth-first-support-source-20261225'
delta=json.loads(Path('/home/agent/root_five_nine_eighth_first_actual_files.json').read_text());tree=json.loads(Path('/home/agent/root_five_nine_eighth_first_tree.json').read_text());remote=json.loads(Path('/home/agent/root_five_nine_eighth_first_full_remote.json').read_text());files={str(p.relative_to(P)):info(p.read_bytes()) for p in P.rglob('*') if p.is_file()};git={r['path']:r for r in tree['tree'] if r['type']=='blob'}
need(not tree['truncated'] and tree['sha']=='6940f5ce2fecd421e6563f2fed49bd37e5f916f1' and len(git)==len(files)==65 and set(files)==set(git),'complete65 actual source packet bodies')
for n,i in files.items():need((i['git_blob_sha1'],i['bytes'],i['mode'])==(git[n]['sha'],git[n]['size'],git[n]['mode']),'full local body bound to actual Git '+n)
need(len(delta)==65 and all(r['status']=='added' and r['path'].startswith(prefix+'/') for r in delta) and {r['path'][len(prefix)+1:] for r in delta}==set(files),'sole65 additions; no existing source changed')
for r in remote:need(r['content'].encode()==raw(r['path']) and r['sha']==files[r['path']]['git_blob_sha1'],'fresh complete remote body '+r['path'])
need(len(remote)==12,'twelve complete independent critical reads')
binding=obj('BODY_BINDINGS.json');need(len(binding['files'])==64 and {r['path'] for r in binding['files']}==set(files)-{'BODY_BINDINGS.json'},'exact complete declared64 other body bindings')
for r in binding['files']:need({k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']}==files[r['path']],'declared entire body binding '+r['path'])
design=obj('SOURCE_DESIGN.json');readiness=obj('READINESS.json');inputs=obj('ACCEPTED_INPUTS38.json');old=obj('reference/original37/accepted_imports.json');reuse=obj('SOURCE_REUSE.json');outcome=obj('reference/accepted_seventh/OUTCOME.json');receipt=obj('reference/accepted_seventh/run.json');model=obj('MODEL_OBSERVATIONS.json');proof=obj('PROOF_STRUCTURE.json')
source=txt('draft/OuterElevenFiveNineEighthFirstSupport.lean.txt');audit=txt('draft/FullTypeAudit.lean.txt');sn=design['module'];endpoint=design['endpoint'];short=endpoint.rsplit('.',1)[1]
need(info(source.encode())['bytes']==design['source_bytes']==20270 and sha(source.encode())==design['source_sha256']=='aea09f2da533a108ee757d651b5d2e0400c64f5fea5e776829e4884796af73ec','exact complete candidate source')
need(info(audit.encode())['bytes']==design['audit_bytes']==2197 and sha(audit.encode())==design['audit_sha256']=='e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3','exact expanded full actual audit')
need(readiness['enabled'] is False and readiness['new_source_compiled'] is False and readiness['new_object'] is None and readiness['new_official_replay'] is False and readiness['accepted_inputs']==38 and readiness['new_modules']==readiness['new_endpoints']==1 and readiness['prospective_stages']==3,'honest inactive uncompiled38/1/1/3 source-only scope')
need(design['original_binders']==19 and design['original_premises']==16 and design['Lean_processes']==design['finite_model_evaluations']==0,'full original19/16 and no hidden execution')
literal=source.split('theorem '+short+'\n',1)[1].split(' := by',1)[0];aliteral=audit.split('\nexample\n',1)[1].split(' :=',1)[0]
need(literal==design['public_type'] and aliteral==design['literal_audit_type'],'literal whole source and expanded audit type exact')
oldsource=txt('reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.lean.txt');oldshort='actual196_0001000_eleven_five_nine_seventh_support';oldliteral=oldsource.split('theorem '+oldshort+'\n',1)[1].split(' := by',1)[0]
binder=literal.split(' :\n    8 ≤ L ∧',1)[0];oldbinder=oldliteral.split(' :\n    FiveNineSeventhSupport',1)[0];need(binder==oldbinder==design['binder_text_exact']==reuse['public_binder_text'],'all19/16 binder bytes exactly retained; width and U6 condition only in conclusion')
need(len(re.findall(r'^    \([^\n]*?:',binder,re.M))==16,'sixteen binder lines include the four initial parameter binders')
need(re.findall(r'(?m)^import\s+(\S+)\s*$',source)==['P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport'] and re.findall(r'(?m)^import\s+(\S+)\s*$',audit)==[sn],'only accepted Seventh source import and new audit import')
need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',source)==[short] and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[endpoint],'exact original and qualified audit axiom print endpoints')
need(not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b|#eval|run_cmd|run_tac',source),'no source admissions/custom axioms or alternate native execution')
need(audit.split(' :=',1)[1].split('#print axioms',1)[0].strip()==endpoint+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth' and 'columnSum d L 6 = 4 →' in aliteral,'full expanded audit is the exact direct qualified endpoint with all19 arguments; predicate reduces definitionally')
predicate=source.split('def FirstEighthPairs (u q : Nat) : Prop :=\n',1)[1].split('\n\ninstance',1)[0]
need(predicate=='  (u = 17 ∧ (q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 9)) ∨\n  (u = 18 ∧ (q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 11 ∨ q = 12 ∨ q = 13))','exact ten correlated pair predicate')
need(proof['retained_pairs']==model['selected_pairs']==[[17,2],[17,3],[17,4],[17,9],[18,7],[18,8],[18,9],[18,11],[18,12],[18,13]],'declared pair map matches the literal predicate')
need(model['original_complete_body_retained'] is False and model['original_sha256'] is None and model['computation_reruns_by_author']==0 and model['actual_word_or_orbit_reachability_claimed'] is False,'lost model file honestly disclosed; no unsupported file identity or orbit realization')
need('have hUzero : columnSum d L 0 = 1' in source and 'have hx0 : 4 ≤ columnSum d L 6' in source and 'have hsym := hU.2.2.2.1 0 hU.1' in source and 'four_not_one (columnSum d L 6) hx0 (heq.symm.trans hUzero)' in source,'internal width proof uses accepted lower bound and SAME reflection')
need('first_branch_of_seventh' in source and 'have hseventh := actual196_0001000_eleven_five_nine_seventh_support' in source and 'rw [hUsix] at hseventh' in source,'U6=4 branch is derived from actual accepted Seventh result')
need('ha6 hb6 hc6 hTemit6 hTtrans6 hRemit6 hQemit6' in source and 'ha hb hc he hUtrans7 hTemit7 hTtrans7 hRemit7 hRtrans7 hQemit7' in source and 'hBemit7 hCompatible' in source,'same-row scalar invocation receives all actual reflected and growth equations')
need('have hQhigh6 : carry (Q U L) (L - 6) = 0' in source and 'have hQhigh5 : carry (Q U L) (L - 5) = 1' in source and 'growth_six_value _ hBemit6' in source,'growing B6=9 retains both adjacent reflected Q carries')
scalar=source.split('private theorem scalar_first_eighth',1)[1].split('private theorem actual_growing_sixth_adjacent',1)[0]
need(scalar.count('all_goals rcases bit_cases')==4 and 'rcases seventeen_or_eighteen x hlo hx' in scalar and 'all_goals simp_all [FirstEighthPairs, Compatible, labelClass]' in scalar,'new32-case family grounds all quotient values; no old enumeration invoked')
ct=reuse['canonical_transport'];need(ct['old_body'] in oldsource and ct['new_body'] in source and len(ct['replacements'])==6,'complete old and new canonical transport bodies')
x=ct['old_body']
for r in ct['replacements']:need(x.count(r['before'])==1,'canonical index adaptation exact once '+r['before']);x=x.replace(r['before'],r['after'])
need(x==ct['new_body'],'exact six-span canonical transport adaptation')
for r in reversed(ct['replacements']):need(x.count(r['after'])==1,'canonical inverse exact once '+r['after']);x=x.replace(r['after'],r['before'])
need(x==ct['old_body'],'full canonical transport inverse')
need(inputs['original37_records']==old['imports'] and inputs['original37_providers']==old['providers'] and len(old['imports'])==37,'all original37 input records and providers retained exactly')
extra=inputs['additional_accepted_component'];records=inputs['original37_records']+[extra];need(len(records)==38 and len({r['module'] for r in records})==38,'exact38 distinct accepted modules')
for r in records:
 n='reference/accepted_sources/'+r['module'].replace('.','/')+'.lean.txt';bb=raw(n);need(len(bb)==r['source']['bytes'] and sha(bb)==r['source']['sha256'],'entire accepted source body '+r['module']);need(re.findall(r'(?m)^import\s+(\S+)\s*$',bb.decode())==r['imports'],'actual complete import list '+r['module'])
need(extra['source']['sha256']=='6b3393c4689d0007ead2fb9500e0b1aa4c72e881d800f4b077437b102afa3b4b' and extra['object']['sha256']=='5334999956f407c3c0d48694b38b89d34018a75f5ef01fa0c3b4359027b873e2' and extra['object']['git_blob_sha1']=='f32a0ba719ad996bc44aa3040080d768dd159bd6','genuinely accepted original37 new object authority')
need(extra['trace'] is None and extra['canonical_replay_key'] is None and extra['object']['original_mode']==420 and extra['current_context']=={'restoration_performed':False,'mode':None,'receipt':None},'original modes and trace/key nulls kept; current restoration is not invented')
need(extra['original_unknown_fields']=={'compiler_binary_sha256':None,'full_std_inventory':None} and inputs['pending_current_restoration'] is True,'historical unknowns and pending current native restoration explicit')
need(receipt['status']=='passed' and receipt['source_commit']=='ee7eed670dbf3a207bb4f0a8bac183c84365f040' and len(receipt['stages'])==3 and all(r['returncode']==0 for r in receipt['stages']) and receipt['targets'][0]['object_sha256']==extra['object']['sha256'],'accepted original37 three-stage receipt preserved')
need(inputs['original_runtime']==receipt['runtime'] and inputs['original_runtime_inventory']==receipt['latest_postcheck']['runtime'] and inputs['original_runtime']['actual_runtime_entry_count']==5151,'entire5151 runtime metadata retained exactly')
graph={r['module']:r['imports'] for r in records};full={**graph,sn:[extra['module']]};need(graph==inputs['accepted_graph'] and full==inputs['complete_graph'] and len(full)==39 and sum(d.startswith('P196.') for v in full.values() for d in v)==68 and sum(d=='Std' for v in full.values() for d in v)==5,'exact39-node68-project5-Std complete closure')
seen=set();active=set()
def visit(n):
 if n=='Std':return
 need(n in full and n not in active,'closed acyclic dependency '+n)
 if n in seen:return
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);seen.add(n)
visit(sn);need(seen==set(full),'all accepted input modules reachable from new theorem')
mathematics=[{'stage':'width','finding':'Accepted seven-column history gives U6>=4 and SAME U0=1. If L=7, reflection gives U6=U0, a contradiction. No width premise is added.'},{'stage':'column6','finding':'Accepted Seventh support with U6=4 supplies Q5=16 and Q6=2. Exact U/T/R emissions, low carries and the reflected T carry force T6=9,R6=0 and all three reflected incoming column7 carries equal1.'},{'stage':'column7 lower bound','finding':'The three reflected carry1 equations first exclude x=9 and y=9. Grounded decimal emission equalities give y+20=2x+a and z+20=2y+1+b. With z>=9 and bits<=1, x>=17. Admissibility gives x<=18.'},{'stage':'SAME growing adjacency','finding':'The canonical transport is exactly the accepted private proof with the six explicit index edits. The actual three future nongrowth edges and same terminal palindrome yield Compatible B6 B7; exact growth arithmetic gives B6=9.'},{'stage':'finite conclusion','finding':'Only two values of x and four bits are split. q and v are substituted from the actual emission/growth equations before Compatible is simplified. The claimed ten-pair result remains subject to Lean compilation and replay.'}]
review={'schema':1,'status':'PASS_UNCOMPILED','reviewer':'/root','candidate':{'commit':'52a1b9dfbd6ae34e9c0e981717864a618c7b9667','tree':'b582c4172855e3855ee96f83a409f5acd6fbd027','packet_tree':tree['sha'],'root':prefix,'sole_parent':'435e84209b4311a1f77a254e258ea1d94f17fa50'},'independence':{'source_author':'/root/cap_continuation','reviewer_authored_source':False,'root_prior_role':'Root performed the lost exploratory extension model. That model is not a proof dependency and was not rerun. Current complete Lean source was independently authored by Cap.'},'module':sn,'endpoint':endpoint,'source':files['draft/OuterElevenFiveNineEighthFirstSupport.lean.txt'],'audit':files['draft/FullTypeAudit.lean.txt'],'original_public_binders':19,'original_telescope_premises':16,'literal_full_type':literal,'literal_expanded_audit_type':aliteral,'full_audit_text':audit,'exact_source_scope':{'accepted_inputs':38,'pending_imports':0,'new_modules':1,'endpoints':1},'graph':{'nodes':39,'project_edges':68,'Std_edges':5},'accepted_input_authority':inputs,'mathematical_findings':mathematics,'static_verification':{'checks':len(checks),'all_pass':True,'actual_git_body_bindings':65,'fresh_complete_remote_reads':12,'source_compilation_performed':False},'blocking_findings':[],'limitations':{'new_source_compiled':False,'new_native_acceptance':False,'model_original_complete_body_available':False,'model_counts_independently_recomputed':False,'actual_orbit_realization':False,'P196_resolved':False},'actions':{'Lean':0,'checker':0,'native':0,'finite_enumerations':0,'provider_original_acquisitions':0,'ref_mutations':0},'P196_status':'UNDECIDED'}
review['reviewer_protocol_correction']={'file':'reviewer_history/INITIAL_ASSUMPTION_CORRECTION.json','candidate_changed':False,'details':'Direct expanded audit is checked by exact endpoint application; no simpa spelling is required.'}
bindings={'schema':1,'candidate':review['candidate'],'checks':checks,'actual_files':[{'path':n,**v} for n,v in files.items()],'fresh_full_reads':[{'path':r['path'],'git_blob_sha1':r['sha'],'chars':len(r['content'])} for r in remote],'complete_closure':full,'source_design':design,'model_disclosure':model,'no_controlled_execution':True}
for n,v in [('INDEPENDENT_SOURCE_REVIEW.json',review),('INDEPENDENT_BINDINGS.json',bindings)]: (O/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'files':[{'name':n,**info((O/n).read_bytes())} for n in ['INDEPENDENT_SOURCE_REVIEW.json','INDEPENDENT_BINDINGS.json']]}))
