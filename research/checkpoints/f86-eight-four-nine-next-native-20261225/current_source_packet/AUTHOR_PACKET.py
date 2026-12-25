from pathlib import Path
import ast, hashlib, json, re, shutil
WORK=Path('/home/agent/uniform_eight49_next_source_0001'); OUT=WORK/'packet'
BASE=Path('/workspace/scratch/f86b97150128/root_eight_ninth42_review_0001/packet')
OLD31=Path('/home/agent/uniform_eight31_source_0001/packet')
PARENT='0baee11f343f7d0db7f445bcd8515af73b59e153'
PARENT_TREE='df66e4ec89e8b94b8ec03fb3bf5527497658da79'
ROOT='research/checkpoints/f86-ten-eight-four-nine-next-source-20261225'
BASE_ROOT='research/checkpoints/f86-ten-eight-ninth-compatibility-source-20261225'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext'
EIGHT='P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'
def ident(v):
 if isinstance(v,Path):v=v.read_bytes()
 if isinstance(v,str):v=v.encode()
 return {'bytes':len(v),'sha256':hashlib.sha256(v).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest(),'mode':'100644'}
def save(name,obj):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 if not isinstance(obj,str):obj=json.dumps(obj,ensure_ascii=False,indent=2)+'\n'
 p.write_text(obj);return ident(p)
reuses=[]
def copy(src,dst,commit='c065e0c6308ab1f319d3a881cecd6b5ac11c42cc',path=None):
 p=OUT/dst;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
 reuses.append({'file':dst,**ident(p),'origin':{'repository':'taco-jpg/p196-algorithm','commit':commit,'path':path or BASE_ROOT+'/'+str(src.relative_to(BASE))}})
for fn in ['ACCEPTED_INPUTS42.json','ACCEPTED42_HANDOFF.json','ACCEPTED_SOURCE_IDENTITIES.json']:copy(BASE/fn,'authority/'+fn)
for p in sorted((BASE/'reference/accepted_sources').rglob('*.lean.txt')):copy(p,str(p.relative_to(BASE)))
for p in sorted((BASE/'accepted_eight').rglob('*')):
 if p.is_file():copy(p,str(p.relative_to(BASE)))
copy(BASE/'draft/OuterElevenTenEighthNinthCompatibility.lean.txt','reference/SourceOnlyEight42.lean.txt')
copy(BASE/'API_BINDINGS.json','reference/SourceOnlyEight42.API_BINDINGS.json')
copy(BASE.parent/'INDEPENDENT_SOURCE_REVIEW.json','reference/SourceOnlyEight42.INDEPENDENT_SOURCE_REVIEW.json',path=BASE_ROOT+'/INDEPENDENT_SOURCE_REVIEW.json')
copy(BASE/'prior/OuterElevenTenNinthEightEighthContinuation.lean.txt','reference/SourceOnlyOriginal35.lean.txt')
copy(BASE/'prior/INDEPENDENT_EIGHT_EIGHTH_SOURCE_REVIEW.json','reference/SourceOnlyOriginal35.INDEPENDENT_SOURCE_REVIEW.json')
for src,dst in [('draft/OuterElevenTenEighthThirtyOneSupport.lean.txt','reference/SourceOnlyThirtyOne.lean.txt'),('SOURCE_STATUS.json','reference/SourceOnlyThirtyOne.STATUS.json'),('SOURCE_COMPOSITION.json','reference/SourceOnlyThirtyOne.COMPOSITION.json')]:
 copy(OLD31/src,dst,PARENT,'research/checkpoints/f86-ten-eight-thirty-one-support-source-20261225/'+src)
save('AUTHOR_SOURCE.py',(WORK/'build_source.py').read_text())
source=(OUT/'draft/OuterElevenTenEightFourNineNext.lean.txt').read_text();audit=(OUT/'FullTypeAudit.lean.txt').read_text()
ep=json.loads((OUT/'ENDPOINTS.json').read_text()); data=json.loads((OUT/'FINITE_DATA_CHECK.json').read_text()); composition=json.loads((OUT/'EXACT_REUSED_SPANS.json').read_text())
base_graph=json.loads((BASE/'SOURCE_CLOSURE.json').read_text())['accepted_graph'];graph=dict(base_graph);graph[MODULE]=[EIGHT]
seen=set();order=[]
def visit(m,active):
 if m=='Std':return
 assert m in graph and m not in active,m
 if m in seen:return
 for d in graph[m]:visit(d,active|{m})
 seen.add(m);order.append(m)
visit(MODULE,set())
project_edges=sum(d!='Std' for ds in graph.values() for d in ds);std_edges=sum(d=='Std' for ds in graph.values() for d in ds)
assert len(base_graph)==42 and seen==set(graph) and (len(graph),project_edges,std_edges)==(43,79,5)
save('SOURCE_CLOSURE.json',{'schema':1,'status':'SOURCE_ONLY_CLOSED_ACCEPTED_DEPENDENCY_GRAPH','accepted_inputs':42,'pending_imports':[],'new_modules':1,'endpoints':1,'total_nodes':43,'project_edges':79,'standard_edges':5,'direct_imports':[EIGHT],'accepted_graph':base_graph,'target_graph':{MODULE:[EIGHT]},'graph':graph,'topological_order':order,'all_nodes_reachable':True,'new_source_acceptance':None,'new_object':None,'qualification':'Only accepted EightContinuation is imported. Pending31/Eight42 proof text is reused as new private code, not as admitted dependencies.'})
save('SOURCE_STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','author':'/root/uniform_gluing','source':{'file':'draft/OuterElevenTenEightFourNineNext.lean.txt',**ident(source)},'audit':{'file':'FullTypeAudit.lean.txt',**ident(audit)},'exact_source_scope':{'new_modules':1,'endpoints':1},'accepted_inputs':42,'pending_imports':[],'independent_source_review':None,'native_acceptance':None,'new_object':None,'related_pending_sources':[{'commit':PARENT,'status':'SOURCE_ONLY_UNCOMPILED','imported':False},{'commit':'e38454022a8ffc08819593ca56689a5f80ebeb09','status':'ORIGINAL_RUN_SUCCESS_REPORTED_ROOT_BYTE_ACCEPTANCE_PENDING','reported_run':51857090650,'imported':False}],'Lean_processes':0,'controller_executions':0,'provider_acquisitions':0,'artifact_acquisitions':0,'ref_mutations':0,'limitations':['No Lean compilation or kernel acceptance is claimed for this candidate.','Finite model survivors are necessary local support only, not actual196 realizability.','Resource fit is unmeasured; existing source options are retained.']})
save('MATHEMATICAL_COMPOSITION.json',{'schema':1,'original_binders':17,'original_premises':14,'conclusion_branch_conditions':['U4=9','U5=8','U7=4','U8=9'],'incoming':{'SAME_rows':'A=columnSum a V at orbit196(t-2), P=columnSum p W at orbit196(t-1), U=columnSum d L at orbit196(t)','A8':[6,15],'P8':8,'P9_interval':[5,16],'P9_by_U9':{'9':[10],'14':[6,15],'16':[8],'17':[9],'18':[9]},'P_cut_W_minus_10_by_U9':{'17':0,'18':1},'argument':'SAME A7=11 bounds P8<=11. SAME P7=1 emission and U8=9 force P8=8. The A7=11 emission then forces A8=6 or15; its next delayed digit lies in[5,7], giving5<=P9<=16 for every next A9 digit. The SAME P growing emission at9 then gives the displayed P9 alternatives and fixes its width-minus10 carry for U9=17/18.'},'future':{'prefix':[1,7,15,10,9,8,3,4,9],'U9':[9,14,16,17,18],'Q6_U9_Q9':data['joint_Q6_U9_Q9'],'rows':'U,T,R,Q at widthL; B,C,D at widthL+1','actual_cuts':['U(L-10)','T(L-10)','R(L-10)','Q(L-10)','B((L+1)-10)','C((L+1)-10)'],'terminal_small':'SAME canonical transports and original t+7 palindrome through canonical_three_nongrowth_small.','finite':'19 coefficients times64 bits;19 guarded Boolean rows with rfl leaves.'},'public_witness_identity':'Returns exactly the a,p,V,W obtained from the accepted EightContinuation call, with both canonical words and growing edge equalities.','width_age':'No added premise. Width10 comes from accepted EightContinuation; V>=15 is derived from symmetry of that same grandpredecessor.','actual_word_realizability_asserted':False,'full_branch_exclusion_asserted':False})
save('SCOPE_AND_NON_DUPLICATION.json',{'schema':1,'root_owned_task':'p196-r64-ten-ninth-eight-eighth-column-continuation','root_reported_fence':2,'assignment':'SAME Ten U7=4,U8=9 next-column support','Serotine_scope_check':{'source':'Root relayed current-session event8406; no private session sharing or duplicate identity','agent':129,'event':8406,'task':'p196-1715-fourth-10-11-14-ancestry-r91','refs':['ac262440101f9dc9659b3d7bbbf63ad7d8aadc64','27a117998e9903f40c1cd7e25bb775bf7808a0f7'],'peer_scope':'FiveNineThirteen Q5=16,U10=5,Q11=9; phase4 NineRunState at12 and first-four/center continuation.','generic_peer_run_lemmas_used':False},'repository_scope':'Accepted42 source inventory and preserved35/31/42 endpoints inspected. This fixed Ten branch advances to U9 using the same two growing predecessors.','repeated_three_growth_nine_column_model':False,'repeated_Eight42_tables':False,'new_bounded_data':'Fixed-prefix ten-coordinate future1216 plus incoming76 assignments only.','novelty_limit':'Bounded inventory and relayed-current-scope check, not an exhaustive claim about every historical private result.'})
save('PROVENANCE.json',{'schema':1,'sole_parent':PARENT,'parent_tree':PARENT_TREE,'accepted_parent':'af3220fe271042667bcbff42508af6da46e621b4','all42_manifest_records_preserved':True,'modes_nulls_keys_preserved':True,'reused_bodies':reuses,'copied_source_code_is_uncompiled':True,'author_checks_are_not_independent':True})
checks=[]
def check(name,actual,expected=True):
 assert actual==expected,(name,actual,expected)
 checks.append({'name':name,'actual':actual,'expected':expected,'passed':True})
check('single_public_endpoint',re.findall(r'^theorem (\S+)',source,re.M),[ep['endpoint'].split('.')[-1]])
check('single_accepted_import',re.findall(r'^import (\S+)',source,re.M),[EIGHT])
check('literal_audit_type',audit[audit.index('example')+7:audit.index(' := by',audit.index('example'))],ep['literal_type'])
old=(BASE/'prior/OuterElevenTenNinthEightEighthContinuation.lean.txt').read_text()
start=old.index('theorem actual196_0001000')
header=old[old.index('\n    (t : Nat)',start):old.index(' :\n',start)+2]
check('original_telescope',ep['literal_type'].split(' :\n')[0]+' :',header)
check('no_proof_escape',not bool(re.search(r'\b(sorry|admit|axiom|native_decide)\b',source)))
check('no_universal_decide','all_goals decide' not in source)
check('rfl_rows',source.count('all_goals rfl'),19)
check('future_assignments',data['future_assignments'],1216)
check('future_survivors',data['future_survivor_rows'],119)
check('joint_cases',data['joint_count'],21)
check('U9_support',data['U9_support'],[9,14,16,17,18])
check('incoming_assignments',data['incoming_assignments'],76)
check('accepted_count',len(base_graph),42);check('graph_nodes',len(graph),43)
check('project_edges',project_edges,79);check('Std_edges',std_edges,5)
check('all_nodes_reachable',seen==set(graph))
for r in reuses:check('reused:'+r['file'],ident(OUT/r['file']),{k:r[k] for k in ['bytes','sha256','git_blob','mode']})
origins={'e38454022a8ffc08819593ca56689a5f80ebeb09':(BASE/'draft/OuterElevenTenEighthNinthCompatibility.lean.txt').read_text(),'57d61d9d688d08fa6fc237f01ba82e4919822b03':old}
def getdecl(text,name):
 m=re.search(r'^private (?:structure|theorem|def|abbrev) '+re.escape(name)+r'\b',text,re.M);assert m,name
 e=re.search(r'^(?:private )?(?:structure|theorem|def|abbrev) ',text[m.end():],re.M)
 return text[m.start():m.end()+e.start() if e else len(text)].rstrip()+'\n\n'
for r in composition['spans']:
 original=getdecl(origins[r['origin']],r['name'])
 check('original_span:'+r['name'],ident(original),{k:r[k] for k in ['bytes','sha256','git_blob','mode']})
 check('exact_span_count:'+r['name'],source.count(original),1)
physical=source[source.index('private theorem physical_next_support'):source.index('private theorem canonical_growth_three_small')]
for row in ['U','T U L','R U L','Q U L','B','C']:
 check('actual_cut:'+row,('carry '+('('+row+')' if ' ' in row else row)) in physical)
for i in range(10):check('terminal_coordinate_'+str(i),f'hsmall {i} (Nat.lt_of_lt_of_le (by decide : {i} < 10) hLg)' in physical)
check('actual_bounded_z','let z : Fin 19 := ⟨U 9, Nat.lt_succ_of_le (hU.2.2.1 9 (by omega))⟩' in physical)
check('fixed_seed','readTen U = seedTen 4 9 z.val' in physical)
for p in range(12):
 for b in range(2):check(f'P8_scalar_{p}_{b}',9!=p%10+(1+(p+b)//10)%10 or p==8)
for a in range(19):
 for b in range(2):check(f'A8_scalar_{a}_{b}',8!=(a+1)%10+(11+(a+b)//10)%10 or a in [6,15])
for a in [6,15]:
 for b in range(2):check(f'delayed_{a}_{b}',5<=(a+b)%10<=7)
for b in range(2):check(f'eleven_delayed_{b}',(11+b)%10<=2)
check('next_incoming_assignments',data['next_incoming_assignments'],24)
for p in range(5,17):
 for b in range(2):
  z=p%10+(8+(p+b)//10)%10
  check(f'next_incoming_{p}_{b}',(z!=9 or p==10) and (z!=14 or p in [6,15]) and (z!=16 or p==8) and (z!=17 or (p,b)==(9,0)) and (z!=18 or (p,b)==(9,1)))
check('actual_next_cut','carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10)' in source)
for p in [WORK/'build_source.py',Path(__file__)]:ast.parse(p.read_text())
save('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'PASS_AUTHOR_STATIC_CHECKS_UNCOMPILED','check_count':len(checks),'checks':checks,'Lean_processes':0,'controller_executions':0,'provider_restorations':0,'artifact_acquisitions':0,'ref_mutations':0,'independent_review':False})
save('README.md','''# SAME Ten four-nine next-column support — source only

The complete original17-binder/14-premise theorem selects U4=9,U5=8,U7=4,U8=9. It proves necessary U9 support {9,14,16,17,18}, with21 correlated (Q6,U9,Q9) possibilities and the original Q7/Q8 alternatives. It also returns the SAME canonical two-growing predecessor history, with A8 in {6,15}, P8=8, and5<=P9<=16. The SAME P->U emission couples U9=9/14/16 to P9=10/{6,15}/8; U9=17/18 forces P9=9 and its actual width-minus10 carry to0/1, respectively.

The incoming bound is a symbolic consequence of the actual A->P->U equations. The future calculation covers exactly19 next coefficients and64 bits. Every bit is instantiated from the actual carry of its own successive row; all ten terminal coordinates come from the original t+7 palindrome. No realizability or full-branch contradiction is asserted.

Only genuinely accepted EightContinuation is imported. All42 original input records, modes, trace/key nulls, and provider authorities remain unchanged. The pending31 and Eight42 sources remain historical references. Copied private code is new uncompiled code, not imported acceptance.

FullTypeAudit.lean.txt contains the full literal endpoint, including both canonical witnesses and growing-edge identities. The graph has43 nodes,79 project edges and5 Std edges. Author execution is limited to bounded Python arithmetic and static source/JSON checks. Independent review and native execution remain pending.
''')
save('AUTHOR_PACKET.py',Path(__file__).read_text())
files=sorted(p for p in OUT.rglob('*') if p.is_file() and p.name not in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json'])
rows=[{'file':str(p.relative_to(OUT)),**ident(p)} for p in files]
save('SOURCE_MANIFEST.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','files':rows,'excludes':['SOURCE_MANIFEST.json','BODY_BINDINGS.json']})
rows.append({'file':'SOURCE_MANIFEST.json',**ident(OUT/'SOURCE_MANIFEST.json')})
save('BODY_BINDINGS.json',{'schema':1,'files':sorted(rows,key=lambda x:x['file']),'excludes':['BODY_BINDINGS.json']})
all_rows=[{'file':str(p.relative_to(OUT)),**ident(p)} for p in sorted(OUT.rglob('*')) if p.is_file()]
plan={'repository':'taco-jpg/p196-algorithm','parent':PARENT,'base_tree':PARENT_TREE,'packet_root':ROOT,'file_count':len(all_rows),'total_bytes':sum(r['bytes'] for r in all_rows),'records':all_rows,'new_paths':[r['file'] for r in all_rows if r['file'] not in {x['file'] for x in reuses}],'source':ident(source),'audit':ident(audit),'author_check_count':len(checks)}
(WORK/'PUBLICATION_PLAN.json').write_text(json.dumps(plan,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:v for k,v in plan.items() if k not in ['records','new_paths']},indent=2))
