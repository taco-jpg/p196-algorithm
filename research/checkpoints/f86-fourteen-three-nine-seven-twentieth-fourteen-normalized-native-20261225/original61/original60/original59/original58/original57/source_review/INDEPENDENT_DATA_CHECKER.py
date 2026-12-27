"""Pure DATA review. No Lean, model, network, controller, original or ref actions."""
import collections, hashlib, json, pathlib, re, runpy, sys
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport'
SOURCE=NAME+'.lean.txt'
COMMIT='d83c83c857fe4a57c31ea5ef278da8003885bf6b'
TREE='a3660715b540eefacbb1a8ab9a56fd69b1aeb54a'
PACKET='4e84c1ecf48c325914427e9a99176c148e811c73'
ROOT='research/checkpoints/f86-fourteen-three-nine-seventeenth-normalization-source-20261225'
PARENT='b12865accda83f91cac2cdaa06e65a5f2dc1d9c2'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ser(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def flat(s):return re.sub(r'\s+',' ',s).strip()
def words(s):
 out=[];start=0;depth=0
 for i,c in enumerate(s):
  if c in '([{':depth+=1
  elif c in ')]}':depth-=1
  if c.isspace() and depth==0:
   if start<i:out.append(s[start:i])
   start=i+1
 if start<len(s):out.append(s[start:])
 return out
def decl(s):
 ms=list(re.finditer(r'^(?:private )?theorem (\w+)',s,re.M));out={}
 for i,m in enumerate(ms):
  end=ms[i+1].start() if i+1<len(ms) else s.index('\n#print axioms',m.end());h=s.index(':=',m.end())
  out[m[1]]={'start':m.start(),'end':end,'header':s[m.start():h],'body':s[h:end]}
 return out
def annotation(s):
 prefix,term=s.split(':=',1);a,X,N,num=words(term.strip())[:4];i=int(num);j=i+1
 if a=='row_high':t=f'carry {X} ({N} - {i}) = ({X} {i} + carry {X} ({N} - {j})) / 10'
 elif a=='row_ng':t=f'nextColumns {X} {N} {i} = ({X} {i} + carry {X} {i}) % 10 + ({X} {i} + carry {X} ({N} - {j})) % 10'
 elif a=='row_grow':t=f'nextColumns {X} {N} {j} = ({X} {j} + carry {X} {j}) % 10 + ({X} {i} + carry {X} ({N} - {j})) % 10'
 else:raise ValueError(a)
 return flat(prefix),flat(term),flat(t),{'api':a,'row':X,'width':N,'index':i,'next_index':j}
def verify(path):
 p=pathlib.Path(path);cp=p/'inputs/current';checks=[]
 def ck(n,v,d=None):checks.append({'name':n,'passed':bool(v),'detail':d})
 def b(n):return (p/n).read_bytes()
 def j(n):return json.loads(b(n))
 recipe=j('INDEPENDENT_INPUT_RECIPE.json')
 for r in recipe['inputs']:ck('input:'+r['path'],fp(b(r['path']))==r['identity'],r['identity'])
 g=j('ACTUAL_GIT_INPUTS.json');rows={r['path']:r for r in g['current_rows']};tree={r['path']:r for r in g['current_packet_tree']['tree'] if r['type']=='blob'}
 ck('raw_commit',g['current_commit']['sha']==COMMIT and g['current_commit']['tree']['sha']==TREE)
 ck('raw_sole_parent',[x['sha'] for x in g['current_commit']['parents']]==[PARENT])
 ck('raw_packet',g['current_packet_tree']['sha']==PACKET and not g['current_packet_tree']['truncated'])
 ck('exact15_current_paths',len(rows)==len(tree)==15 and set(rows)==set(tree))
 for n,r in rows.items():
  f=fp((cp/n).read_bytes());a=tree[n]
  for k in f:ck('current:'+n+':'+k,f[k]==r[k])
  ck('actual_tree:'+n,(a['sha'],a['size'],a['mode'])==(f['git_blob_sha1'],f['bytes'],f['mode']))
 sp=g['current_path_spine'];ck('spine_root',sp[0]['tree']==TREE)
 for i,n in enumerate(ROOT.split('/')):
  a=next(x for x in sp[i]['entries'] if x['path']==n);dest=PACKET if i==2 else sp[i+1]['tree'];ck('spine:'+n,a['type']=='tree' and a['sha']==dest)
 delta=g['current_changes'];ck('normal_parent',delta['sha']==COMMIT and delta['tree']==TREE and delta['parents']==[PARENT])
 ck('exact15_additions',len(delta['files'])==15 and {x['filename'] for x in delta['files']}=={ROOT+'/'+n for n in rows} and all(x['status']=='added' and x['sha']==rows[x['filename'][len(ROOT)+1:]]['git_blob_sha1'] for x in delta['files']))
 rd=g['current_whole_body_readbacks'];ck('15_fresh_complete_reads',len(rd)==15 and {r['path'] for r in rd}==set(rows) and all(r['complete_remote_read'] for r in rd))
 old=(cp/'prior/FailedSource.lean.txt').read_text();new=(cp/SOURCE).read_text();audit=(cp/'FullTypeAudit.lean.txt').read_text();od=decl(old);nd=decl(new)
 ck('36_headers',len(od)==len(nd)==36 and list(od)==list(nd))
 for n in od:ck('unchanged_header:'+n,od[n]['header']==nd[n]['header'])
 ops=json.loads((cp/'REPAIR_OPERATIONS.json').read_text())['operations'];s=old;owners=[];ck('45_operations',len(ops)==45)
 for i,o in enumerate(ops):
  pos=o['offset'];ck('forward_span:'+str(i),s[pos:pos+len(o['before'])]==o['before'],o['kind']);ds=decl(s);names=[n for n,r in ds.items() if r['start']<=pos<r['end']];owners.append(names[0] if names else 'provenance_comment');s=s[:pos]+o['after']+s[pos+len(o['before']):]
  if o['kind']=='concrete_definitional_row_type':
   name,term,typ,shape=annotation(o['before']);head,proof=o['after'].split(':=',1);pre,t=head.split(':',1)
   ck('annotation_same_name:'+str(i),flat(pre)==name);ck('annotation_same_proof:'+str(i),flat(proof)==term);ck('annotation_derived_type:'+str(i),flat(t)==typ,shape)
 ck('whole_forward',s==new)
 for i in reversed(range(len(ops))):
  o=ops[i];pos=o['offset'];ck('inverse_span:'+str(i),s[pos:pos+len(o['after'])]==o['after'],o['kind']);s=s[:pos]+o['before']+s[pos+len(o['after']):]
 ck('whole_inverse',s==old)
 counts=dict(collections.Counter(o['kind'] for o in ops));ck('operation_classes',counts=={'accurate_prior_failure_provenance':1,'concrete_definitional_row_type':35,'match_local_B_nongrowth_equality':4,'match_first_prefix_local_B_equality':1,'match_second_prefix_local_B_equalities':1,'match_sixteenth_local_equalities':1,'match_seventeenth_local_equalities':1,'explicit_carry_zero_base_case':1},counts)
 for n in od:
  if n not in owners:ck('unedited_body:'+n,od[n]['body']==nd[n]['body'])
 for n in ['future_excludes_sixteen','future_zero_pair','future_sixteenth_nine','future_seventeenth_range']:
  s=nd[n]['body'];ck('local_B_normalization:'+n,'let B := nextColumns q L\n  let C := nextColumns B (L + 1)\n  change carry B (L + 1) = 0 at hB0' in s);ck('same_local_C:'+n,'NormalizationBridge.admissible_next B (L + 1) hB' in s and 'simpa only [nextWidth, hB0, if_true]' in s)
 for n,i in [('future_sixteenth_nine',16),('future_seventeenth_range',17)]:
  for row in ['B','C']:
   ck('local_low:'+n+row,f'change carry {row} {i} = 0 at h{row}l{i}' in nd[n]['body']);ck('local_high:'+n+row,f'change carry {row} ((L + 1) - {i}) = 1 at h{row}h{i}' in nd[n]['body'])
 ck('prefix_B13','change B 13 = 0 at hB13' in nd['future_zero_pair']['body']);ck('prefix_B14_twice',new.count('change carry B 14 = 0 at hBl14')==2)
 ck('carry_zero_base','have hLow1 : carry P 1 = 1 := by simp only [carry, hP0]' in nd['incoming_nine_bound']['body'])
 typ=json.loads((cp/'PUBLIC_TYPES.json').read_text());ot=json.loads((cp/'prior/PUBLIC_TYPES.json').read_text());ep=typ['endpoint'].split('.')[-1]
 for k in ['complete_source_type','complete_literal_audit_type','prior_complete_source_type','prior_complete_literal_audit_type','new_appendix','audit']:ck('unchanged_type:'+k,typ[k]==ot[k])
 ck('source_full_type','theorem '+ep+typ['complete_source_type']+' := by' in new);ck('literal_full_type','example'+typ['complete_literal_audit_type']+' := by' in audit)
 ck('initial_LF',typ['complete_source_type'].startswith('\n') and typ['complete_literal_audit_type'].startswith('\n'))
 telescope=typ['complete_source_type'].split(' :\n',1)[0];binders=[]
 for t in words(telescope):
  ck('explicit_binder:'+str(len(binders)),t.startswith('(') and t.endswith(')') and ':' in t);binders.extend(t[1:t.index(':')].strip().split())
 expected=['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']
 ck('17_exact_binders',binders==expected,binders);ck('14_original_premises',len([n for n in binders if n not in ['t','d','L']])==14)
 prefix='columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →'
 ck('five_implications',prefix in typ['complete_source_type'] and prefix in typ['complete_literal_audit_type']);ck('reported_17_14_five',(typ['original_binders'],typ['original_premises'],typ['conclusion_implications'])==(17,14,5))
 ck('literal_application','exact '+typ['endpoint']+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)
 ck('whole_old_conclusion','refine ⟨hOld, ?_⟩' in nd[ep]['body'] and typ['new_appendix'] in typ['complete_source_type'])
 ck('branch_is_conclusion_antecedent','columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →' in typ['new_appendix'])
 ck('imports_options_namespaces',re.findall(r'^(?:import|open|set_option|namespace|end) .+$',new,re.M)==re.findall(r'^(?:import|open|set_option|namespace|end) .+$',old,re.M))
 ck('no_proof_escape',not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|implemented_by|unsafe|run_tac)\b|^axiom\b',new,re.M))
 ck('source_binding',typ['source']=={'file':SOURCE,**fp(new)});ck('audit_binding',typ['audit']=={'file':'FullTypeAudit.lean.txt',**fp(audit)})
 pr=j('authority/PRIOR_SOURCE_REVIEW.json');pb=j('authority/PRIOR_SOURCE_BINDINGS.json')
 ck('prior_genuine_review',pr['schema']==1 and pr['status']=='PASS_UNCOMPILED' and pr['candidate']['commit']=='3d7608206cec5c4989f445c2ad6d47128b332f78')
 ck('prior_review_raw_parent',g['prior_review_commit']['sha']=='ff53e43fd23d9938c9502ffd681e6db540cd6e56' and [x['sha'] for x in g['prior_review_commit']['parents']]==[pr['candidate']['commit']])
 for n,local in [('INDEPENDENT_SOURCE_REVIEW.json','authority/PRIOR_SOURCE_REVIEW.json'),('INDEPENDENT_BINDINGS.json','authority/PRIOR_SOURCE_BINDINGS.json')]:
  sha=fp(b(local))['git_blob_sha1'];ck('prior_actual_published_body:'+n,any(x['filename'].endswith('/'+n) and x['sha']==sha and x['status']=='added' for x in g['prior_review_changes']['files']))
 ck('reviewed_source_is_actual_failure',pr['source']=={'file':SOURCE,**fp(old)});ck('prior_audit_exact',pr['audit']==typ['audit'])
 for k in ['complete_source_type','complete_literal_audit_type']:ck('prior_review_type:'+k,pr[k]==typ[k])
 ck('prior_type_binding_exact',pb['full_types']==ot)
 oldrows={x['path']:x for x in pb['whole_current_rows']};oldtree={x['path']:x for x in g['prior_source_packet_tree']['tree'] if x['type']=='blob'}
 ck('prior69_tree_scope',len(oldrows)==len(oldtree)==69 and set(oldrows)==set(oldtree))
 for n,r in oldrows.items():
  a=oldtree[n];ck('prior_tree:'+n,(a['sha'],a['size'],a['mode'])==(r['git_blob_sha1'],r['bytes'],r['mode']))
 for local,prior in [('prior/PUBLIC_TYPES.json','PUBLIC_TYPES.json'),('PRIOR_EXACT_SOURCE_CLOSURE.json','EXACT_SOURCE_CLOSURE.json')]:ck('prior_metadata:'+local,fp((cp/local).read_bytes())=={k:oldrows[prior][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 ck('one_LF_qualification_retained',pr['genuine_prior_source_review']['identity']['bytes']==33951 and pr['genuine_prior_source_review']['current_qualified_copy']['bytes']==33952 and bool(pr['qualifications']['prior_review_LF']))
 c=json.loads((cp/'EXACT_SOURCE_CLOSURE.json').read_text());prior=json.loads((cp/'PRIOR_EXACT_SOURCE_CLOSURE.json').read_text());rev=json.loads(json.dumps(c));rev['current_target']['source']=prior['current_target']['source'];rev['qualification']=prior['qualification'];ck('whole_closure_inverse',rev==prior)
 ck('historical54_3_1',(c['accepted_inputs'],c['pending_dependencies'],c['new_modules'],c['endpoints'])==(54,3,1,1))
 graph=dict(c['graph']);order=c['topological_order'];pos={n:i for i,n in enumerate(order)};ck('58_nodes',len(graph)==len(order)==len(set(order))==58 and set(graph)==set(order));pe=se=0
 for n,imports in graph.items():
  ck('unique_imports:'+n,len(imports)==len(set(imports)))
  for dep in imports:
   if dep.startswith('P196.'):
    pe+=1;ck('project_edge:'+n+'<-'+dep,dep in pos and pos[dep]<pos[n])
   else:se+=1;ck('standard_edge:'+n+'<-'+dep,dep=='Std')
 ck('95project_5Std',(pe,se)==(95,5) and (c['project_edges'],c['standard_edges'])==(pe,se))
 records=c['accepted_records'];ck('54_original_records',len(records)==54 and len({r['module'] for r in records})==54 and records==prior['accepted_records'])
 for i,r in enumerate(records):
  ck('accepted_imports:'+str(i),r['imports']==graph[r['module']]==c['accepted_graph'][r['module']]);ck('source_provider:'+str(i),r['source']==prior['accepted_records'][i]['source']);ck('object_provider:'+str(i),r['object']==prior['accepted_records'][i]['object'])
 for i,t in enumerate(c['pending_targets']):
  ck('pending_descriptor:'+str(i),t==prior['pending_targets'][i])
  if 'source_imports' in t:ck('pending_imports:'+str(i),t['source_imports']==graph[t['module']])
  else:ck('pending_prior_graph_imports:'+str(i),t['label']=='ThreeFifteenth' and graph[t['module']]==dict(prior['graph'])[t['module']])
 ck('current_import_graph',re.findall(r'^import (\S+)$',new,re.M)==graph[typ['module']]);ck('current_graph_source',c['current_target']['source']==typ['source'])
 ck('no_current_object_admission',c['current_target']['object'] is None and c['current_target']['native_admission'] is None);ck('scope_not_relabelled',c['qualification'].startswith('Historical 54 accepted records'))
 for h in pb['API_bindings']['headers']:
  raw=b('api/'+pathlib.PurePosixPath(h['provider_file']).name);s=raw.decode()
  ck('API_provider:'+h['name'],fp(raw)==h['provider_identity']);ck('API_header:'+h['name'],h['header'] in s and fp(h['header'])==h['header_identity']);ck('API_byte_offset:'+h['name'],raw[h['provider_utf8_start']:h['provider_utf8_start']+h['header_identity']['bytes']]==h['header'].encode())
 fd=b('api/Foundation.lean.txt').decode()
 ck('actual_carry_definition','def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10' in fd)
 ck('actual_nextWidth_definition','def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1' in fd)
 ck('unchanged_reflected_formula','carry X (N - i) = (X i + carry X (N - (i + 1))) / 10' in nd['row_high']['header'])
 ck('unchanged_low_formula','carry X (i + 1) = (X i + carry X i) / 10' in nd['row_low']['header'])
 run=json.loads((cp/'prior/OriginalRun.json').read_text());log=(cp/'prior/OriginalCompileFailure.log').read_text()
 ck('failed_original_four_stages',run['status']=='failed' and run['native_processes_started']==4 and len(run['stages'])==4)
 ck('exact_original_outcome',[x['returncode'] for x in run['stages']]==[0,0,0,1] and [x['status'] for x in run['stages']]==['passed']*3+['failed'])
 ck('first_target_only',len(run['targets'])==1 and run['targets'][0]['module'].endswith('ThreeFifteenthSupport'))
 ck('original_compile_log_binding',run['stages'][-1]['log_sha256']==fp(log)['sha256'])
 failure=g['failure_commit'];ck('original_custody_commit',failure['sha']==PARENT)
 for n in ['prior/FailedSource.lean.txt','prior/OriginalCompileFailure.log','prior/OriginalRun.json','FullTypeAudit.lean.txt']:
  sha=fp((cp/n).read_bytes())['git_blob_sha1'];ck('custody_exact_original:'+n,any(x['sha']==sha for x in failure['files']))
 errors=list(re.finditer(r'^P196/[^\n]+?\.lean:(\d+):(\d+): error: (.*)$',log,re.M));ck('25_original_errors',len(errors)==25)
 ck('exact_error_lines',[int(m[1]) for m in errors]==[748,770,784,798,811,836,846,872,883,927,946,946,951,955,957,959,981,1003,1030,1042,1075,1267,1360,1361,1362])
 diagnostics=[]
 for i,m in enumerate(errors):
  line=int(m[1]);point=sum(len(x)+1 for x in old.split('\n')[:line-1]);owner=next((n for n,r in od.items() if r['start']<=point<r['end']),None);related=[k for k,n in enumerate(owners) if n==owner];end=errors[i+1].start() if i+1<len(errors) else len(log)
  ck('actual_error_repair_coverage:'+str(i),owner is not None and bool(related),{'line':line,'declaration':owner,'operations':related})
  diagnostics.append({'index':i,'line':line,'column':int(m[2]),'message':m[3],'declaration':owner,'operation_indices':related,'complete_error_block':fp(log[m.start():end])})
 ck('failed_sorryAx_stays_rejected','sorryAx' in log and 'sorryAx' not in new)
 ck('same_selected_predecessor','exact ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0, hP1, hSeed⟩' in nd['actual_incoming_three_seed']['body'])
 for marker in ['have hW17 : 17 ≤ W','have hW19 : 19 ≤ W','have hs : P 0 = P 16','have hs : P 1 = P 16','have emit18 : U 18 =']:
  ck('internal_incoming_width:'+marker,marker in nd['incoming_nine_bound']['body'])
 ck('width_before_P18',nd['incoming_nine_bound']['body'].index('have hW19')<nd['incoming_nine_bound']['body'].index('have emit18'))
 ck('actual_future_same_history','actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal' in nd[ep]['body'])
 ck('L20_derived_not_assumed','have hL20 : 20 ≤ L := by omega' in nd[ep]['body'] and '20 ≤ L' not in telescope)
 ck('same_predecessor_bound_used','have hu18bound := hIncoming18 hu17' in nd[ep]['body'])
 author=runpy.run_path(str(cp/'VERIFY_REPAIR_DATA.py'))['verify'](cp);ab=ser(author);ck('exact166_author_report',author['check_count']==166 and author['failed']==0 and ab==(cp/'AUTHOR_DATA_CHECKS.json').read_bytes(),fp(ab))
 failed=[x['name'] for x in checks if not x['passed']]
 return {'schema':1,'status':'PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED' if not failed else 'FAIL_INDEPENDENT_SOURCE_DATA','candidate_commit':COMMIT,'source':fp(new),'audit':fp(audit),'check_count':len(checks),'failed':failed,'author_check_count':166,'author_report_byte_exact':ab==(cp/'AUTHOR_DATA_CHECKS.json').read_bytes(),'operation_counts':counts,'diagnostic_bindings':diagnostics,'checks':checks,'scope':{'accepted_inputs':54,'historical_pending_dependencies':3,'new_modules':1,'endpoints':1,'nodes':58,'project_edges':95,'standard_edges':5},'execution':{'Lean':0,'models':0,'controllers':0,'project_helpers':0,'original_requests':0,'ref_mutations':0},'P196':'UNDECIDED'}
if __name__=='__main__':
 r=verify(sys.argv[1]);out=pathlib.Path(sys.argv[2]);out.parent.mkdir(parents=True,exist_ok=True);data=ser(r);out.write_bytes(data);print(json.dumps({'status':r['status'],'check_count':r['check_count'],'failed':r['failed'],'report':fp(data)}))
 if r['failed']:sys.exit(1)
