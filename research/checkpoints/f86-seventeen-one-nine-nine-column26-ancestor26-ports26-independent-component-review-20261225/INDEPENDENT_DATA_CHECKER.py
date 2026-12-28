"""Read-only saved component evidence. Never invokes Lean, checker, driver or old suites."""
from pathlib import Path
import ast,copy,gzip,hashlib,json,re,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev|lemma)\s+(\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)].rstrip() for i,m in enumerate(ms)}
def public_types(s):
 return [(m.group(1),s[m.end():s.index(':=',m.end())].rstrip()) for m in re.finditer(r'(?m)^theorem\s+(\w+)',s)]
def audit_types(s):
 return [s[m.end():s.index(':=',m.end())].rstrip() for m in re.finditer(r'(?m)^example\b',s)]
def verify(root):
 root=Path(root);checks=[];coverage={};dependency_reads={};types={};deltas={}
 def raw(n):return (root/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,e=True):checks.append({'name':n,'passed':a==e})
 inputs=js('REVIEW_INPUTS.json');published=js('PUBLISHED_COMPONENT_BINDINGS.json')['components']
 prior_driver=raw('reference/Future26_verified_driver.py.txt').decode();pt=ast.parse(prior_driver);pf={n.name:ast.dump(n,include_attributes=False) for n in pt.body if isinstance(n,ast.FunctionDef)}
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
 limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
 lean='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean'
 checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
 for slug,meta in inputs['components'].items():
  p=root/'inputs'/slug;m=meta['module'];source=(p/(m+'.lean')).read_text();audit=(p/(m+'Audit.lean')).read_text();vr=json.loads((p/'LEAN_VERIFICATION.json').read_text());driver=(p/'verify_three_stages.py').read_text();dt=ast.parse(driver)
  ck(slug+'.source',fp(source.encode()),vr['source']);ck(slug+'.audit',fp(audit.encode()),vr['audit']);ck(slug+'.status',vr['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
  ck(slug+'.limits',vr['limits'],limits);ck(slug+'.not_global_endpoint',vr['full_project_endpoint_compiled'],False);ck(slug+'.pool_change',vr['accepted_global_pool_change'],0);ck(slug+'.p196',vr['P196'],'UNDECIDED')
  pubs=public_types(source);ats=audit_types(audit);ck(slug+'.all_literal_types',[x[1] for x in pubs],ats);types[slug]=[{'name':n,'complete_type':t,'literal_audit_type':a} for (n,t),a in zip(pubs,ats)]
  ck(slug+'.audit_rhs_names',re.findall(r':=\s+(\w+)',audit),[x[0] for x in pubs])
  ck(slug+'.no_admission_tokens',re.search(r'\b(?:sorry|admit|axiom)\b',source) is None)
  ck(slug+'.audit_import',audit.splitlines()[0],'import '+m)
  obj=(p/(m+'.olean')).read_bytes();enc=json.loads((p/'OBJECT_ENCODING.json').read_text());packed=(p/enc['path']).read_bytes()
  ck(slug+'.object',fp(obj),vr['object']);ck(slug+'.object_encoding',enc['object'],vr['object']);ck(slug+'.gzip',fp(packed),enc['compressed']);ck(slug+'.saved_gzip_roundtrip',gzip.decompress(packed),obj)
  ck(slug+'.stage_order',[s['stage'] for s in vr['stages']],['compile','official_replay','imported_audit'])
  expected_commands=[[lean,*flags,'-o',m+'.olean',m+'.lean'],[checker,m],[lean,*flags,m+'Audit.lean']]
  axioms=set()
  for stage,command in zip(vr['stages'],expected_commands):
   n=slug+'.'+stage['stage'];log=(p/stage['log']).read_bytes()
   ck(n+'.command',stage['command'],command);ck(n+'.returncode',stage['returncode'],0);ck(n+'.timed_out',stage['timed_out'],False);ck(n+'.measured_bound',0<=stage['seconds']<60)
   ck(n+'.log_sha',fp(log)['sha256'],stage['log_sha256']);ck(n+'.same_object',stage['object'],vr['object']);ck(n+'.same_foundation',stage['foundation_sha256_after'],vr['foundation']['sha256']);ck(n+'.dependencies_stable',stage['dependency_objects_unchanged'],True)
   if stage['stage']=='official_replay':ck(n+'.empty_log',log,b'')
   else:
    text=log.decode();matches=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S))
    ck(n+'.whole_log',''.join(x.group(0) for x in matches),text);ck(n+'.exact_names',[x.group(1) for x in matches],['P196.Research.'+m+'.'+x[0] for x in pubs])
    for x in matches:axioms.update(v.strip() for v in x.group(2).split(',') if v.strip())
  ck(slug+'.axiom_union',sorted(axioms),vr['axioms']);ck(slug+'.allowed_axioms',axioms<={'propext','Classical.choice','Quot.sound'})
  for fn in ['binding','setup','save']:
   node=next(n for n in dt.body if isinstance(n,ast.FunctionDef) and n.name==fn);ck(slug+'.driver_function.'+fn,ast.dump(node,include_attributes=False),pf[fn])
  assign={n.targets[0].id:n.value for n in dt.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
  ck(slug+'.driver_flags',ast.literal_eval(assign['flags']),flags);ck(slug+'.driver_limits',ast.literal_eval(assign['limits']),limits)
  deps=ast.literal_eval(assign['dependency_objects'])
  for path,expected in deps.items():
   if path not in dependency_reads:dependency_reads[path]=fp(Path(path).read_bytes())
   ck(slug+'.dependency.'+Path(path).name,dependency_reads[path]['sha256'],expected)
  for token in ["env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')","process.wait(timeout=60)","else: assert binding(obj)==report['object']","assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()","assert row['dependency_objects_unchanged']"]:ck(slug+'.driver_guard.'+token[:40],token in driver)
  ck(slug+'.driver_axiom_count',('len(groups)=='+str(2*len(pubs))) in driver)
  for row in published[meta['commit']]['files']:
   rel=row['path'][len(meta['root'])+1:];b=(p/rel).read_bytes();ck(slug+'.published.'+rel,fp(b)['git_blob_sha1'],row['git_blob_sha1'])
  coverage[slug]={'source':vr['source'],'audit':vr['audit'],'object':vr['object'],'encoding':enc,'stages':vr['stages'],'axioms':vr['axioms'],'runtime':vr['runtime'],'foundation':vr['foundation'],'dependency_bindings':deps,'published_bodies':len(published[meta['commit']]['files'])}
  scope=json.loads((p/'RESULT_AND_SCOPE.json').read_text())
  ck(slug+'.result_source',scope['source'],vr['source']);ck(slug+'.result_audit',scope['audit'],vr['audit']);ck(slug+'.result_object',scope['object'],vr['object'])
  ck(slug+'.result_stages',scope.get('successful_stages',scope.get('stages')),vr['stages']);ck(slug+'.result_public_names',scope['public_theorems'],[n for n,t in pubs])
  ck(slug+'.result_pool',scope['accepted_global_pool_change'],0);ck(slug+'.result_endpoint',scope['full_project_endpoint_compiled'],False)
  prior=js('reference/future25_future26_INDEPENDENT_DATA_CHECKS.json')['current_dependency_observations']
  for key in ['compiler','checker']:
   ck(slug+'.previously_checked_runtime.'+key,vr['runtime'][key]['sha256'],{'compiler':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','checker':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'}[key])
   ck(slug+'.previous_whole_runtime_binding.'+key,vr['runtime'][key],prior[key]['binding'])
  ck(slug+'.foundation_identity',vr['foundation']['sha256'],'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4')
  ck(slug+'.previous_whole_foundation_binding',vr['foundation'],prior['foundation']['binding'])
  all_seconds=sum(x['seconds'] for x in vr['stages']);failures=[]
  for failure in scope['failed_attempts']:
   d=p/failure['directory'];fr=json.loads((d/'LEAN_VERIFICATION.json').read_text());fs=(d/(m+'.lean')).read_bytes();fa=(d/(m+'Audit.lean')).read_bytes();fl=(d/'compile.log').read_bytes()
   n=slug+'.'+failure['directory'];ck(n+'.source',fp(fs),fr['source']);ck(n+'.audit',fp(fa),fr['audit']);ck(n+'.stages_preserved',failure['stages'],fr['stages'])
   ck(n+'.one_compile',[x['stage'] for x in fr['stages']],['compile']);ck(n+'.nonzero',fr['stages'][0]['returncode']!=0);ck(n+'.log',fp(fl)['sha256'],fr['stages'][0]['log_sha256'])
   ck(n+'.no_object','object' not in fr and 'object' not in fr['stages'][0]);ck(n+'.limits',fr['limits'],limits)
   ck(n+'.public_type_text',public_types(fs.decode()),pubs);ck(n+'.pool',fr['accepted_global_pool_change'],0)
   all_seconds+=fr['stages'][0]['seconds'];failures.append({'directory':failure['directory'],'source':fr['source'],'audit':fr['audit'],'log':fp(fl),'stages':fr['stages'],'repair':failure['repair']})
  ck(slug+'.process_count',scope['total_process_count'],3+len(failures));ck(slug+'.total_seconds',abs(scope['total_process_seconds']-all_seconds)<1e-8)
  coverage[slug]['failed_attempts']=failures;coverage[slug]['total_process_count']=scope['total_process_count'];coverage[slug]['total_process_seconds']=scope['total_process_seconds']
 def inverse(name,old,new,ops):
  z=old
  for i,(a,b) in enumerate(ops):
   ck(name+'.unique_forward.'+str(i),z.count(a),1);z=z.replace(a,b,1)
  ck(name+'.complete_forward',z,new)
  z=new
  for i,(a,b) in enumerate(reversed(ops)):
   ck(name+'.unique_inverse.'+str(i),z.count(b),1);z=z.replace(b,a,1)
  ck(name+'.complete_inverse',z,old)
  deltas[name]={'before':fp(old.encode()),'after':fp(new.encode()),'operations':[{'before':a,'after':b} for a,b in ops]}
 column=root/'inputs/column26';cm=inputs['components']['column26']['module'];cs=(column/(cm+'.lean')).read_text();ca=(column/(cm+'Audit.lean')).read_text()
 c1=(column/'failed_attempt1'/(cm+'.lean')).read_text();c2=(column/'failed_attempt2'/(cm+'.lean')).read_text()
 inverse('column26.closed_scalar_tactic',c1,c2,[('subst u a b c t r q <;> omega','subst u a b c t r q <;> simp_all')])
 inverse('column26.alias_source',c2,cs,[('import SeventeenOneNineNineFuture26\n','import SeventeenOneNineNineFuture26\nimport SeventeenOneHistory24\n'),('open P196.Research.SeventeenOneNineNineFuture26\n','open P196.Research.SeventeenOneNineNineFuture26 P196.Research.SeventeenOneHistory24\n')])
 inverse('column26.alias_audit',(column/'failed_attempt2'/(cm+'Audit.lean')).read_text(),ca,[('open DecimalDigits FoldedDecimal Lychrel196\n','open DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\n')])
 ck('column26.failed_scalar_audit_unchanged',(column/'failed_attempt1'/(cm+'Audit.lean')).read_bytes(),(column/'failed_attempt2'/(cm+'Audit.lean')).read_bytes())
 ck('column26.first_timeout',coverage['column26']['failed_attempts'][0]['stages'][0]['timed_out'],True)
 ck('column26.first_timeout_log_empty',(column/'failed_attempt1/compile.log').read_bytes(),b'')
 ck('column26.second_diagnostic_aliases',all(x in (column/'failed_attempt2/compile.log').read_text() for x in ["unknown identifier 'T'","unknown identifier 'R'","unknown identifier 'Q'"]))
 ancestor=root/'inputs/ancestor26';am=inputs['components']['ancestor26']['module'];ass=(ancestor/(am+'.lean')).read_text();aold=(ancestor/'failed_attempt1'/(am+'.lean')).read_text()
 inverse('ancestor26.carry_zero',aold,ass,[('have hLowOne : carry A 1 = 0 := by rw [row_low A 0, hA0]; rfl','have hLowOne : carry A 1 = 0 := by\n        have hz : carry A 0 = 0 := rfl\n        rw [row_low A 0, hA0, hz]')])
 ck('ancestor26.audit_unchanged',(ancestor/'failed_attempt1'/(am+'Audit.lean')).read_bytes(),(ancestor/(am+'Audit.lean')).read_bytes())
 ck('ancestor26.driver_unchanged',(ancestor/'failed_attempt1/verify_three_stages.py').read_bytes(),(ancestor/'verify_three_stages.py').read_bytes())
 ck('ancestor26.failed_diagnostic',(ancestor/'failed_attempt1/compile.log').read_text().find('rfl')>=0)
 copies=[]
 for slug,text,supplier,names in [('column26',cs,'reference/Future26_Source.lean.txt',['row_bit','row_high','row_low','row_ng','row_grow']),('ancestor26',ass,'reference/SeventeenOneHistory25_SeventeenOneHistory25.lean',['row_bit','row_high','row_low','row_grow','incoming_a_base','back_equation','growth_identity','matched_frame_balance','matched_e_step','row_ng'])]:
  ds=decls(text);dp=decls(raw(supplier).decode())
  for name in names:
   ck(slug+'.exact_private_copy.'+name,ds[name],dp[name]);copies.append({'component':slug,'name':name,'supplier':supplier,'normalized_whole_body':ds[name],'body_binding':fp(ds[name].encode()),'normalization':'Remove trailing separator whitespace only.'})
 aliases=raw('reference/SeventeenOneHistory24_SeventeenOneHistory24.lean').decode()
 for name,body in [('T','nextColumns U L'),('R','nextColumns (T U L) L'),('Q','nextColumns (R U L) L')]:
  ck('aliases.'+name,('abbrev '+name+' (U : Nat → Nat) (L : Nat) := '+body) in aliases)
 ps=(root/'inputs/ports26/SeventeenOneNineNinePorts26.lean').read_text()
 ck('ports26.explicit_same_U_values','(hUValues : U 26 = 1 ∨ U 26 = 2 ∨ U 26 = 3 ∨ U 26 = 4 ∨ U 26 = 9)' in types['ports26'][1]['complete_type'])
 ck('ports26.same_ancestor_call','same_one_nine_nine_ancestor26 A P U V W L hA hP hV hWV hLW\n    hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25' in ps)
 ck('ports26.no_unproved_column_import',ps.splitlines()[0],'import SeventeenOneNineNineAncestor26')
 ck('ports26.exact_ancestor_projections','⟨hp, _, _, _, hBound, he⟩' in ps and '⟨hp, _, _, _, _, _, _, _, hBound, he⟩' in ps)
 ck('public_type_count',sum(map(len,types.values())),5)
 ck('exact_copy_count',len(copies),15)
 failed=[r for r in checks if not r['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','check_count':len(checks),'failed':failed,'checks':checks,'complete_public_and_literal_types':types,'exact_failed_source_inverses':deltas,'exact_private_copies':copies,'component_evidence':coverage,'current_dependency_object_observations':dependency_reads,'native_executions_by_reviewer':0,'driver_executions_by_reviewer':0,'old_suite_reruns':0,'provider_requests':0,'accepted_global_pool_change':0}
if __name__=='__main__':
 result=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':result['status'],'checks':result['check_count'],'failed':result['failed']}));sys.exit(bool(result['failed']))
