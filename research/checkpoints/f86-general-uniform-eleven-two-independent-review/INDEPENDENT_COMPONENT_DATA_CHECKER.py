"""Saved evidence and source-interface checks only; no stage invocation."""
import ast,gzip,hashlib,json,pathlib,re
B=pathlib.Path(__file__).parent;P=B/'candidate'
def fp(x):
 if isinstance(x,str):x=x.encode()
 return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'mode':'100644'}
def read(p):return (P/p).read_text()
def j(p):return json.loads(read(p))
def decl(s,n):
 m=re.search(r'(?m)^(?:private )?(?:theorem|def|abbrev) '+re.escape(n)+r'\b',s);assert m
 tail=s[m.start():];end=re.search(r'\n(?=(?:private )?(?:theorem|def|abbrev) |#print axioms|end )',tail)
 return tail[:end.start() if end else len(tail)].rstrip()+'\n'
def compact(s):return re.sub(r'\s+','',s)
def args(header):
 depth=0;start=None;out=[]
 for i,c in enumerate(header):
  if c in '({':
   if depth==0:start=i+1
   depth+=1
  elif c in ')}':
   depth-=1
   if depth==0 and start is not None:out+=header[start:i].split(':',1)[0].split()
  elif c==':' and depth==0:break
 return out

checks=[]
def add(n,v,d=None):
 r={'name':n,'pass':bool(v)}
 if d is not None:r['detail']=d
 checks.append(r)

A=json.loads((B/'AUTHENTICATED_GIT_INPUT.json').read_text());V=j('LEAN_VERIFICATION.json');C=j('COMPONENT_REPORT.json');I=j('PUBLIC_INTERFACES.json');D=j('INPUT_OBJECT_BINDINGS.json');E=j('OBJECT_ENCODING.json')
leaves=[r for r in A['actual_packet']['tree'] if r['type']=='blob']
add('immutable:22-complete-leaves',len(leaves)==22 and A['actual_packet']['truncated'] is False)
for r in leaves:
 b=(P/r['path']).read_bytes();p=fp(b);add('whole-Git:'+r['path'],p['git_blob_sha1']==r['sha'] and p['bytes']==r['size'] and r['mode']=='100644')
add('immutable:raw-candidate-tree',A['raw']['sha']==A['candidate']['commit'] and A['raw']['tree']['sha']==A['candidate']['whole_tree'])
add('immutable:21-fresh-text-reads',len(A['fresh_whole_texts'])==21 and all(x['git_blob_sha1']==fp(read(x['path']))['git_blob_sha1'] for x in A['fresh_whole_texts']))
rb=json.loads((B/'AUTHOR_PUBLICATION_READBACK.json').read_text());add('immutable:author-whole-readback',fp((B/'AUTHOR_PUBLICATION_READBACK.json').read_bytes())['sha256']==A['author_readback']['sha256'] and rb['publication']['commit']==A['candidate']['commit'] and rb['publication']['tree']==A['candidate']['whole_tree'])
S=read('UniformElevenTwoExclusion.lean');audit=read('UniformElevenTwoExclusionAudit.lean')
add('source:whole-current-pins',fp(S)==V['source']==C['source'] and fp(audit)==V['audit']==C['audit'])
add('source:sole-import',re.findall(r'^import (.+)$',S,re.M)==['UniformNineEntry'])
add('source:two-complete-publics',re.findall(r'^theorem (\w+)',S,re.M)==list(I))
add('source:no-placeholders',not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe)\b',S+audit))
frame=(B/'dependencies/FRAME_SOURCE.lean.txt').read_text();seven=(B/'dependencies/SEVEN_SOURCE.lean.txt').read_text();entry=(B/'dependencies/ENTRY_SOURCE.lean.txt').read_text()
for n,s,h in [('Frame',frame,'1a3851691b8b05be762791b7865ae4423e184892150750f814768338e58cd78e'),('Seven',seven,'9229a3f9c02f193ce6bacda72275d92cdf338b7d85510d1d1e51f9803961e6bc'),('Entry',entry,'1f2c5d00f8579c693e94aff891847ef51496b2ec30413ad2b830d952cce6e7e8')]:add('dependency:exact-prior-source-'+n,fp(s)['sha256']==h)
frameBody=decl(frame,'Frame').split(' :=\n',1)[1].strip();runBody=decl(seven,'RunFrame').split(' :=\n',1)[1].strip()
qframe=re.sub(r'\bq\b','(Q U L)',frameBody).replace('(Q U L) i','Q U L i',1)
expandedRun=runBody.replace('Frame (Q U L) L i','('+qframe+')')
examples=[]
for m in re.finditer(r'(?m)^example\b',audit):
 end=audit.index(' := by',m.end());tail=audit[end+len(' := by'):];end2=tail.index('\n#print axioms');examples.append((audit[m.end():end],tail[:end2].strip()))
add('audit:two-literal-examples',len(examples)==2)
interfaces=[]
for index,(name,meta) in enumerate(I.items()):
 d=decl(S,name);h=d[:d.index(' := by')];typ=h[len('theorem '+name):];ah,body=examples[index]
 expanded=typ.replace('RunFrame U L i','('+expandedRun+')').replace('Frame (Q U L) L i','('+qframe+')')
 names=args(typ)
 add('interface:whole-source-header:'+name,h==meta['header']==C['public_interfaces'][name]['header'])
 add('interface:all-ordered-arguments:'+name,names==meta['argument_names'] and len(names)==[26,24][index])
 add('audit:complete-expanded-literal:'+name,compact(expanded)==compact(ah))
 add('audit:all-actual-arguments:'+name,body=='exact '+name+' '+' '.join(names))
 add('audit:no-Frame-alias:'+name,not re.search(r'\b(?:RunFrame|Frame)\b',ah))
 interfaces.append({'name':name,'complete_source_header':h,'complete_literal_audit_type':ah,'argument_names':names,'argument_count':len(names),'audit_application':body})
add('lower:future-Frame-used', 'frame_next_support_and_nine_preservation (Q U L) L i' in S and 'eu et er emitT emitR emitQ future.1' in S)
add('lower:all-three-next-low-carries',all(t in S for t in ['have ulNext : carry U (i + 1) = 0','have tlNext : carry (T U L) (i + 1) = 0','have rlNext : carry (R U L) (i + 1) = 1']))
add('lower:all-three-reflected-high-equations',all(t in S for t in ['rw [hUh] at he','rw [hTh] at he','rw [hRh] at he']))
add('lower:closed-small-high-obstruction',all(t in decl(S,'small_all_high_row_impossible') for t in ['u ≤ 10','q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16','u = 9 ∨ u = 10','subst u a b c t r q <;> simp_all']))
main=decl(S,'same_eleven_predecessor_not_two')
add('same:complete-seven-row-supplier', 'same_run_frame_next_rows U L i' in main and 'rcases rows.1 with a | a | a | a | a | a | a' in main)
add('same:Qnext-nine-preserves-Frame','hQ hB (by omega) hQ1 hB0 hC0 hsmall frame).2 state.2.2.1' in main)
add('same:lower-applied-at-successor','two_six_fourteen_next_u_lower U L (i + 1)' in main and "have lower' : 11 ≤ U (i + 2) := by simpa only [Nat.add_assoc] using lower" in main)
add('same:exact-predecessor-growth','row_grow P W i hP hi hGrowP' in main and 'rw [hPU (i + 1) (by omega), hTwo, lowP, hPi] at he' in main)
add('same:both-Pnext-ports-retained','(p = 0 ∧ k = 0) ∨ (p = 9 ∧ k = 1 ∧ n = 1)' in S and 'rcases ports with ⟨p0, _⟩ | ⟨p9, _, n1⟩' in main)
add('same:interior-or-terminal-split','by_cases interior : i + 2 < W' in main and 'have edge : i + 2 = W := by omega' in main)
add('terminal:actual-growing-outer-emission','have emitted : nextColumns P W W = 1 + output P 0 := by' in main and 'simp [nextColumns, hGrowP, columnSum, reflected, extended, show 0 < W by omega]' in main)
add('terminal:same-width-W-is-valid-U-column','have joined := hPU W (by omega)' in main and 'have digit := output_bounded P 0' in main and '(hLW : L = W + 1) (hi : i + 1 < W)' in I['same_eleven_predecessor_not_two']['header'])
add('terminal:no-stronger-room-or-A-match-premise', 'i + 2 < W' not in I['same_eleven_predecessor_not_two']['header'] and 'Matched' not in I['same_eleven_predecessor_not_two']['header'])
old=read('failed_attempt1/UniformElevenTwoExclusion.lean');oldDecl=decl(old,'eleven_two_port_scalar');newDecl=decl(S,'eleven_two_port_scalar')
add('repair:single-private-body-forward',old.count(oldDecl)==1 and old.replace(oldDecl,newDecl)==S)
add('repair:single-private-body-inverse',S.count(newDecl)==1 and S.replace(newDecl,oldDecl)==old)
add('repair:unchanged-private-header',oldDecl.split(' := by',1)[0]==newDecl.split(' := by',1)[0])
names=re.findall(r'(?m)^(?:private )?theorem (\w+)',S);add('repair:all-nine-declarations',len(names)==9 and names==re.findall(r'(?m)^(?:private )?theorem (\w+)',old))
for name in names:
 add('repair:header:'+name,decl(S,name).split(' :=',1)[0]==decl(old,name).split(' :=',1)[0])
 if name!='eleven_two_port_scalar':add('repair:unchanged-complete-declaration:'+name,decl(S,name)==decl(old,name))
add('repair:audit-interface-driver-inputs-unchanged',all(read(x)==read('failed_attempt1/'+x) for x in ['UniformElevenTwoExclusionAudit.lean','PUBLIC_INTERFACES.json','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json']))
F=j('failed_attempt1/LEAN_VERIFICATION.json');fs=F['stages'][0]
add('failure:one-failed-compile-no-object',F['status']=='FAILED' and len(F['stages'])==1 and fs['returncode']==1 and fs['timed_out'] is False and 'object' not in F and 'object' not in fs)
add('failure:exact-log-and-source',fp(old)==F['source'] and fp(read('failed_attempt1/compile.log'))['sha256']==fs['log_sha256'])
add('failure:real-omega-diagnostic-retained','omega could not prove' in read('failed_attempt1/compile.log') and 'sorryAx' in read('failed_attempt1/compile.log') and C['failed_attempts'][0]['seconds']==fs['seconds'])
driver=read('verify_three_stages.py');tree=ast.parse(driver);assignments={}
for n in tree.body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:assignments[n.targets[0].id]=ast.literal_eval(n.value)
  except (ValueError,TypeError):pass
add('driver:exact-15-input-object-pins',assignments['dependency_objects']==D and len(D)==15)
physical=[]
for path,h in D.items():
 p=fp(pathlib.Path(path).read_bytes());add('dependency-object:'+pathlib.Path(path).name,p['sha256']==h);physical.append({'path':path,**p})
oldDeps=json.loads(pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/INPUT_OBJECT_BINDINGS.json').read_text());expected={**oldDeps,'/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean':'4176d6dbe92b39f1db4aaf366639e41609936d79491f88f43b1b1f7d6c01adeb'}
add('dependency:exact-genuine-Entry-closure-plus-object',D==expected)
add('driver:strict-resource-fields',V['limits']==assignments['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for text in ['resource.setrlimit(resource.RLIMIT_AS,(limits[\'memory_bytes\'],limits[\'memory_bytes\']))','resource.setrlimit(resource.RLIMIT_CPU,(60,60))','resource.setrlimit(resource.RLIMIT_STACK,(limits[\'stack_bytes\'],limits[\'stack_bytes\']))','os.sched_setaffinity(0,{cpu})','process.wait(timeout=60)','os.killpg(process.pid,signal.SIGKILL)']:
 add('driver:enforced-'+text.split('(')[0],text in driver)
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
for label,path in [('compiler',runtime/'lean4/bin/lean'),('checker',runtime/'checker/.lake/build/bin/lean4checker')]:add('runtime:physical-'+label,fp(path.read_bytes())==V['runtime'][label])
foundation=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean');add('runtime:physical-foundation',fp(foundation.read_bytes())==V['foundation'])
compressed=(P/E['file']).read_bytes();raw=gzip.decompress(compressed);add('object:complete-gzip-binding',fp(compressed)==E['compressed']==C['object_gzip']);add('object:complete-reconstruction',fp(raw)==E['uncompressed']==V['object']==C['object']);add('object:actual-local-saved-binary',fp(pathlib.Path('/workspace/scratch/root64-uniform-eleven-two-exclusion/UniformElevenTwoExclusion.olean').read_bytes())==V['object'])
add('stages:three-actual-successes',V['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and [r['stage'] for r in V['stages']]==['compile','official_replay','imported_audit'])
expectedLog=''.join("'P196.Research.UniformElevenTwoExclusion."+n+"' depends on axioms: [propext, Quot.sound]\n" for n in I)
for r in V['stages']:
 stage=r['stage'];add('stage:'+stage+':zero-not-timeout',r['returncode']==0 and r['timed_out'] is False and 0<r['seconds']<60)
 add('stage:'+stage+':same-object-dependencies-foundation',r['object']==V['object'] and r['dependency_objects_unchanged'] is True and r['foundation_sha256_after']==V['foundation']['sha256'])
 text=read(r['log']);add('stage:'+stage+':complete-log-hash',fp(text)['sha256']==r['log_sha256'])
 add('stage:'+stage+':whole-expected-output',text==('' if stage=='official_replay' else expectedLog))
 if stage!='official_replay':add('stage:'+stage+':all-strict-flags',r['command'][1:6]==['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'])
add('stages:author-report-exact',C['successful_stages']==V['stages'] and C['native_processes']==4)
add('scope:only-standard-axioms',V['axioms']==C['axioms']==['Quot.sound','propext'])
add('scope:no-original196-or-global-admission',V['full_project_endpoint_compiled'] is False and V['accepted_global_pool_change']==0 and C['full_original196_endpoint_compiled'] is False and C['global_accepted_pool_change']==0 and C['whole_branch_closure'] is False)
fail=[r for r in checks if not r['pass']]
out={'schema':1,'status':'PASS' if not fail else 'FAIL','candidate':A['candidate'],'check_count':len(checks),'failed':len(fail),'checks':checks,'failures':fail,'interfaces':interfaces,'physical_dependency_objects':physical,'object_reconstruction':fp(raw),'private_proof_repair':{'before':oldDecl,'after':newDecl,'old_source':fp(old),'current_source':fp(S),'exact_forward_and_inverse':True},'reviewer_execution':{'saved_data_checker':1,'gzip_reconstruction':1,'lean':0,'official_checker':0,'native':0,'provider_original':0,'old_suite_reruns':0}}
(B/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'checks':len(checks),'failed':len(fail),'failures':fail}))
