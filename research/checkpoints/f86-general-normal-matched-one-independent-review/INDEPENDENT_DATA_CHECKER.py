"""Independent saved-component and complete expanded-interface checks; no Lean invocation."""
import ast,gzip,hashlib,json,pathlib,re
B=pathlib.Path(__file__).parent;P=B/'candidate';D=B/'dependencies'
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(n):return (P/n).read_text()
def j(n):return json.loads(read(n))
def compact(s):return re.sub(r'\s+','',s)
def decl(s,n):
 m=re.search(r'(?m)^(?:private )?(?:theorem|def|abbrev) '+re.escape(n)+r'\b',s);assert m
 tail=s[m.start():];e=re.search(r'\n(?=(?:private )?(?:theorem|def|abbrev) |#print axioms|end )',tail)
 return tail[:e.start() if e else len(tail)].rstrip()+'\n'
def args(h):
 depth=0;start=None;out=[]
 for i,c in enumerate(h):
  if c in '({':
   if depth==0:start=i+1
   depth+=1
  elif c in ')}':
   depth-=1
   if depth==0 and start is not None:out+=h[start:i].split(':',1)[0].split()
  elif c==':' and depth==0:break
 return out
def atom(s,pos):
 while s[pos].isspace():pos+=1
 start=pos
 if s[pos]=='(':
  depth=1;pos+=1
  while depth:
   if s[pos]=='(':depth+=1
   elif s[pos]==')':depth-=1
   pos+=1
 else:
  m=re.match(r'[A-Za-z_][A-Za-z_0-9.]*|[0-9]+',s[pos:]);assert m,s[pos:pos+50];pos+=len(m.group())
 return s[start:pos],pos
def unparen(a):return a[1:-1] if a.startswith('(') and a.endswith(')') else a

checks=[]
def add(n,v,detail=None):
 x={'name':n,'pass':bool(v)}
 if detail is not None:x['detail']=detail
 checks.append(x)
A=json.loads((B/'AUTHENTICATED_GIT_INPUT.json').read_text());V=j('LEAN_VERIFICATION.json');C=j('COMPONENT_REPORT.json');I=j('PUBLIC_INTERFACES.json');O=j('OBJECT_ENCODING.json');inputs=j('INPUT_OBJECT_BINDINGS.json')
rows=[x for x in A['actual_packet']['tree'] if x['type']=='blob'];add('Git:complete18-leaves',len(rows)==18 and not A['actual_packet']['truncated'])
for row in rows:
 b=(P/row['path']).read_bytes();p=fp(b);add('Git:whole:'+row['path'],p['bytes']==row['size'] and p['git_blob_sha1']==row['sha'] and row['mode']=='100644')
add('Git:raw-current-tree',A['raw']['sha']==A['candidate']['commit'] and A['raw']['tree']['sha']==A['candidate']['whole_tree'])
add('Git:exact-root-spine',A['path_spine'][-1]['sha']==A['candidate']['packet_tree'])
add('Git:14-fresh-whole-texts',len(A['current_fresh_texts'])==14 and all(fp(read(x['path']))['sha256']==x['sha256'] for x in A['current_fresh_texts']))
rb=json.loads((B/'AUTHOR_PUBLICATION_READBACK.json').read_text());add('Git:author-readback-whole',fp((B/'AUTHOR_PUBLICATION_READBACK.json').read_bytes())['sha256']==A['author_readback']['sha256'] and rb['publication']['commit']==A['candidate']['commit'])
S=read('NormalMatchedOneSuccessor.lean');audit=read('NormalMatchedOneSuccessorAudit.lean')
add('source:whole-source-and-audit-pins',fp(S)==V['source']==C['source'] and fp(audit)==V['audit']==C['audit'])
add('source:exact-three-imports',re.findall(r'^import (.+)$',S,re.M)==['UpperMismatchOneSuccessor','NinePhaseElevenPorts','UniformNineEntry'])
add('source:no-placeholder-or-new-axiom',not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe)\b',S+audit))
sources={n:(D/n).read_text() for n in ['FRAME_SOURCE.lean.txt','SEVEN_SOURCE.lean.txt','MATCHED_SOURCE.lean.txt','FOUR_SOURCE.lean.txt','UpperMismatchOneSuccessor.lean','PORTS_SOURCE.lean.txt']}
for x in A['fresh_dependency_whole']+A['exact_prior_source_reuse']:
 add('dependency:whole-source:'+x['path'],fp((D/x['path']).read_bytes())['git_blob_sha1']==x['git_blob_sha1'])
for src,receipt,objname in [('UpperMismatchOneSuccessor.lean','UPPER_LEAN_VERIFICATION.json','UpperMismatchOneSuccessor.olean'),('FOUR_SOURCE.lean.txt','FOUR_LEAN_VERIFICATION.json','FutureNineFourTransition.olean'),('PORTS_SOURCE.lean.txt','PORTS_LEAN_VERIFICATION.json','NinePhaseElevenPorts.olean')]:
 v=json.loads((D/receipt).read_text());add('dependency:source-to-checked-object:'+objname,fp(sources[src])==v['source'] and [h for p,h in inputs.items() if p.endswith('/'+objname)]==[v['object']['sha256']])
definitions={}
for name,file in [('Frame','FRAME_SOURCE.lean.txt'),('RunFrame','SEVEN_SOURCE.lean.txt'),('Matched','MATCHED_SOURCE.lean.txt'),('StateFrame','FOUR_SOURCE.lean.txt'),('OneNextRows','UpperMismatchOneSuccessor.lean')]:
 d=decl(sources[file],name);head,body=d.split(' :=\n',1);definitions[name]={'parameters':args(head[len('def '+name):]),'body':body.strip(),'complete_definition':d,'source_file':file}
def expand(text):
 pattern=r'\b(?:OneNextRows|StateFrame|RunFrame|Matched|Frame)\b'
 for _ in range(100):
  m=re.search(pattern,text)
  if m is None:return text
  name=m.group();defn=definitions[name];pos=m.end();actual=[]
  for _ in defn['parameters']:
   a,pos=atom(text,pos);actual.append(a)
  if name=='OneNextRows':actual=[unparen(a) for a in actual]
  mp=dict(zip(defn['parameters'],actual));body=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda x:mp.get(x.group(),x.group()),defn['body'])
  if name=='Frame' and actual[0].startswith('('):
   lead=actual[0]+' '+actual[2];assert body.startswith(lead);body=unparen(actual[0])+' '+actual[2]+body[len(lead):]
  text=text[:m.start()]+'('+body+')'+text[pos:]
 raise AssertionError('expansion not terminating')
examples=[]
for m in re.finditer(r'(?m)^example\b',audit):
 end=audit.index(' := by',m.end());tail=audit[end+len(' := by'):];examples.append((audit[m.end():end],tail[:tail.index('\n#print axioms')].strip()))
add('audit:exact-three-publics',re.findall(r'^theorem (\w+)',S,re.M)==list(I) and len(examples)==3)
interfaces=[]
for (name,meta),(literal,proof),expectedCount in zip(I.items(),examples,[17,35,34]):
 header=decl(S,name).split(' := by',1)[0];typ=header[len('theorem '+name):];expanded=expand(typ);names=args(typ)
 add('interface:complete-source-header:'+name,header==meta['header'])
 add('interface:ordered-argument-count:'+name,names==meta['argument_names'] and len(names)==expectedCount==C['public_arguments'][name])
 add('audit:complete-expanded-type:'+name,compact(expanded)==compact(literal))
 add('audit:metadata-literal-type:'+name,compact(meta['literal_audit_header'])==compact('theorem '+name+literal))
 add('audit:exact-all-arguments:'+name,proof=='exact '+name+' '+' '.join(names))
 add('audit:no-named-predicate-alias:'+name,not re.search(r'\b(?:OneNextRows|StateFrame|RunFrame|Matched|Frame)\b',literal))
 interfaces.append({'name':name,'argument_count':len(names),'argument_names':names,'complete_source_header':header,'complete_literal_audit_type':literal,'independent_expansion':expanded,'audit_application':proof})
upper=sources['UpperMismatchOneSuccessor.lean']
for n in ['row_bit','row_high','row_low','row_ng','row_grow','one_next_rows_scalar']:
 add('extraction:exact-existing-private:'+n,decl(S,n)==decl(upper,n))
newprefix=decl(S,'same_one_frame_next_rows').split(' := by\n',1)[1].split('  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩',1)[0]
oldbody=decl(upper,'same_upper_one_successor').split(' := by\n',1)[1]
add('extraction:whole-existing-future-prefix',oldbody.startswith(newprefix))
qual=j('EXTRACTION_AND_NOVELTY.json');add('extraction:no-new-math-credit','not claimed as new mathematics' in qual['extraction'] and qual['reused_source']=='5378cfa3c08d1027934c89ccb0f7fff143c11b24')
scalar=decl(S,'matched_one_scalar');matched=decl(S,'same_matched_one_successor');main=decl(S,'same_eleven_one_successor')
add('scalar:only-base4or6', '(hBase : base = 4 ∨ base = 6)' in scalar and '(hp : p ≤ 9)' in scalar)
add('scalar:exact-existing-transfer', 'CarryTransfer base a low alpha beta delta p' in scalar and 'rcases hTransfer' in scalar)
add('scalar:all-three-port-conclusions',all(x in scalar for x in ['u = 9 ∧ p = 9','base = 4 ∧ u = 13 ∧ p = 3 ∧ a = 9','base = 4 ∧ u = 14 ∧ p = 4 ∧ a = 9 * beta']))
add('scalar:U12-excluded-without-new-premise','u = 9 ∨ u = 12 ∨ u = 13 ∨ u = 14' in scalar and 'have p2 := pmap.2.1 u12' in scalar)
add('actual:matching-same-A-P-witness','same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP' in matched)
add('actual:P-upper-bound-from-reflected-zero','have backP : 0 = (P (i + 1) + carry P (W - (i + 2))) / 10' in matched and 'have pSmall : P (i + 1) ≤ 9' in matched)
add('actual:exact-growing-P-to-U','rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at e' in matched)
add('actual:mismatch-branch-retains-all-cuts',all(x in matched for x in ['alpha1, beta0, delta0, low1','nextFrame q9','StateFrame U L (i + 1) 13 7 14 0 0 0 1 0 1']))
add('composition:explicit-stronger-room','(hi : i + 2 < V)' in I['same_eleven_one_successor']['header'])
add('composition:base3or5-only','(hBase : base = 3 ∨ base = 5)' in I['same_eleven_one_successor']['header'])
add('composition:existing-P11-ports','same_phase_eleven_ports A P U V W i base' in main and 'ports.2.1 hOne' in main)
add('composition:actual-run-row-selection','same_run_frame_next_rows U L i' in main and 'nextState' in main and 'qNextFrame' in main)
add('composition:both-successive-P-low-carries','have pl : carry P (i + 1) = 1' in main and 'have nextPl : carry P ((i + 1) + 1) = 1' in main)
add('composition:exact-i+1-shift','same_matched_one_successor A P U V W L (i + 1) (9 - base)' in main and 'simp only [Nat.add_assoc, backBase] at nextPorts nextRows' in main)
add('composition:Q16-row-projection','have q16 : Q U L (i + 2) = 16' in main and 'exact h.2.2.2.1' in main)
add('scope:terminal-not-claimed','terminal ancestor boundary is not concluded' in C['boundary'])
driver=read('verify_three_stages.py');parsed=ast.parse(driver);literals={}
for n in parsed.body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:literals[n.targets[0].id]=ast.literal_eval(n.value)
  except (TypeError,ValueError):pass
add('driver:exact22-dependencies',literals['dependency_objects']==inputs and len(inputs)==22==C['dependency_count'])
add('driver:strict-limits',literals['limits']==V['limits']==C['strict_limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for label,text in [('cpu','os.sched_setaffinity(0,{cpu})'),('address','resource.setrlimit(resource.RLIMIT_AS,(limits[\'memory_bytes\'],limits[\'memory_bytes\']))'),('cpu-limit','resource.setrlimit(resource.RLIMIT_CPU,(60,60))'),('stack','resource.setrlimit(resource.RLIMIT_STACK,(limits[\'stack_bytes\'],limits[\'stack_bytes\']))'),('wall','process.wait(timeout=60)'),('kill','os.killpg(process.pid,signal.SIGKILL)'),('fresh','assert not obj.exists() and not (root/\'LEAN_VERIFICATION.json\').exists()')]:add('driver:'+label,text in driver)
physical=[]
for path,sha in inputs.items():
 p=fp(pathlib.Path(path).read_bytes());add('physical-dependency:'+pathlib.Path(path).name,p['sha256']==sha);physical.append({'path':path,**p})
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
for label,path,pin in [('compiler',runtime/'lean4/bin/lean',V['runtime']['compiler']),('checker',runtime/'checker/.lake/build/bin/lean4checker',V['runtime']['checker']),('foundation',pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean'),V['foundation'])]:add('runtime:physical-'+label,fp(path.read_bytes())==pin)
parts=[]
for part in O['parts']:
 b=(P/part['path']).read_bytes();add('object:ordered-part:'+part['path'],fp(b)=={k:part[k] for k in ['bytes','sha256','git_blob_sha1','mode']});parts.append(b)
encoded=b''.join(parts);raw=gzip.decompress(encoded)
add('object:complete-compressed-identity',fp(encoded)==O['whole_gzip'])
add('object:complete-raw-identity',fp(raw)==O['whole_object']==V['object']==C['object'])
add('object:physical-compiled-object',raw==(pathlib.Path('/workspace/scratch/root64-normal-matched-one-successor')/'NormalMatchedOneSuccessor.olean').read_bytes())
add('stages:exact-three-ordered-successes',[x['stage'] for x in V['stages']]==['compile','official_replay','imported_audit'] and C['stages']==V['stages'])
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
expected_commands=[[str(runtime/'lean4/bin/lean'),*flags,'-o','NormalMatchedOneSuccessor.olean','NormalMatchedOneSuccessor.lean'],[str(runtime/'checker/.lake/build/bin/lean4checker'),'NormalMatchedOneSuccessor'],[str(runtime/'lean4/bin/lean'),*flags,'NormalMatchedOneSuccessorAudit.lean']]
for row,command in zip(V['stages'],expected_commands):
 stage=row['stage'];add('stage:success-and-object:'+stage,row['returncode']==0 and row['timed_out'] is False and 0<row['seconds']<60 and row['object']==V['object'] and row['dependency_objects_unchanged'] is True)
 add('stage:exact-command:'+stage,row['command']==command and row['cwd']=='/workspace/scratch/root64-normal-matched-one-successor')
 add('stage:whole-log-and-foundation:'+stage,fp(read(row['log']))['sha256']==row['log_sha256'] and row['foundation_sha256_after']==V['foundation']['sha256'])
expected="'P196.Research.NormalMatchedOneSuccessor.same_one_frame_next_rows' depends on axioms: [propext, Quot.sound]\n'P196.Research.NormalMatchedOneSuccessor.same_matched_one_successor' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'P196.Research.NormalMatchedOneSuccessor.same_eleven_one_successor' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
add('axioms:whole-compile-output',read('compile.log')==expected)
add('axioms:whole-audit-output',read('imported_audit.log')==expected)
add('replay:exact-empty-output',read('official_replay.log')=='')
add('axioms:only-standard-three',set(V['axioms'])=={'propext','Classical.choice','Quot.sound'}==set(C['axioms']))
add('history:first-successful-attempt-no-retained-failures',C['attempts']==1 and C['retained_failed_attempts']==0)
add('scope:no-full-endpoint-or-pool-change',V['full_project_endpoint_compiled'] is False and V['accepted_global_pool_change']==0 and V['P196']=='UNDECIDED')
failures=[x for x in checks if not x['pass']]
report={'schema':1,'status':'PASS' if not failures else 'FAIL','candidate':A['candidate'],'checked':len(checks),'failed':len(failures),'checks':checks,'failures':failures,'complete_public_interfaces':interfaces,'definition_sources':definitions,'physical_dependencies':physical,'object_reconstruction':fp(raw),'reviewer_execution':{'saved_data_checker':1,'gzip_object_reconstruction':1,'Lean':0,'official_replay':0,'native':0,'provider_original':0,'old_suite_reruns':0},'qualifications':['Explicit i+2<V is retained; no terminal ancestor boundary theorem is claimed.','Future-only extraction and exact private scalar reuse receive no new-mathematics credit.','This generic component does not compile or admit a full original196 consumer.']}
(B/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'checked':len(checks),'failed':len(failures),'failures':failures,'report_bytes':(B/'INDEPENDENT_DATA_REPORT.json').stat().st_size}))
