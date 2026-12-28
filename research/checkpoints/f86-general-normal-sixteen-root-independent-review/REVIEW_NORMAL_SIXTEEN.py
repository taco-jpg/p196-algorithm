import base64,gzip,hashlib,json,pathlib,re
B=pathlib.Path(__file__).resolve().parent;P=B/'inputs'
def fingerprint(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp(p):return fingerprint(pathlib.Path(p).read_bytes())
def read(n):return json.loads((P/n).read_text())
def flat(s):return ' '.join(s.split())
checks=[]
def check(name,ok):
 checks.append({'name':name,'pass':bool(ok)})
 assert ok,name
manifest=json.loads((B/'WHOLE_GIT_INPUTS.json').read_text())
check('nineteen whole authenticated Git inputs',len(manifest)==19)
for name,binding in manifest.items():check('whole '+name,fp(P/name)==binding)
source=(P/'NormalSixteenExit.lean').read_text();audit=(P/'NormalSixteenExitAudit.lean').read_text()
interfaces=read('PUBLIC_INTERFACES.json');encoding=read('OBJECT_ENCODING.json');saved=read('LEAN_VERIFICATION.json')
report=read('COMPONENT_REPORT.json');original=read('ORIGINAL49_INTERFACE_PRESERVATION.json');deps=read('INPUT_OBJECT_BINDINGS.json');repair=read('EXACT_ATTEMPT2_REPAIR.json')
check('source exact',fp(P/'NormalSixteenExit.lean')['sha256']=='152c080381cb2f8ac40aabaac88fd3546fdadfe0aa6407002433913bb9d4caee')
check('audit exact',fp(P/'NormalSixteenExitAudit.lean')['sha256']=='c105059da3e62fb216ffc2d30d0b1b8e5d1737e13c01e67871a499d3fb3558da')
check('actual stages bind source and audit',saved['source']==fp(P/'NormalSixteenExit.lean') and saved['audit']==fp(P/'NormalSixteenExitAudit.lean'))
check('no placeholders or new axioms',not re.search(r'\b(sorry|admit|sorryAx)\b|^\s*(?:axiom|constant)\s',source+'\n'+audit,re.M))
def header(text,name):
 m=re.search(r'^theorem '+re.escape(name)+r'\b',text,re.M);assert m,name
 return text[m.start():text.index(':=',m.end())].rstrip()
def binders(h):
 tail=h.split('\n',1)[1];groups=[];depth=0;start=None
 for i,c in enumerate(tail):
  if c=='(':
   if depth==0:start=i+1
   depth+=1
  elif c==')':
   depth-=1
   if depth==0:groups.append(tail[start:i])
  elif c==':' and depth==0:break
 return groups
def args(h):return [n for b in binders(h) for n in b.split(':',1)[0].split()]
def rows(r,q,b,c):return f'(({r} = 8 ∧ {q} = 17 ∧ {b} = 0 ∧ {c} = 0) ∨ ({r} = 8 ∧ {q} = 18 ∧ {b} = 0 ∧ {c} = 1) ∨ ({r} = 9 ∧ {q} = 9 ∧ {b} = 1 ∧ {c} = 0))'
expected_def='def SixteenExitRows (r q b c : Nat) : Prop := (r = 8 ∧ q = 17 ∧ b = 0 ∧ c = 0) ∨ (r = 8 ∧ q = 18 ∧ b = 0 ∧ c = 1) ∨ (r = 9 ∧ q = 9 ∧ b = 1 ∧ c = 0)'
check('exact three correlated rows',flat(source[source.index('def SixteenExitRows'):source.index('private theorem row_bit')])==expected_def)
headers={}
for name,count in [('same_normal_sixteen_exit',39),('same_u26_nine_one_nine_forces_twelve',51)]:
 sh=header(source,name);ah=header(audit,'literal_'+name);headers[name]=sh
 check(name+' full source header',sh==interfaces[name]['header'])
 check(name+' full literal header',ah.replace('theorem literal_'+name,'theorem '+name,1)==interfaces[name]['literal_audit_header'])
 names=args(sh);check(name+' all ordered arguments',names==interfaces[name]['argument_names'] and len(names)==count)
 check(name+' exact full application',flat(name+' '+' '.join(names)) in flat(audit))
 expected=flat(sh.replace('theorem '+name,'theorem literal_'+name))
 if name=='same_normal_sixteen_exit':
  expected=expected.replace('Matched A V i base','(A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i))')
  call='SixteenExitRows (R U L (i + 1)) (Q U L (i + 1)) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))'
  expansion=rows('R U L (i + 1)','Q U L (i + 1)','carry (T U L) (L - (i + 2))','carry (R U L) (L - (i + 2))')
 else:
  expected=expected.replace('Matched A V 29 3','(A 29 = 3 + 9 * carry A (V - 29) ∧ carry A (29 + 1) = carry A (V - 29))')
  call='SixteenExitRows (R U L 30) (Q U L 30) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))'
  expansion=rows('R U L 30','Q U L 30','carry (T U L) (L - 31)','carry (R U L) (L - 31)')
 check(name+' one explicit row macro',expected.count(call)==1)
 check(name+' independently expanded literal type',expected.replace(call,expansion)==flat(ah))
ogpath=pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean')
check('original49 whole Git source',fp(ogpath)=={'bytes':9957,'sha256':'1f2c5d00f8579c693e94aff891847ef51496b2ec30413ad2b830d952cce6e7e8','git_blob_sha1':'9b577e3d04431e785cbe7db7dca862569e7920dc','mode':'100644'})
ogh=original['original_header'];ogn=re.match(r'theorem (\w+)',ogh).group(1)
check('independently read original49 full header',ogh==header(ogpath.read_text(),ogn))
old=binders(ogh);new=binders(headers['same_u26_nine_one_nine_forces_twelve'])
check('unchanged original49 binder types and order',list(map(flat,new[:-2]))==list(map(flat,old)))
check('only U28one and U29nine added',list(map(flat,new[-2:]))==['hOne : U 28 = 1','hNine : U 29 = 9'])
check('no width assumption added',original['added_width_assumptions']==0 and len(args(ogh))==49)
chunks=[];offset=0
for i,part in enumerate(encoding['parts']):
 raw=(P/part['path']).read_bytes();check('carrier order '+str(i),part['index']==i and part['offset']==offset)
 check('carrier exact encoded '+str(i),fingerprint(raw)==part['encoded'] and raw.endswith(b'\n') and raw.count(b'\n')==1)
 decoded=base64.b64decode(raw[:-1],validate=True);check('carrier exact decoded '+str(i),fingerprint(decoded)==part['decoded']);chunks.append(decoded);offset+=len(decoded)
compressed=b''.join(chunks);check('one exact gzip carrier',fingerprint(compressed)==encoding['gzip'])
obj=fingerprint(gzip.decompress(compressed));check('whole independently reconstructed object',obj==encoding['object']==saved['object']==report['object'])
check('expected object',obj['sha256']=='17956175fe4cfd45f844183a0e14aa08daabc062bb93add704c40ba13a690aec')
check('three actual successful stages',saved['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [r['stage'] for r in saved['stages']]==['compile','official_replay','imported_audit'])
check('strict unraised resource limits',saved['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
for s in saved['stages']:
 name=s['stage'];resource=read(s['resource_receipt_file'])
 check(name+' actual success',s['returncode']==0 and not s['timed_out'])
 check(name+' whole log binding',s['log_binding']==fp(P/s['log']))
 check(name+' measured resource identity',s['resource_receipt']==fp(P/s['resource_receipt_file']))
 check(name+' measured limits',resource['memory']==[8589934592]*2 and resource['cpu']==[60]*2 and resource['stack']==[67108864]*2 and len(resource['affinity'])==1)
 check(name+' same complete object',s['object']==obj)
 check(name+' unchanged dependencies and runtime',s['dependency_objects_unchanged'] and s['foundation_unchanged'] and s['runtime_unchanged'])
 if name!='official_replay':
  check(name+' strict flags',all(f in s['command'] for f in ['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']))
  logs=(P/s['log']).read_text();pattern=r"'([^']+)' depends on axioms: \[([^\]]*)\]"
  entries=re.findall(pattern,logs,re.S)
  check(name+' all and only two axiom prints',len(entries)==2 and not re.sub(pattern+r'\s*','',logs,flags=re.S))
  check(name+' approved axioms only',all({x.strip() for x in a.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for _,a in entries))
 else:check('same module official replay',not (P/s['log']).read_bytes() and s['command'][-1]=='NormalSixteenExit' and 'lean4checker' in s['command'][0])
check('all24 dependency identities',saved['dependency_count']==24 and len(deps)==24 and set(deps)==set(saved['dependency_objects_before']))
for path,sha in deps.items():
 actual=fp(path);check('whole local input '+pathlib.Path(path).name,actual==saved['dependency_objects_before'][path] and actual['sha256']==sha)
check('failed first attempt retained',repair['prior_result']['status']=='FAILED' and len(repair['prior_result']['stages'])==1 and repair['prior_result']['stages'][0]['returncode']!=0)
check('repair preserves interface and limits',repair['original49_plus2_interface_changed'] is False and repair['resource_change'] is False and repair['old_attempt_rerun'] is False)
check('no global resolution claimed',report['full_original196_endpoint_compiled'] is False and report['P196']=='UNDECIDED')
out={'schema':1,'status':'PASS_ROOT_INDEPENDENT_COMPONENT_REVIEW','candidate':{'commit':'fcd97c87a7e422c45dd3076fcda5457aaaf90b55','tree':'5883a72240a1a3d41d6d10051d253375f68e8772','root':'research/checkpoints/f86-general-normal-sixteen-exit'},'source':fp(P/'NormalSixteenExit.lean'),'audit':fp(P/'NormalSixteenExitAudit.lean'),'object':obj,'whole_Git_input_count':19,'whole_original49_Git_source':fp(ogpath),'checks':checks,'check_count':len(checks),'failed':0,'full_interfaces':interfaces,'independent_Lean_executions':0,'accepted_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED','mathematical_review':['Existing A0 and matched state derive strict room; actual growing and nongrowing equations supply every scalar premise.','Actual quotient and emission equations force nextU12; ancestor transfer excludes normal and upper alternatives and forces base3/Pnext2/lower wrap.','Actual49 plus only U28one/U29nine supplies the generic state on the same A/P/U witnesses. Matched base tied to P25 excludes P25two.','The correlated R30/Q30/back-carry rows are exhaustive necessary possibilities; Q30nine has lowQ30one, not the lowzero Frame.','No original196 full consumer, global branch closure, or P196 resolution is claimed.']}
(B/'ROOT_INDEPENDENT_COMPONENT_REVIEW.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'checks':len(checks),'failed':0,'object':obj}))
