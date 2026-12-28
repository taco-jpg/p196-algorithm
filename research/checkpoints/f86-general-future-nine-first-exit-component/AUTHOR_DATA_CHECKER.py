from pathlib import Path
import json,hashlib,re,gzip,base64,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(root):
 r=Path(root);rows=[]
 def raw(n):return (r/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,b=True):rows.append({'name':n,'passed':a==b})
 s=raw('FutureNineFirstExit.lean').decode();a=raw('FutureNineFirstExitAudit.lean').decode();v=js('LEAN_VERIFICATION.json');e=js('OBJECT_ENCODING.json')
 hs=[(m.group(1),s[m.end():s.index(':=',m.end())].rstrip()) for m in re.finditer(r'(?m)^theorem\s+(\w+)',s)]
 es=[a[m.end():a.index(':=',m.end())].rstrip() for m in re.finditer(r'(?m)^example\b',a)]
 ck('source',fp(s.encode()),v['source']);ck('audit',fp(a.encode()),v['audit']);ck('status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
 ck('four_public_theorems',len(hs),4);ck('eight_literal_audits',len(es),8);ck('compact_literal_types',es[:4],[t for n,t in hs])
 def frame(i):return '('+f'q {i} = 9 ∧ carry q {i} = 0 ∧ carry q (L - {i}) = 1 ∧ nextColumns q L {i} = 9 ∧ carry (nextColumns q L) {i} = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) {i} = 0'+')'
 expanded=[]
 for n,t in hs:
  for i in ['(L - 1)','(i + n)','i']:t=t.replace('Frame q L '+i,frame(i))
  expanded.append(t)
 ck('expanded_literal_types',es[4:],expanded);ck('no_admission',re.search(r'\b(?:sorry|admit|axiom)\b',s) is None)
 ck('stage_order',[x['stage'] for x in v['stages']],['compile','official_replay','imported_audit']);ck('return_codes',[x['returncode'] for x in v['stages']],[0,0,0])
 ck('limits',v['limits'],{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
 compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean';checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
 commands=[[compiler,*flags,'-o','FutureNineFirstExit.olean','FutureNineFirstExit.lean'],[checker,'FutureNineFirstExit'],[compiler,*flags,'FutureNineFirstExitAudit.lean']]
 for i,(x,cmd) in enumerate(zip(v['stages'],commands)):
  ck(str(i)+'.command',x['command'],cmd);ck(str(i)+'.timeout',x['timed_out'],False);ck(str(i)+'.wall',0<=x['seconds']<60);ck(str(i)+'.log',fp(raw(x['log']))['sha256'],x['log_sha256'])
  ck(str(i)+'.object',x['object'],v['object']);ck(str(i)+'.foundation',x['foundation_sha256_after'],v['foundation']['sha256']);ck(str(i)+'.dependencies',x['dependency_objects_unchanged'])
 ck('empty_replay',raw('official_replay.log'),b'')
 for n in ['compile.log','imported_audit.log']:
  text=raw(n).decode();ms=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S))
  ck(n+'.whole',''.join(x.group(0) for x in ms),text);ck(n+'.names',[x.group(1) for x in ms],['P196.Research.FutureNineFirstExit.'+n for n,t in hs]);ck(n+'.axioms',{a.strip() for m in ms for a in m.group(2).split(',')},{'propext','Quot.sound'})
 ck('record_axioms',v['axioms'],['Quot.sound','propext']);ck('source_import',s.splitlines()[0],'import FutureNineFrame')
 old=js('reference/LEAN_VERIFICATION.json');ck('supplier_source',fp(raw('reference/FutureNineFrame.lean')),old['source']);ck('supplier_audit',fp(raw('reference/FutureNineFrameAudit.lean')),old['audit'])
 ck('supplier_status',old['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT');ck('exact_runtime',v['runtime'],old['runtime']);ck('exact_foundation',v['foundation'],old['foundation'])
 packed=base64.b64decode(raw(e['path']));obj=gzip.decompress(packed)
 ck('carrier',fp(raw(e['path'])),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('raw_object',fp(obj),v['object']);ck('object_limit',len(obj),e['decompression_limit_bytes'])
 ck('actual_existential','∃ j, i < j ∧ j < L' in hs[2][1]);ck('all_prior_nines','∀ k, i ≤ k → k < j → q k = 9' in hs[2][1]);ck('boundary_actual_symmetry','hq.2.2.2.1 0 hL' in s);ck('boundary_zero_carry','have hc0 : carry q 0 = 0 := rfl' in s)
 ck('native_scope',v['full_project_endpoint_compiled'],False);ck('pool',v['accepted_global_pool_change'],0);ck('undecided',v['P196'],'UNDECIDED')
 failed=[x for x in rows if not x['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':rows,'count':len(rows),'failed':failed,'complete_public_types':[{'name':n,'type':t} for n,t in hs],'expanded_literal_types':expanded,'actual_native_processes':3,'failed_attempts':[],'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
