from pathlib import Path
import json,hashlib,re,gzip,base64,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)].rstrip() for i,m in enumerate(ms)}
def verify(root):
 r=Path(root);rows=[]
 def raw(n):return (r/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,b=True):rows.append({'name':n,'passed':a==b})
 module='FutureNineSevenTransition';s=raw(module+'.lean').decode();a=raw(module+'Audit.lean').decode();v=js('LEAN_VERIFICATION.json');f=js('failed_attempt1/LEAN_VERIFICATION.json');e=js('OBJECT_ENCODING.json');x=js('LITERAL_TYPE_EXPANSION.json');c=js('SCALAR_QUOTIENT_CORRECTION.json')
 m=re.search(r'(?m)^theorem\s+(\w+)',s);public=s[m.end():s.index(':=',m.end())].rstrip();es=[a[m.end():a.index(':=',m.end())].rstrip() for m in re.finditer(r'(?m)^example\b',a)]
 ck('source',fp(s.encode()),v['source']);ck('audit',fp(a.encode()),v['audit']);ck('status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
 ck('one_public',len(re.findall(r'(?m)^theorem ',s)),1);ck('literal_count',len(es),2);ck('literal_public_type',es[0],public);ck('compact_contract',x['compact'],public);ck('expanded_contract',es[1],x['expanded'])
 ck('RunFrame_definition',decls(s)['RunFrame'],x['RunFrame_definition']);ck('no_admission',re.search(r'\b(?:sorry|admit|axiom)\b',s) is None)
 old=raw('failed_attempt1/'+module+'.lean').decode();ck('inverse_unique',old.count(c['before']),1);ck('forward',old.replace(c['before'],c['after']),s);ck('inverse',s.replace(c['after'],c['before']),old)
 ck('failed_source',fp(old.encode()),f['source']);ck('failed_audit',fp(raw('failed_attempt1/'+module+'Audit.lean')),f['audit']);ck('audit_unchanged',raw(module+'Audit.lean'),raw('failed_attempt1/'+module+'Audit.lean'))
 oldm=re.search(r'(?m)^theorem\s+(\w+)',old);ck('public_type_unchanged',old[oldm.end():old.index(':=',oldm.end())].rstrip(),public)
 ck('failed_codes',[z['returncode'] for z in f['stages']],[1]);ck('failed_log',fp(raw('failed_attempt1/compile.log'))['sha256'],f['stages'][0]['log_sha256']);ck('no_failed_object','object' not in f and 'object' not in f['stages'][0])
 ck('same_limits',v['limits'],f['limits']);ck('strict_limits',v['limits'],{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 ck('stage_order',[z['stage'] for z in v['stages']],['compile','official_replay','imported_audit']);ck('success_codes',[z['returncode'] for z in v['stages']],[0,0,0])
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
 compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean';checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
 commands=[[compiler,*flags,'-o',module+'.olean',module+'.lean'],[checker,module],[compiler,*flags,module+'Audit.lean']]
 for i,(z,cmd) in enumerate(zip(v['stages'],commands)):
  ck(str(i)+'.command',z['command'],cmd);ck(str(i)+'.timeout',z['timed_out'],False);ck(str(i)+'.wall',0<=z['seconds']<60);ck(str(i)+'.log',fp(raw(z['log']))['sha256'],z['log_sha256'])
  ck(str(i)+'.object',z['object'],v['object']);ck(str(i)+'.foundation',z['foundation_sha256_after'],v['foundation']['sha256']);ck(str(i)+'.dependencies',z['dependency_objects_unchanged'])
 ck('empty_replay',raw('official_replay.log'),b'')
 for n in ['compile.log','imported_audit.log']:
  text=raw(n).decode();ms=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S))
  ck(n+'.whole',''.join(z.group(0) for z in ms),text);ck(n+'.names',[z.group(1) for z in ms],['P196.Research.'+module+'.'+m.group(1)]);ck(n+'.axioms',{z.strip() for g in ms for z in g.group(2).split(',')},{'propext','Quot.sound'})
 ck('record_axioms',v['axioms'],['Quot.sound','propext'])
 for prefix in ['FutureNineFrame','Column26']:
  sv=js('reference/'+prefix+'_LEAN_VERIFICATION.json');ck(prefix+'.source',fp(raw('reference/'+prefix+'.lean')),sv['source']);ck(prefix+'.status',sv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
  ck(prefix+'.runtime',v['runtime'],sv['runtime']);ck(prefix+'.foundation',v['foundation'],sv['foundation'])
 ds=decls(s);ss=decls(raw('reference/Column26.lean').decode())
 for n in ['row_bit','row_high','row_low','row_ng','row_grow']:ck('exact_helper.'+n,ds[n],ss[n])
 ck('row_filter_reused','theorem nine_nine_correlated26_rows' not in s and 'have rows := nine_nine_correlated26_rows' in s);ck('future_frame_reused','have future := frame_next_support_and_nine_preservation' in s)
 packed=base64.b64decode(raw(e['path']));obj=gzip.decompress(packed);ck('carrier',fp(raw(e['path'])),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('object',fp(obj),v['object']);ck('object_limit',len(obj),e['decompression_limit_bytes'])
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in rows if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':rows,'count':len(rows),'failed':failed,'complete_public_type':public,'expanded_literal_type':x['expanded'],'RunFrame_definition':x['RunFrame_definition'],'actual_processes':4,'failed_compiles':1,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
