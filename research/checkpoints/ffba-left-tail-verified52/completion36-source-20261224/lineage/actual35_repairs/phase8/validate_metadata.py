from pathlib import Path
import re,json,hashlib,difflib
R=Path('/workspace/scratch/ffba608bf883'); O=R/'provenance/completion35_phase8_nil_repair'
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda x:json.dumps(x,ensure_ascii=False,indent=2)+'\n'
checks=[]
def ck(n,v):
 checks.append({'check':n,'passed':bool(v)})
 assert v,n
short='RootEightPhaseTenTwoSevenPhaseEight'; module='P196.UniformCapLeftTailDynamics.'+short
old=(O/'history/source.lean').read_bytes(); new=(O/(short+'.lean')).read_bytes()
os=b'        exact hDne (List.length_eq_zero_iff.mp (by omega))'; ns=b'        exact hDne (by simpa using hlen)'
ck('original hash',H(old)=='18101665f6b91907915af7e60242cef4f9de7184c831f5fb96e7287472fc9b2e')
ck('successor hash',H(new)=='067c62744797e0da077a1cff0558727874641486da1dcdf453f83e86b82c5115')
ck('unique original line127',old.count(os)==1 and old.splitlines()[126]==os)
ck('forward exact delta',old.replace(os,ns)==new)
ck('inverse exact delta',new.count(ns)==1 and new.replace(ns,os)==old)
rp=R/'p196-runtime/root35/original35_receipts/lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseTenTwoSevenPhaseEight/20261225T145648606060Z/receipt.json'
receipt=rp.read_bytes(); r=json.loads(receipt)
ck('original receipt hash',H(receipt)=='536587289fcdda9a3ac9fcd9c76f0df5dcdcb965929f800aa9c6a5af8efbdac1')
ck('receipt source identity',r['module']==module and r['source_sha256']==H(old))
ck('compile only failure',not r['passed'] and len(r['steps'])==1 and r['steps'][0]['name']=='compile' and r['steps'][0]['exit_code']==1)
rawp=R/'p196-runtime/root35/original35_job160150227511.log';raw=rawp.read_bytes()
ck('retained stdout hash',H(raw)=='7d9cd1b56f5f5429877bb87a875b972dc0da166f9f622e96678e703dbb62f5bf')
lines=[re.sub(r'^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z ','',s) for s in raw.decode().splitlines()]
events=[]
for i,s in enumerate(lines):
 if s.startswith('{'):
  try:x=json.loads(s)
  except json.JSONDecodeError:continue
  if x.get('module')==module:events.append((i,x))
aa=[i for i,x in events if x.get('name')=='compile'];bb=[i for i,x in events if x.get('status')=='FAILED_NOT_ACCEPTED']
ck('unique diagnostic frames',len(aa)==len(bb)==1 and aa[0]<bb[0])
a,b=aa[0]+1,bb[0];part=lines[a:b]
ck('one trailing stdout empty line',part[-1]=='' and part[-2]!='')
log=('\n'.join(part[:-1])+'\n').encode()
ck('full compiler log authentic',H(log)==r['steps'][0]['log_sha256']=='5d986744add9c96f5547369d0827708c9f920a96e8d4c4a00c04c6f2eacfbd34')
ck('single line127 diagnostic',log.count(b': error:')==1 and b'.lean:127:51: error: omega could not prove the goal:' in log)
(O/'history/receipt.json').write_bytes(receipt);(O/'history/compile.log').write_bytes(log)
extract={'schema':'p196-completion35-phase8-original-failure-extraction/v1','run_id':51802970569,'job_id':160150227511,'attempt':1,'head':'b46b5169afd98dd2065fe1145de7f95cf5155805','retained_stdout':{'path':str(rawp),'git_blob':'81776402f4bc5a6543b48bed1115984e16d02030','sha256':H(raw),'utf8_bytes':len(raw)},'compile_log':{'sha256':H(log),'utf8_bytes':len(log),'original_stdout_lines':[a+1,b-1],'normalization':'Strip timestamp prefixes and one stdout-added terminal blank line; full bytes match the original receipt.'},'receipt':{'path':str(rp),'sha256':H(receipt),'utf8_bytes':len(receipt)},'remote_log_reads':0,'archive_reads':0,'compiler_calls':0}
(O/'history/extraction_binding.json').write_text(J(extract))
def headers(s):
 t=s.decode();out=[]
 for m in re.finditer(r'^(?:(private|protected)\s+)?theorem\s+([A-Za-z0-9_]+)',t,re.M):
  out.append({'name':m.group(2),'header':t[m.start():t.index(':=',m.end())].rstrip()})
 return out
oh,nh=headers(old),headers(new);ck('two complete headers',len(oh)==2);ck('all headers unchanged',oh==nh)
ot,nt=old.decode(),new.decode()
for n,p in [('imports',r'^import .*$'),('options',r'^set_option .*$'),('audits',r'^#print axioms .*$')]:ck(n+' unchanged',re.findall(p,ot,re.M)==re.findall(p,nt,re.M))
ck('two audits',len(re.findall(r'^#print axioms ',nt,re.M))==2)
ck('no sorry or axiom declaration',not re.search(r'^\s*(sorry\b|axiom\b)',nt,re.M))
fp=R/'p196-runtime/root35/controller35_static_checkout/research/checkpoints/ffba-left-tail-verified52/completion35-source-20261224/source_text/P196/UniformCapLeftTailDynamics'/(short+'.lean.txt')
ck('frozen35 original match',fp.read_bytes()==old)
(O/'proof_only.diff').write_text(''.join(difflib.unified_diff(ot.splitlines(True),nt.splitlines(True),fromfile='history/source.lean',tofile=short+'.lean')))
(O/'all_theorem_headers.json').write_text(J(oh))
repair={'schema':'p196-completion35-phase8-nil-proof-repair/v1','status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE_GATES','module':module,'original':{'source_sha256':H(old),'utf8_bytes':len(old),'status':'FAILED_NOT_ACCEPTED','receipt_sha256':H(receipt),'compile_log_sha256':H(log),'run_id':51802970569,'job_id':160150227511,'attempt':1},'successor':{'source_sha256':H(new),'utf8_bytes':len(new)},'delta':{'original_line':127,'old':os.decode(),'new':ns.decode(),'purpose':'Directly consume the already-simplified empty-list equality hlen.'},'unchanged':{'headers':2,'audits':2,'imports':True,'options':True,'resource_limits':True,'all_other_source_bytes':True},'execution_context':'LOCAL_NATIVE_PYTHON_TEXT_AND_HASH_METADATA_ONLY','compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0,'accepted_replays':0,'ref_mutations':0,'native_proofs':'PENDING','peer_review':'PENDING'}
(O/'repair.json').write_text(J(repair))
validation={'status':'PASS','execution_context':'LOCAL_NATIVE_PYTHON_TEXT_AND_HASH_METADATA_ONLY','check_count':len(checks),'checks':checks,'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0}
(O/'data_validation.json').write_text(J(validation))
items=[{'relative_path':str(p.relative_to(O)),'sha256':H(p.read_bytes()),'utf8_bytes':p.stat().st_size} for p in sorted(O.rglob('*')) if p.is_file() and p.name not in ['manifest.json','publication_binding.json']]
(O/'manifest.json').write_text(J({'schema':'p196-completion35-phase8-repair-packet/v1','source_sha256':H(new),'original_source_sha256':H(old),'files':items,'endpoint_count':2,'status':'SOURCE_ONLY_PENDING_REVIEW_AND_NATIVE_GATES'}))
print(J({'status':'PASS','checks':len(checks),'source_sha256':H(new),'source_bytes':len(new),'compile_log_sha256':H(log),'compile_log_bytes':len(log),'manifest_sha256':H((O/'manifest.json').read_bytes()),'packet':str(O)}))
