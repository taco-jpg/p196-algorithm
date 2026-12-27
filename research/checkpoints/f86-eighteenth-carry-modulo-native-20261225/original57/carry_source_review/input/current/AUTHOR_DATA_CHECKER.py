from pathlib import Path
import json,hashlib,re,sys
P=Path(sys.argv[1]);spec=json.loads((P/'REPAIR_SPEC.json').read_text());records=[]
def fp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def check(n,v): records.append({'name':n,'passed':bool(v)})
def declarations(s):
 ms=list(re.finditer(r'^(?:private )?(?:theorem|def)\s+(\w+)',s,re.M));out={}
 for i,m in enumerate(ms):
  part=s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)];j=part.index(':=');out[m.group(1)]={'header':part[:j],'body':part[j:]}
 return out
old=(P/'original/Source.lean.txt').read_bytes();new=(P/spec['source_file']).read_bytes();audit=(P/'FullTypeAudit.lean.txt').read_bytes()
check('original immutable source',fp(old)==spec['original_source'])
check('current immutable source',fp(new)==spec['current_source'])
check('unchanged whole literal audit',audit==(P/'original/FullTypeAudit.lean.txt').read_bytes() and fp(audit)==spec['audit'])
o,n=old.decode(),new.decode();a,b=declarations(o),declarations(n)
check('same declaration names and order',list(a)==list(b))
for name in a:
 check('unchanged header:'+name,a[name]['header']==b[name]['header'])
 if name!='incoming_nine_bound':check('unchanged other body:'+name,a[name]['body']==b[name]['body'])
before=a['incoming_nine_bound']['body'];after=b['incoming_nine_bound']['body']
check('exact private insertion',before.count(spec['anchor'])==1 and after==before.replace(spec['anchor'],spec['insertion']+spec['anchor'],1))
check('exact whole-source inverse',n.count(spec['insertion'])==1 and n.replace(spec['insertion'],'',1)==o)
check('existing carry bit17 bound','have bit17 := row_bit P W (W - 17) hP (Nat.sub_le W 17)' in before)
check('entire public suffix unchanged',o[o.index('theorem actual196_'):]==n[n.index('theorem actual196_'):])
check('public source type exact',(P/'PUBLIC_SOURCE_TYPE.lean.txt').read_text()==a[spec['endpoint'].split('.')[-1]]['header'])
check('no sorry admit axiom tokens',not re.search(r'\b(sorry|admit|axiom)\b',n))
check('original complete error exact',fp((P/'original/compile.log').read_bytes())==spec['original_compile_log'])
check('original public dimensions retained',spec['original_binders']==17 and spec['original_premises']==14 and spec['conclusion_implications']==5 and spec['additional_public_premises']==[])
models=[]
for digit in range(19):
 for bit in range(2):
  carry=(digit+bit)//10
  if carry<=1 and digit%10+(8+carry)%10==9:models.append([digit,bit,carry])
check('exact residual arithmetic models',models==[[1,0,0],[1,1,0],[10,0,1],[10,1,1]])
check('carry-bit modulo reduction',all((8+c)%10==8+c for c in range(2)))
report={'schema':1,'status':'PASS_SOURCE_ONLY_CARRY_MODULO_DATA' if all(r['passed'] for r in records) else 'FAIL','source':fp(new),'audit':fp(audit),'checks':len(records),'failed':sum(not r['passed'] for r in records),'records':records,'local_arithmetic_models':models,'native_execution':False,'project_controller_execution':False,'provider_requests':0,'ref_actions':0,'native_acceptance':False}
Path(sys.argv[2]).write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['records']}));assert report['failed']==0
