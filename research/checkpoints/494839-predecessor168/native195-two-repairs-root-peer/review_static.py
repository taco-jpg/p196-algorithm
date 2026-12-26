from pathlib import Path
import json,hashlib,re
out=Path('/workspace/scratch/494839441414/root_two_native_repairs_review');out.mkdir(exist_ok=True)
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
def apirow(root,r,p=None):
 b=(root/(p or r['source_file'])).read_bytes();n=r['name']
 ck(n+':source',pin(b)==r['source']);ck(n+':range',b[r['start_byte']:r['end_byte']]==r['full'].encode())
 for k in ['full','type','body']:ck(n+':'+k,pin(r[k].encode())==r[k+'_pin'])
 pre=r['full'][:-len(r['body'])];ck(n+':body_suffix',r['full'].endswith(r['body']))
 ck(n+':type_assembly',pre.endswith(r['delimiter']) and pre[:-len(r['delimiter'])].strip()==r['type'].strip())
r=Path('semantic_five_row_timeout_repair');a=json.loads((r/'COMPLETE_API.json').read_text())
for x in a['own']+a['called']:apirow(r,x)
old=(r/'history/ClockZeroFiveRowBoundaryCompatibility.lean.txt').read_text();new=(r/'source/P196/W20ScalarT240/ClockZeroFiveRowBoundaryCompatibility.lean.txt').read_text();v=new
inv=json.loads((r/'WHOLE_SOURCE_INVERSE.json').read_text())
for e in reversed(inv['operations']):
 if e['kind']=='replace':ck('boundary:replace_unique',v.count(e['after'])==1);v=v.replace(e['after'],e['before'],1)
 elif e['kind']=='insert_before':ck('boundary:insert_unique',v.count(e['text']+e['anchor'])==1);v=v.replace(e['text']+e['anchor'],e['anchor'],1)
 else:raise AssertionError('inverse kind')
ck('boundary:full_inverse',v==old)
for name in ['edge_cellB','caps_cellB','caps_closed_impossible']:
 st='theorem '+name;ot=old[old.index(st):old.index(':= by',old.index(st))];nt=new[new.index(st):new.index(':= by',new.index(st))];ck('boundary:'+name+':type',ot==nt)
ck('boundary:limits',re.findall(r'^set_option .*',old,re.M)==re.findall(r'^set_option .*',new,re.M))
ck('boundary:prints',re.findall(r'^#print .*',old,re.M)==re.findall(r'^#print .*',new,re.M))
ck('boundary:no_large_context_omega','omega' not in new[new.index('theorem edge_cellB'):new.index('theorem caps_cellB')])
r=Path('frontier_incoming_two_column_arithmetic_repair');a=json.loads((r/'COMPLETE_API.json').read_text());apirow(r,a['old'],'original/SOURCE.lean.txt');apirow(r,a['current'],'source/Terminal21IncomingTwoColumnArithmetic.lean.txt')
old=(r/'original/SOURCE.lean.txt').read_text();new=(r/'source/Terminal21IncomingTwoColumnArithmetic.lean.txt').read_text();v=new
inv=json.loads((r/'WHOLE_SOURCE_INVERSE.json').read_text())
for e in reversed(inv['operations']):ck('incoming:replace_unique',v.count(e['after'])==1);v=v.replace(e['after'],e['before'],1)
ck('incoming:full_inverse',v==old);ck('incoming:public_type',a['old']['type']==a['current']['type'])
ck('incoming:limits',re.findall(r'^set_option .*',old,re.M)==re.findall(r'^set_option .*',new,re.M))
ck('incoming:prints',re.findall(r'^#print .*',old,re.M)==re.findall(r'^#print .*',new,re.M))
report={'schema':'p196-two-native-repair-root-static-comparison-v1','status':'PASS','checks':checks,'count':len(checks),'Lean_invocations':0,'query_or_model_invocations':0}
p=out/'COMPARISON.json';p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'checks':len(checks),'pin':pin(p.read_bytes())}))
