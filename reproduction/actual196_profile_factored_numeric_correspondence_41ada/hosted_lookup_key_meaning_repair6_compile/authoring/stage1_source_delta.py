"""Only new text/JSON/AST comparisons; never execute any subject source."""
import ast, hashlib, json, re
from pathlib import Path
H=Path(__file__).resolve().parent; B=H.parent; P=B/'packet'; O=H/'packet';O.mkdir(exist_ok=False)
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def get(p):return json.loads((P/p).read_bytes())
checks=[]
def check(n,a,e=True):
 ok=type(a) is type(e) and a==e
 if isinstance(a,bytes):a=pin(a)
 if isinstance(e,bytes):e=pin(e)
 r={'id':len(checks)+1,'name':n,'actual':a,'expected':e,'status':'PASS' if ok else 'FAIL'};checks.append(r)
 with (H/'source_delta_progress.jsonl').open('a') as f:f.write(json.dumps(r)+'\n')
def write(p,b):
 f=O/p;f.parent.mkdir(parents=True,exist_ok=True)
 with f.open('xb') as s:s.write(b)
old=(P/'restore_inputs.py').read_bytes();new=old;ops=[]
for a,b,n in [(b"int('2420')",b"int('2442')",2),(b"int('1444')",b"int('1466')",1)]:
 offsets=[m.start() for m in re.finditer(re.escape(a),new)];check('restorer occurrences '+a.decode(),len(offsets),n);before=pin(new);new=new.replace(a,b)
 ops.append({'before':a.decode(),'after':b.decode(),'occurrences':n,'offsets':offsets,'input':before,'output':pin(new)})
write('restore_inputs.py',new)
check('restorer exact inverse',new.replace(b"int('2442')",b"int('2420')").replace(b"int('1466')",b"int('1444')"),old)
check('restorer byte length unchanged',len(new),23544);check('restorer lines unchanged',new.count(b'\n'),old.count(b'\n'))
oldplan=(P/'plan.json').read_bytes();oldhash=pin(old)['sha256'];newhash=pin(new)['sha256'];check('single plan restorer pin',oldplan.count(oldhash.encode()),1)
plan=oldplan.replace(oldhash.encode(),newhash.encode());write('plan.json',plan);check('plan exact inverse',plan.replace(newhash.encode(),oldhash.encode()),oldplan)
oldco=(P/'run_first_compile.py').read_bytes();oh=pin(oldplan)['sha256'];nh=pin(plan)['sha256'];check('single coordinator plan pin',oldco.count(oh.encode()),1)
co=oldco.replace(oh.encode(),nh.encode());write('run_first_compile.py',co);check('coordinator exact inverse',co.replace(nh.encode(),oh.encode()),oldco)
req=get('requirements.json');index=get('checkout_payload_index.json');tree=ast.parse(new.decode());constants={}
for n in tree.body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant):constants[n.targets[0].id]=n.value.value
for k,v in [('REQUIREMENTS_SHA',pin((P/'requirements.json').read_bytes())['sha256']),('ORIGINAL_REQUIREMENTS_SHA',pin((P/'requirements.json').read_bytes())['sha256']),('CHECKOUT_INDEX_SHA',pin((P/'checkout_payload_index.json').read_bytes())['sha256']),('CHECKOUT_INDEX_BYTES',len((P/'checkout_payload_index.json').read_bytes())),('CHECKOUT_TREE',index['git_tree'])]:check('executable checkout binding '+k,constants[k],v)
check('checkout origin requirements',index['origin_requirements'],pin((P/'requirements.json').read_bytes()))
vals={'entry_count':len(index['entries']),'total_payload_bytes':sum(x['bytes'] for x in index['entries']),'maximum_payload_bytes':max(x['bytes'] for x in index['entries'])}
for k,v in vals.items():check('checkout fixed rows arithmetic '+k,index[k],v)
bound=[];checkout=[]
for n in ast.walk(tree):
 if not isinstance(n,ast.Compare):continue
 s=ast.get_source_segment(new.decode(),n)
 if "int('2442')" in s or "int('1466')" in s:
  call=next(x for x in ast.walk(n) if isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id=='int');v=int(call.args[0].value);expected=req['distinct_payloads'] if 'len(contents)' in s else req['required_paths'];check('current restorer boundary line '+str(n.lineno),v,expected);bound.append({'line':n.lineno,'source':s,'expected':expected})
 for k,v in vals.items():
  if "index['"+k+"']" in s and isinstance(n.comparators[-1],ast.Constant):check('executable checkout '+k,n.comparators[-1].value,v);checkout.append({'line':n.lineno,'source':s,'expected':v})
 if "len(index['entries'])" in s and isinstance(n.comparators[-1],ast.Constant):check('preliminary checkout length',n.comparators[-1].value,vals['entry_count']);checkout.append({'line':n.lineno,'source':s,'expected':vals['entry_count']})
check('three current restoration gates',len(bound),3);check('four checkout count sum max gates',len(checkout),4)
for n,a,e in [('requirements destination rows',len(req['destinations']),2442),('requirements unique destinations',len({r['path'] for r in req['destinations']}),2442),('requirements contents',len(req['contents']),1466),('requirements protected paths',req['required_paths'],2442),('requirements locator count',req['distinct_payloads'],1466)]:check(n,a,e)
expected={}
for r in req['contents'].values():
 x=r if r['kind']=='git_blob' else r['carrier'] if r['kind'] in {'gzip_decode','zip_member','base64_zip_member'} else None
 if x:expected[x['sha256']]={'sha256':x['sha256'],'git_blob':x['blob'],'bytes':x['bytes']}
check('checkout exact Git/nested-carrier fixture',{x['sha256']:x for x in index['entries']},expected)
def funcs(b):
 s=b.decode();return {(n.name,n.lineno):ast.get_source_segment(s,n) for n in ast.walk(ast.parse(s)) if isinstance(n,ast.FunctionDef)}
a=funcs(old);b=funcs(new);affected=[list(k) for k in a if a[k]!=b[k]];check('only current restorer/main functions affected',sorted(affected),[['main',414],['restore_inputs',378]])
result={'schema':'p196-repair3-restorer-boundary-new-source-delta-v1','parent_commit':'4443cabad1ec0bdfe05c31a0602b2f650f8fa4b6','restorer_operations':ops,'restorer':pin(new),'plan':pin(plan),'coordinator':pin(co),'plan_edit':{'old_restorer_sha256':oldhash,'new_restorer_sha256':newhash,'occurrences':1},'coordinator_edit':{'old_plan_sha256':oh,'new_plan_sha256':nh,'occurrences':1},'checks':len(checks),'passed':sum(r['status']=='PASS' for r in checks),'failed':sum(r['status']!='PASS' for r in checks),'records':checks,'new_current_boundary_gates':bound,'new_checkout_gate_inventory':checkout,'checkout_fixture':vals,'affected_functions':affected,'old_comparisons_replayed':0,'subject_calls':0,'compiler_calls':0,'decoder_calls':0,'original_calls':0}
(H/'source_delta_result.json').write_bytes(enc(result));print(json.dumps({k:v for k,v in result.items() if k in ['restorer','plan','coordinator','checks','passed','failed']}))
if result['failed']:raise RuntimeError('New source delta mismatch; retain completed records without replay.')
