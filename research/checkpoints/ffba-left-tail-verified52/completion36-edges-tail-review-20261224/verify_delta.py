from pathlib import Path
import hashlib,json,re
ROOT=Path('/workspace/scratch/ffba608bf883');OUT=Path(__file__).resolve().parent
AUTHOR=Path('/tmp/p196_completion36_edges_repair');NAME='RootEightPhaseSevenTwelveOneEdges';MODULE='P196.UniformCapLeftTailDynamics.'+NAME
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def check(name,ok):
 checks.append({'name':name,'passed':bool(ok)})
 assert ok,name
def put(name,data):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data if isinstance(data,bytes) else data.encode())
def doc(name,data):put(name,json.dumps(data,indent=2)+'\n')
mb=(AUTHOR/'manifest.json').read_bytes();m=json.loads(mb)
check('author manifest hash',sha(mb)=='4e923b26736a12321e9dc31b3a438817b43c139951c3af052dd65636d4109bcb')
for r in m['files']:
 b=(AUTHOR/r['path']).read_bytes();check('author:'+r['path'],len(b)==r['utf8_bytes'] and sha(b)==r['source_sha256']);put('author_packet/'+r['path'],b)
put('author_packet/manifest.json',mb)
ob=(AUTHOR/'history/source.lean').read_bytes();nb=(AUTHOR/(NAME+'.lean')).read_bytes();old,new=ob.decode(),nb.decode()
check('original frozen36 exact',ob==(ROOT/('provenance/completion36_assembly/frozen/source_text/'+MODULE.replace('.','/')+'.lean.txt')).read_bytes())
check('successor189df exact',sha(nb)=='189df94e7dfe4899d3eac8220b48822637dbd0d9539c744fa38c6019e82541e6')
rb=(AUTHOR/'history/receipt.json').read_bytes();r=json.loads(rb)
rp=ROOT/('p196-runtime/root35/original36_receipts/lean/verification/P196_UniformCapLeftTailDynamics_'+NAME+'/20261225T165845389899Z/receipt.json')
check('original receipt independently matches Root',rb==rp.read_bytes())
check('receipt source and failure exact',r['source_sha256']==sha(ob) and r['passed'] is False and len(r['steps'])==1 and r['steps'][0]['exit_code']==1)
log=(AUTHOR/'history/compile.log').read_bytes();check('full log matches receipt SHA',sha(log)==r['steps'][0]['log_sha256'])
loc=re.findall(rb'\.lean:(\d+):(\d+): error:',log)
check('eleven errors at three actual sites',len(loc)==11 and {int(x[0]) for x in loc}=={65,72,79})
def headers(s):
 return [{'name':x.group(1),'statement':s[x.start():s.index(':= by',x.end())].rstrip()} for x in re.finditer(r'(?m)^(?:private )?theorem\s+([A-Za-z_][A-Za-z_0-9]*)\b',s)]
h=headers(old);check('five theorem headers exact',len(h)==5 and h==headers(new))
a=re.findall(r'(?m)^#print axioms (.+)$',old);check('two audits exact',len(a)==2 and a==re.findall(r'(?m)^#print axioms (.+)$',new))
for pattern,label in [(r'(?m)^import .+$','imports'),(r'(?m)^set_option .+$','options')]:check(label+' exact',re.findall(pattern,old)==re.findall(pattern,new))
mark='/-- The true phase8 low inlet is explicit, including the12,9 wrap. -/'
check('entire public suffix exact',old[old.index(mark):]==new[new.index(mark):])
check('prefix definitions and tables exact',new.startswith(old[:old.index('  have hc2 : c=0 ∨ c=1 := by omega')]))
before='    rcases ha2 with rfl|rfl <;> rcases hc2 with rfl|rfl <;>\n      simp only [PhaseEightTwelveOneFront,Nat.reduceAdd,Nat.reduceDiv,\n        Nat.reduceMod,Nat.add_zero,Nat.zero_add] at * <;> omega\n'
sites=re.findall(r'    rcases ha2 with rfl\|rfl <;> rcases hc2 with rfl\|rfl <;>\n.*?(?=  · have ha2|\n/-- The true)',new,re.S)
check('exact three proof blocks',old.count(before)==3 and len(sites)==3);restored=new
for i,s in enumerate(sites):check('only hsecond normalization'+str(i),'at hsecond\n' in s and 'at *' not in s);restored=restored.replace(s,before,1)
check('inverse recovers all original bytes',restored==old)
check('eleven ground constructors',new[:new.index(mark)].count('      decide\n')==11)
check('no bypass introduced',not re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b',new))
cb=(ROOT/'p196-runtime/root35/original36_acceptance/accepted506_core.json').read_bytes();check('exact506 context',sha(cb)=='cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57')
core={x['module']:x for x in json.loads(cb)['pairs']};tuples=[]
for im in re.findall(r'(?m)^import\s+([\w.]+)',new):
 if im!='Lean.PrivateName':check('accepted import:'+im,im in core);tuples.append(core[im])
check('two accepted imports and unaccepted candidate',len(tuples)==2 and MODULE not in core)
doc('declaration_headers.json',{'theorems':h,'endpoint_audits':a});doc('accepted_dependency_bindings.json',{'core_sha256':sha(cb),'accepted_count':506,'direct_imports':tuples,'toolchain_import':'Lean.PrivateName'})
doc('validation.json',{'status':'PASS_METADATA_SOURCE_LOG_HEADER_AND_INVERSE_CHECKS','execution_context':'LOCAL_PYTHON_STDLIB_METADATA_ONLY','checks':checks,'checks_passed':len(checks),'source_sha256':sha(nb),'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'accepted_replays':0,'intake_calls':0,'archive_reads':0,'remote_calls':0})
print(json.dumps({'status':'PASS','checks':len(checks),'source_sha256':sha(nb),'log_bytes':len(log)}))
