"""Second bounded controls review of46700; no fixture or proof execution."""
from pathlib import Path
import copy,hashlib,json
ROOT=Path(__file__).resolve().parents[5]
B=ROOT/'calculation/direct196_odd_overflow_5c8c'
I=B/'verification/b_nine_count_stage1_retry1/local_readback/index.json'
idx=json.loads(I.read_text());checks=[]
def pin(data):
 b=data.encode() if isinstance(data,str) else data
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(label,value):
 checks.append({'name':label,'passed':bool(value)});assert value,label
files={}
for e in idx['files']:
 s=Path(e['local_path']).read_text();check('actual whole '+e['candidate_path'],all(pin(s)[k]==e[k] for k in pin(s)));files[e['candidate_path']]=s
base=json.loads(Path(idx['baseline_authority']).read_text())['candidate_files']
def selected(suffix):return next(v for k,v in files.items() if k.endswith(suffix))
delta=json.loads(selected('/controls_delta.json'));plan=json.loads(selected('/plan.json'))
check('exact frozen candidate',idx['candidate']=='46700b01f583381c23b9d836ce80b269c27d3065')
check('repair ancestry',idx['parent']=='72cf8398181be2279132677a2ce34318600fd46e')
groups=0
for d in delta['program_derivations']:
 old=base[d['path']];new=files[d['path']]
 check('baseline pin '+d['path'],pin(old)==d['before']);check('selected pin '+d['path'],pin(new)==d['after'])
 f=old
 for e in d['groups']:
  check('unique literal '+d['path']+' '+str(groups),f.count(e['before'])==1)
  f=f.replace(e['before'],e['after']);groups+=1
 check('full literal forward '+d['path'],f==new)
 r=new
 for e in reversed(d['groups']):
  check('unique inverse '+d['path']+' '+e['after'][:35],r.count(e['after'])==1)
  r=r.replace(e['after'],e['before'])
 check('full literal inverse '+d['path'],r==old)
check('exact eight literal groups',groups==8)
def apply_ops(data,ops,reverse=False):
 data=copy.deepcopy(data)
 for e in reversed(ops) if reverse else ops:
  node=data
  for k in e['path'][:-1]:node=node[k]
  key=e['path'][-1]
  if e['op']=='add':
   if reverse:
    check('inverse added value '+str(e['path']),node[key]==e['after']);del node[key]
   else:
    check('new field absent '+str(e['path']),key not in node);node[key]=e['after']
  else:
   before,after=(e['after'],e['before']) if reverse else (e['before'],e['after'])
   check('exact JSON value '+str(e['path']),node[key]==before);node[key]=after
 return data
counts=[]
for d in delta['json_derivations']:
 old,new=base[d['path']],files[d['path']];ops=d['operations'];counts.append(len(ops))
 check('JSON baseline pin '+d['path'],pin(old)==d['before']);check('JSON selected pin '+d['path'],pin(new)==d['after'])
 f=apply_ops(json.loads(old),ops);r=apply_ops(json.loads(new),ops,True)
 check('whole JSON forward '+d['path'],json.dumps(f,ensure_ascii=False,indent=2)+'\n'==new)
 check('whole JSON inverse '+d['path'],json.dumps(r,ensure_ascii=False,indent=2)+'\n'==old)
check('JSON counts2/26/8',counts==[2,26,8])
control='calculation/direct196_odd_overflow_5c8c/isolated/b_nine_count_stage1/'
oldp=json.loads(base[control+'policy.json']);newp=json.loads(files[control+'policy.json'])
op,np=oldp['program_sha256'],newp['program_sha256'];changed=[k for k in op if op[k]!=np[k]]
check('same638 pin domain',set(op)==set(np) and len(np)==638)
check('exact five changed pins',set(changed)==set(delta['changed_policy_pins']) and len(changed)==5)
check('633 exact retained pins',sum(op[k]==np[k] for k in op)==633)
for k in changed:check('new program pin '+k,pin(files[k])['sha256']==np[k])
for key in ['input_modules','target_order','scope','runtime','limits','utility_path','utility_sha256','protected_sha256','audit_contract','prerequisites','preserved_file_sha256']:
 check('unchanged policy '+key,newp[key]==oldp[key])
input_names=[n for names in newp['input_modules'].values() for n in names]
check('334 distinct original inputs',len(input_names)==len(set(input_names))==334)
check('single selected module',len(newp['targets'])==1 and newp['target_order']==['P196.Direct196Overflow.NongrowingNineCount'])
check('26 commands6196 tests',newp['prerequisites']['required_commands']==26 and newp['prerequisites']['required_tests']==6196)
branch='ci/direct196-nongrowing-nine-count-retry1-5c8c105226cc';oldbranch=oldp['branch']
workflow='.github/workflows/research-direct196-nongrowing-nine-count-native.yml'
check('both branch guards current',all(branch in files[control+k] and oldbranch not in files[control+k] for k in ['common.py','prepare_original314.py']))
check('new branch policy',newp['branch']==plan['branch']==branch)
sha=pin(files[control+'policy.json'])['sha256'];wf=files[workflow]
check('workflow selector changed',branch in wf and oldbranch not in wf)
check('both policy contexts',wf.count('      PINS_SHA256: '+sha)==1 and wf.count('          CURRENT_PINS_SHA256: '+sha)==1)
audit=plan['unchanged_audit'];check('same complete full5audit',all(pin(base[audit['path']])[k]==audit[k] for k in ['bytes','sha256','git_blob']))
check('selected reviewed source',files[plan['selected_source']['installed_path']]==(B/'proof_repairs/nongrowing_nine_count_native_retry1/NongrowingNineCount.lean.txt').read_text())
inv=json.loads(selected('/workflow_inventory.json'));rows=inv['rows']
check('42 unique workflows',len(rows)==42 and len({x['path'] for x in rows})==42)
check('only selected workflow changed',[x['path'] for x in rows if x['changed']]==[workflow])
check('only selected workflow matches',[x['path'] for x in rows if x['matches_reserved_branch']]==[workflow])
for row in rows:
 check('parent binding '+row['path'],row['parent_git_blob']==row['before']['git_blob'])
 if not row['changed']:check('retained workflow '+row['path'],row['before']==row['after'])
 else:check('current workflow pin',row['after']==pin(wf))
report={'schema':'p196.nine-count.retry1.root-bounded-control-peer.v1',
 'status':'SOURCE_CONTROL_REVIEW_ONLY_NOT_NATIVE_ACCEPTANCE','candidate':idx['candidate'],'candidate_tree':idx['tree'],'parent':idx['parent'],
 'scope':'Second narrow delta over46700; prior425 root review1d81 reused outside this slice.',
 'reused_review':{'commit':'1d81b73380b419bba778799bc3f783ad7d606ebd','sha256':'5725f532b79072aeb00c66aefbcf852ffe55cf111712c720976cdc54c132d8bc','passed':122,'failed':0,'qualification':'Prior42/44 payload slice; unchanged two excluded payloads remain under the independent complete633 review.'},
 'readback_index':pin(I.read_bytes()),'checks':checks,'passed':len(checks),'failed':0,'findings':[],
 'review_harness_correction':'The input_modules field is grouped. The review counts its flattened distinct module names rather than its group keys; no controller correction was required.',
 'assessments':[
  'All13 current whole bodies match saved actual readback identities. Seven active changes are bounded by four text and three JSON roundtrips.',
  'Eight literal groups recover exact425 bodies in both directions. Mathematical changes are the reviewed two private repairs.',
  'JSON operations2/26/8 change only the selected mutation value, exact source/peer history and dependent policy pins.',
  'The failed source and closed original endpoint remain recorded; no failed target action receives acceptance credit.',
  'Both branch guards and both workflow policy-digest contexts select the same repaired candidate.',
  'The633 retained pins,334 inputs, full5audit, resources and26-suite6196-test contract remain unchanged.',
  'The42-entry workflow domain retains41 old sources and changes only the selected trigger and two digest contexts.',
  'No fixture, compiler, replay, original-evidence, acceptance or ref action was performed. Fresh owner admission remains separate.'
 ],'review_script':pin(Path(__file__).read_bytes())}
out=Path(__file__).with_name('source_control_review.json');out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'passed':len(checks),'failed':0,'report':str(out),'pin':pin(out.read_bytes())}))
