from pathlib import Path
import hashlib,json,re,os
ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'runtime_pending/actual_continuation/fifteen_sixth_core_repair'
PACK=OUT
SOURCE=ROOT/'frontier_pending/fifteen_sixth_core_source02/Terminal73FifteenSixthCore.lean'
BRIDGE=ROOT/'runtime_pending/outgoing_dual_bridge'
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(name,b):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
def dump(name,v):return write(name,(json.dumps(v,indent=2)+'\n').encode())
assert not (OUT/'CONFIG.json').exists(),'reconcile existing configuration'
OUT.mkdir(parents=True,exist_ok=True)
cone_bytes=(PACK/'AUTHOR_CONE.json').read_bytes();cone=json.loads(cone_bytes)
api_bytes=(PACK/'AUTHOR_API.json').read_bytes();api=json.loads(api_bytes)
assert pin(cone_bytes)['git_blob']=='a6b9058e5ecb2813b4da5fb95aaf98ee49e88919'
assert pin(api_bytes)==cone['complete_api']
source=SOURCE.read_bytes();sp=pin(source)
assert sp==cone['subject'] and sp['git_blob']=='973eea459860f372cb5ee2133e662911f90e8dcf'
order=cone['dependency_order'];assert len(order)==8 and sum(x['subject'] for x in order)==1
seen={'Std'}
for row in order:
    assert set(row['imports'])<=seen,row['module']
    seen.add(row['module'])
    full=next(x for x in api['whole_sources'] if x['module']==row['module'])
    assert pin(full['source_text'].encode())==full['pin']==row['pin']
for row in api['own']:
    assert row['source']==sp and pin(row['full'].encode())==row['full_pin']
    assert row['full'] in source.decode()
assert len(api['own'])==9 and len(api['prints'])==2
oldbase=ROOT/'runtime_pending/actual_continuation/fifteen_sixth_core'
iv=json.loads((PACK/'AUTHOR_INVERSE.json').read_bytes())
assert iv['current_full']==source.decode() and pin(iv['old_full'].encode())==iv['old']
assert iv['old_full']==(oldbase/'local_b4720a_attempt01/source_0/SOURCE.lean.txt').read_text()
x=iv['old_full']
for op in iv['operations']:
    assert x.count(op['old_text'])==1;x=x.replace(op['old_text'],op['new_text'])
assert x==source.decode()
for op in reversed(iv['operations']):
    assert x.count(op['new_text'])==1;x=x.replace(op['new_text'],op['old_text'])
assert x==iv['old_full']
oldapi=json.loads((oldbase/'SOURCE_CORE_API.json').read_bytes());byname={r['name']:r for r in api['own']}
for r in oldapi['own']:
    n=byname[r['name']];assert n['type']==r['type'] and n['type_pin']==r['type_pin']
    if r['visibility']=='private':assert n['full']==r['full']
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac)\b',source.decode())
failure=json.loads((oldbase/'AUTHENTICATION.json').read_bytes())
assert failure['status']=='ONE_ORIGINAL_WALL_LIMIT_RETAINED_NO_OBJECT_ADOPTION' and failure['source_result']==cone['original_result']

namespace=re.search(r'^namespace (\S+)',source.decode(),re.M).group(1)
prints=[namespace+'.'+s for s in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
assert prints==cone['selectors']
prior_bytes=(BRIDGE/'IMPORTS.json').read_bytes();prior=json.loads(prior_bytes)
assert pin(prior_bytes)['git_blob']=='5bc7deeb1b5b309076f2f0198aaa4db35002f651' and len(prior['installed'])==6
ab=(BRIDGE/'AUTHENTICATION.json').read_bytes();auth=json.loads(ab)
assert pin(ab)['git_blob']=='9bf5d9fc0034aecc395cd334a1a6cc46bac85d70'
rb=(BRIDGE/'local_830133_attempt01/source_0/RESULT.json').read_bytes();result=json.loads(rb)
assert pin(rb)==auth['process'] and result['status']=='PASS' and result['adoptable_object']
assert result['source']==auth['source'] and result['object']==auth['raw_object']
new={'module':auth['module'],'source':auth['source'],'object':auth['raw_object'],'path':auth['local_object'],'read_only':True,'process':auth['process'],'authentication':pin(ab),'compressed':auth['compressed'],'qualification':'LOCAL_OFFICIAL_SOURCE_PROCESS_AXIOMS_PASS_RAW_VERIFIED_RESTORE_ONLY'}
by={x['module']:x for x in prior['installed']};assert new['module'] not in by;by[new['module']]=new
installed=[by[x['module']] for x in order[:-1]]
assert len(by)==7 and len(installed)==7
for row,decl in zip(installed,order[:-1]):
    assert row==by[decl['module']]
    assert (row.get('source') or {'sha256':row['source_sha256']})['sha256']==decl['pin']['sha256']
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o222==0
assert all(next(y for y in installed if y['module']==x['module'])==x for x in prior['installed'])
imports={'schema':'p196-local-fifteen-sixth-originals-v1','status':'EXACT_7_ORIGINALS_INSTALLED_READ_ONLY','installed':installed,'source_invocations':0,'original_endpoint_requests':0,'history':{'six_originals':pin(prior_bytes),'outgoing_authentication':pin(ab)}}
projection={'schema':'p196-local-fifteen-sixth-projection-v1','status':'READY_FOR_EXACT_FIRST_SOURCE_INVOCATION','source_cone':pin(cone_bytes),'source_api':pin(api_bytes),'dependency_order':[x['module'] for x in order],'complete_source_rows':order,'accepted_rows':installed,'scope':{'subjects':1,'original_imports':7,'total_modules':8,'prints':2},'no_held_subjects':True,'accepted_source_compiles':0}
policy=(ROOT/'runtime_pending/fifteen_fifth_core_repair/AGENTS_CURRENT.md').read_bytes()
config={'schema':'p196-local-fifteen-sixth-v1','owner':'runtime_setup','authorization':{'text':'Root standing authorization permits the first changed-source proof repair in this non-held lane after complete author source/interface checks.','source_handoff':pin((PACK/'AUTHOR_HANDOFF.json').read_bytes()),'source_cone':pin(cone_bytes),'source_api':pin(api_bytes),'scope':'1 new / 7 accepted / 8 total / 2 prints'},'policy':pin(policy),'scope':{'subjects':1,'original_imports':7,'total_modules':8,'prints':2,'old_source_compiles':0,'original_endpoint_requests':0},'limits':{'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1},'sources':[{'module':order[-1]['module'],'source_file':str(SOURCE),'pin':sp,'prints':prints,'prior_status':'CHANGED_SOURCE_AFTER_RETAINED_WALL_LIMIT','depends_on_subjects':[]}],'excluded':['manager420 cf44/1265/792bd sources','all Root-reserved sources','all actual wrappers','all accepted sources from compilation'],'audit_observer_correction':'a6832d86bf1d664ff853b452e564f96b597e1edf'}
config['prior_original']={'source':iv['old'],'source_result':cone['original_result'],'authentication':pin((oldbase/'AUTHENTICATION.json').read_bytes()),'unchanged_retry':False,'declaration_attribution':None}
projection['prior_original']=config['prior_original']
base_path=ROOT/'runtime_pending/actual_continuation/triple_pullback/run_local_721303_once.py'
old=base_path.read_text();current=old;operations=[]
for before,after in [('runtime_pending/actual_continuation/triple_pullback','runtime_pending/actual_continuation/fifteen_sixth_core_repair'),('local_721303_attempt01','local_973eea_attempt01'),('EXACT_27_ORIGINALS_INSTALLED_READ_ONLY','EXACT_7_ORIGINALS_INSTALLED_READ_ONLY'),('==27','==7'),('==14','==2'),('p196-local-triple-pullback-','p196-local-fifteen-sixth-')]:
    count=current.count(before);assert count>0,(before,count)
    operations.append({'before':before,'after':after,'occurrences':count});current=current.replace(before,after)
recovered=current
for op in reversed(operations):
    assert recovered.count(op['after'])==op['occurrences'];recovered=recovered.replace(op['after'],op['before'])
assert recovered==old
pins={}
for name,value in [('CONFIG.json',config),('IMPORTS.json',imports),('PROJECTION.json',projection),('RUNNER_INVERSE.json',{'schema':'p196-literal-runner-whole-inverse-v1','baseline_path':str(base_path),'baseline':pin(old.encode()),'current':pin(current.encode()),'operations':operations,'forward_and_reverse_exact':True,'function_bodies_unchanged':True})]:pins[name]=dump(name,value)
pins['AGENTS_CURRENT.md']=write('AGENTS_CURRENT.md',policy)
pins['run_local_973eea_once.py']=write('run_local_973eea_once.py',current.encode())
for name,filename in [('CORE_CONE.json','AUTHOR_CONE.json'),('CORE_API.json','AUTHOR_API.json'),('HANDOFF.json','AUTHOR_HANDOFF.json'),('INVERSE.json','AUTHOR_INVERSE.json')]:pins['SOURCE_'+name]=write('SOURCE_'+name,(PACK/filename).read_bytes())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':config['scope'],'pins':pins}))
