#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re,shutil,os
B=Path('/dev/shm/p196_2fda_native149/recovered155-orbit-growing-nine-profiles')
P=Path('/dev/shm/p196_2fda_native149/recovered153-orbit-growing-zero')
D=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-nine-profiles155')
M='P196.Actual196OneGrowthFirstHitGrowingNineProfiles'
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists(): assert p.read_bytes()==b,p
 else:p.write_bytes(b)
 return pin(b)
def js(x):return (json.dumps(x,indent=2)+'\n').encode()
source=(B/'sources'/(M.replace('.','/')+'.lean')).read_bytes()
assert pin(source)=={'blob':'8e360de48f24fffe2a37d957dd3437d6eed4111c','sha256':'5200dc679e8ba786eae0a83ff229274250438fde7ce3e266b4220d803abf49e4','bytes':18496}
oldraw=(P/'reports/import-closure.json').read_bytes();old=json.loads(oldraw)
native_raw=(P/'attempt002/result.json').read_bytes();native=json.loads(native_raw)
assert native['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and native['inputs_unchanged']
rows=old['rows']+[{'module':'P196.Actual196OneGrowthFirstHitGrowingZero','source':native['source'],'object':native['object'],'imports':['P196.Actual196OneGrowthFirstHitPreimage'],'source_path':str(P/'sources/P196/Actual196OneGrowthFirstHitGrowingZero.lean'),'object_path':str(P/'lib/P196/Actual196OneGrowthFirstHitGrowingZero.olean'),'native_authority':pin(native_raw)}]
readback=[]
for row in rows:
 for kind,ext in [('source','.lean'),('object','.olean')]:
  previous=Path(row[kind+'_path']);data=previous.read_bytes();assert pin(data)==row[kind],(row['module'],kind)
  destination=B/('accepted/sources' if kind=='source' else 'lib')/(row['module'].replace('.','/')+ext)
  write(destination,data);destination.chmod(0o444)
  row['reused_'+kind+'_path']=str(previous);row[kind+'_path']=str(destination)
  readback.append({'module':row['module'],'kind':kind,'pin':pin(data),'destination':str(destination),'exact':True})
endpoints=['Actual196OneGrowthFirstHitGrowingNineProfiles.'+x for x in re.findall(r'^#print axioms (\w+)$',source.decode(),re.M)]
assert len(endpoints)==8
closure={
 'schema':'p196.orbit.growing-nine-profiles.exact-input-closure.v1','status':'PREPARED_NOT_EXECUTED',
 'candidate_module':M,'candidate_source':pin(source),'candidate_imports':['P196.Actual196OneGrowthFirstHitGrowingZero'],
 'rows':rows,'project_edges':old['project_edges']+[[M,'P196.Actual196OneGrowthFirstHitGrowingZero']],
 'standard_edges':old['standard_edges'],'compiler':old['compiler'],'checker':old['checker'],'limits':old['limits'],'toolchain':old['toolchain'],
 'expected_input_pairs':len(rows),'expected_input_members':2*len(rows),'project_nodes_with_candidate':len(rows)+1,
 'source_bytes':sum(r['source']['bytes'] for r in rows),'object_bytes':sum(r['object']['bytes'] for r in rows),
 'parent_native':pin(native_raw),'complete_prior_executed_closure':pin(oldraw),
 'parent_complete_intake':pin((P/'packet/final-intake.json').read_bytes()),
 'actual_parent_root_peer':{'blob':'cef1a2b6a6353d2550b693eea4772176d03c8ae0','sha256':'9258bddf10d9e35818fcb5c452d6026728bd0d27498fb4dc0b2912f188be1081','bytes':12009},
 'accepted_rebuilds':0,'parent_replays':0,'object_decodes':0,
 'scope':['Reuse exactly six already closed source/object pairs.','Historical History010 Criterion receives no additional verification credit.',
          'LocalGrammar/History110 is still unbound after the previously recorded bounded lookup; that lookup is not repeated.',
          'The original first-hit record, same incoming canonical predecessor and both mode alternatives remain.',
          'All new source-nine restrictions are necessary conditions; no whole preimage converse or global decimal196 exclusion is claimed.']}
assert len(closure['project_edges'])==6 and len(closure['standard_edges'])==1
for key in ('compiler','checker'):
 assert hashlib.sha256(Path(closure[key]['path']).read_bytes()).hexdigest()==closure[key]['sha256']
cp=write(B/'reports/import-closure.json',js(closure))
ep=write(B/'reports/current-endpoints.json',js(endpoints))
driver=(P/'run_gate.py').read_text()
assert driver.count("MODULE='P196.Actual196OneGrowthFirstHitGrowingZero'")==1
current=driver.replace("MODULE='P196.Actual196OneGrowthFirstHitGrowingZero'","MODULE='"+M+"'").replace("p196.orbit.global-k1-growing-zero.","p196.orbit.global-k1-growing-nine-profiles.")
dp=write(B/'run_gate.py',current.encode())
delta={'schema':'Orbit.GrowingNineProfiles.DriverDerivative.v1','before':pin(driver.encode()),'after':dp,'complete_before':driver,'complete_after':current,
 'edits':[{'before':"MODULE='P196.Actual196OneGrowthFirstHitGrowingZero'",'after':"MODULE='"+M+"'",'count':1},
 {'before':'p196.orbit.global-k1-growing-zero.','after':'p196.orbit.global-k1-growing-nine-profiles.','count':2}],'scope':'Only candidate module and report schema literals changed. No gate/allowlist/limits/proof parser changes.'}
for name,body in [('source001.lean',source),('input-closure.json',js(closure)),('endpoints.json',js(endpoints)),('run_gate.py',current.encode()),('driver-derivative.json',js(delta)),('parent-materialization.json',js({'schema':'Orbit.GrowingNineProfiles.ParentReadback.v1','status':'PASS_EXACT_12_READONLY_MEMBERS','rows':readback,'decodes':0,'rebuilds':0,'proof_invocations':0}))]:
 write(D/name,body)
checkpoint={'schema':'Orbit.GrowingNineProfiles.SourcePreparation.v1','status':'SOURCE_ONLY_NATIVE_PENDING','source':pin(source),'closure':cp,'endpoints':ep,'driver':dp,'source_path':str(B/'sources'/(M.replace('.','/')+'.lean')),'stage_root':str(B),'heavy_lock':'/dev/shm/p196_2fda_native149/native-heavy.lock','counts':{'parents':6,'members':12,'project_edges':6,'standard_edges':1,'endpoints':8},'scope':closure['scope']}
write(D/'source-only-checkpoint.json',js(checkpoint));print(json.dumps(checkpoint))
