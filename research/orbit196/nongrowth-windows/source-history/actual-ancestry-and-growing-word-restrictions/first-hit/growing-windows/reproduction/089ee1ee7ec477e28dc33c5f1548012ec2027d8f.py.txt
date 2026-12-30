#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re
B=Path('/dev/shm/p196_2fda_native149/recovered157-orbit-growing-windows')
P=Path('/dev/shm/p196_2fda_native149/recovered155-orbit-growing-nine-profiles')
A=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-nine-profiles155')
D=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-windows157')
M='P196.Actual196OneGrowthFirstHitGrowingWindows'
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def js(x):return (json.dumps(x,indent=2)+'\n').encode()
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,p
 else:p.write_bytes(b)
 return pin(b)
source=(B/'sources'/(M.replace('.','/')+'.lean')).read_bytes()
assert re.findall(r'^import\s+(\S+)\s*$',source.decode(),re.M)==['P196.Actual196OneGrowthFirstHitGrowingNineProfiles']
oldraw=(A/'input-closure.json').read_bytes();old=json.loads(oldraw)
native_raw=(A/'attempt002-result.json').read_bytes();native=json.loads(native_raw)
assert native['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT' and native['inputs_unchanged']
assert native['source']['blob']=='fef1eb1f1b8f185af9c7ceafc6ff291f738eccd5'
assert native['object']['blob']=='051e1f53292d6962f97047699a4ca10c958e8e10'
rows=old['rows']+[{'module':'P196.Actual196OneGrowthFirstHitGrowingNineProfiles','source':native['source'],'object':native['object'],'imports':['P196.Actual196OneGrowthFirstHitGrowingZero'],'source_path':str(P/'sources/P196/Actual196OneGrowthFirstHitGrowingNineProfiles.lean'),'object_path':str(P/'lib/P196/Actual196OneGrowthFirstHitGrowingNineProfiles.olean'),'native_authority':pin(native_raw)}]
readback=[]
for row in rows:
 for kind,ext in [('source','.lean'),('object','.olean')]:
  previous=Path(row[kind+'_path']);data=previous.read_bytes();assert pin(data)==row[kind]
  destination=B/('accepted/sources' if kind=='source' else 'lib')/(row['module'].replace('.','/')+ext)
  write(destination,data);destination.chmod(0o444)
  assert destination.stat().st_nlink==1 and not destination.is_symlink()
  row['reused_'+kind+'_path']=str(previous);row[kind+'_path']=str(destination)
  readback.append({'module':row['module'],'kind':kind,'expected':row[kind],'actual':pin(data),'destination':str(destination),'mode':'0444','links':1,'symlink':False})
endpoints=['Actual196OneGrowthFirstHitGrowingWindows.'+x for x in re.findall(r'^#print axioms (\w+)$',source.decode(),re.M)]
assert len(endpoints)==9
closure={'schema':'p196.orbit.growing-windows.exact-input-closure.v1','status':'PREPARED_NOT_EXECUTED','candidate_module':M,'candidate_source':pin(source),'candidate_imports':['P196.Actual196OneGrowthFirstHitGrowingNineProfiles'],'rows':rows,'project_edges':old['project_edges']+[[M,'P196.Actual196OneGrowthFirstHitGrowingNineProfiles']],'standard_edges':old['standard_edges'],'compiler':old['compiler'],'checker':old['checker'],'limits':old['limits'],'toolchain':old['toolchain'],'expected_input_pairs':len(rows),'expected_input_members':2*len(rows),'project_nodes_with_candidate':len(rows)+1,'source_bytes':sum(r['source']['bytes'] for r in rows),'object_bytes':sum(r['object']['bytes'] for r in rows),'parent_native':pin(native_raw),'complete_prior_executed_closure':pin(oldraw),'current_parent_metadata_closure':pin((A/'author/current_closure.json').read_bytes()),'parent_complete_intake':{'blob':'3e2e7e3296c002fed8e5a676cba394321dde9732','sha256':'ba63a071e2aa60af8b7de86e676eb7c7aec9eae371a6cf6b756e1e9008ab6225','bytes':41779},'actual_parent_cap_peer':{'blob':'813ad6f6d8167884535ea7ee6645a8e42efbda9a','sha256':'8ad634e975cb7df8c105b99cb0b9b8d09557309d4a0e14714f092ae4fcef5771','bytes':207929},'accepted_rebuilds':0,'parent_replays':0,'object_decodes':0,'scope':['Reuse exactly seven already native-closed source/object pairs and their current separate source peers. No canonical registry promotion is made.','The ordinary emission is inherited from Word7, including its History100 and History010 overlap qualification.','LocalGrammar/History110 remains unbound after the recorded bounded lookup; no repeat search or verification credit is claimed.','The new ordinary-window inequalities are consequences of the existing complete target criterion and HighNineWord; no independent discovery or whole-preimage converse is claimed.','Every window is on the same complete growing predecessor. Both modes and the original FirstHitSegment remain inside the returned record.','Zero-flanked nine and eighteen remain possible; the two head-eighteen third values remain distinct.','The unqualified two-growth obstruction is rejected by known non-196 examples; global actual196 remains open.']}
assert len(closure['project_edges'])==7 and len(closure['standard_edges'])==1
for key in ('compiler','checker'):assert hashlib.sha256(Path(closure[key]['path']).read_bytes()).hexdigest()==closure[key]['sha256']
cp=write(B/'reports/import-closure.json',js(closure));ep=write(B/'reports/current-endpoints.json',js(endpoints))
driver=(A/'run_gate.py').read_text()
assert driver.count("MODULE='P196.Actual196OneGrowthFirstHitGrowingNineProfiles'")==1
current=driver.replace("MODULE='P196.Actual196OneGrowthFirstHitGrowingNineProfiles'","MODULE='"+M+"'").replace('p196.orbit.global-k1-growing-nine-profiles.','p196.orbit.global-k1-growing-windows.')
dp=write(B/'run_gate.py',current.encode())
delta={'schema':'Orbit.GrowingWindows.DriverDerivative.v1','before':pin(driver.encode()),'after':dp,'complete_before':driver,'complete_after':current,'edits':[{'before':"MODULE='P196.Actual196OneGrowthFirstHitGrowingNineProfiles'",'after':"MODULE='"+M+"'",'count':1},{'before':'p196.orbit.global-k1-growing-nine-profiles.','after':'p196.orbit.global-k1-growing-windows.','count':2}],'scope':'Only candidate module and report schema literals changed. All gates, parsing, allowlists and limits remain exact.'}
for name,body in [('source001.lean',source),('input-closure.json',js(closure)),('endpoints.json',js(endpoints)),('run_gate.py',current.encode()),('driver-derivative.json',js(delta)),('parent-materialization.json',js({'schema':'Orbit.GrowingWindows.ParentReadback.v1','status':'PASS_EXACT_14_READONLY_MEMBERS','rows':readback,'decodes':0,'rebuilds':0,'proof_invocations':0}))]:write(D/name,body)
checkpoint={'schema':'Orbit.GrowingWindows.SourcePreparation.v1','status':'SOURCE_ONLY_NATIVE_PENDING','source':pin(source),'closure':cp,'endpoints':ep,'driver':dp,'source_path':str(B/'sources'/(M.replace('.','/')+'.lean')),'stage_root':str(B),'heavy_lock':'/dev/shm/p196_2fda_native149/native-heavy.lock','counts':{'parents':7,'members':14,'project_edges':7,'standard_edges':1,'endpoints':9},'scope':closure['scope']}
write(D/'source-only-checkpoint.json',js(checkpoint));print(json.dumps(checkpoint,indent=2))
