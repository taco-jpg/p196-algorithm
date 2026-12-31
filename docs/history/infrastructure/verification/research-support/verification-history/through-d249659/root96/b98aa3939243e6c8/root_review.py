#!/usr/bin/env python3
"""Root review of sealed61414 controls; no native execution."""
from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
mp=W/'controls/manifest.json';m=json.loads(mp.read_bytes());c=json.loads((W/'controls/config.json').read_bytes())
assert pin(mp)['sha256']=='bce99208786588f224ef3b6fc0fbfb939216a71aa6121f9aa4f1d0484afec202'
for row in m['files']:assert pin(W/row['relative_path'])=={k:row[k] for k in ('bytes','sha256','git_blob')},row['relative_path']
assert len(m['files'])==176
assert c['limits']=={'seconds_per_action':1200,'address_space_bytes':8589934592,'threads':1}
assert c['execution_owner']=='/root' and c['allowed_axioms']==['propext','Classical.choice','Quot.sound']
assert c['fixed_order']==['P196.Direct196Overflow.BSixFourteenFourteenReturn'] and c['fixed_graph_count']==98
for k,v in [('full_theorem_assertions',2),('definition_signatures',2),('definition_body_assertions',2),('axiom_endpoint_count',4)]:assert c[k]==v
assert c['targets'][0]['source']['git_blob']=='40a45f606e99cf74f786ae38a35282220289af4e'
assert c['targets'][0]['audit']['git_blob']=='831c324434d0dda929f3caf970a159de1a57e782'
assert c['source_peers'][0]['git_blob']=='30b18fd2ee6857dccba6a663e5a0ed5100d5ee30'
run=(W/'controls/run_six_fourteen_fourteen.py').read_text()
reference=(W.parent/'root95-six-nine-nine-native-recovery-v1/controls/run_six_nine_nine.py').read_text()
def gates(x):return x[x.index("     text=action('strict-build'"):x.index("     assert pin(obj)==receipt['object']")]
assert gates(run)==gates(reference)
assert 'wall=1200' in run and "fcntl.flock(global_lock,fcntl.LOCK_EX)" in run
assert not (W/'stage/accepted.json').exists() and not (W/'stage/attempts').exists()
ready=json.loads((W/'readiness.json').read_bytes())
result={'schema':'p196.root61414-sealed-controls-review.v1','status':'REVIEWED_FOR_FIXED_FOUR_ACTION_ATTEMPT','reviewer':'/root','manifest':pin(mp),'frozen_files_exact':len(m['files']),'config':pin(W/'controls/config.json'),'runner':pin(W/'controls/run_six_fourteen_fourteen.py'),'gate_body':{'bytes':len(gates(run).encode()),'sha256':hashlib.sha256(gates(run).encode()).hexdigest()},'source_peer':'30b18fd2ee6857dccba6a663e5a0ed5100d5ee30','source_graph_nodes':98,'providers':97,'preflight':pin(W/'readiness.json'),'limits':c['limits'],'full_theorem_assertions':2,'complete_predicates':2,'axiom_endpoint_count':4,'native_actions':0,'accepted_provider_replays':0,'note':'Only this new candidate receives four native actions. Existing provider objects and all historical evidence qualifications are reused unchanged.'}
(W/'root_review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
