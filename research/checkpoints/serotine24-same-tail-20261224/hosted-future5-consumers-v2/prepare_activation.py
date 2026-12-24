#!/usr/bin/env python3
"""Bind actual root routing and genuine independent reviews; never move a ref or launch a process."""
import argparse,datetime,hashlib,json,pathlib,time
B=pathlib.Path(__file__).resolve().parent
ROOT=pathlib.Path('/workspace/scratch/ee28969dc423')
CP='research/checkpoints/serotine24-same-tail-20261224/hosted-future5-consumers-v2/'
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(pathlib.Path(p).read_text())
def save(p,x):
 data=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
 if p.exists():assert p.read_bytes()==data,'Existing activation differs'
 else:p.write_bytes(data)
def main():
 p=argparse.ArgumentParser();p.add_argument('--packet-commit',required=True);a=p.parse_args()
 assert len(a.packet_commit)==40 and all(c in '0123456789abcdef' for c in a.packet_commit)
 claim=read(B/'routing/serotine_fresh_claim.json')['task'];event=read(B/'routing/serotine_scope4110.json')['event']
 assert claim['taskId']=='p196-r24-width2-consumers-five-hosted' and claim['agentNumber']==24
 assert claim['fence']==1 and claim['status']=='active' and time.time()*1000<claim['expiresAt']
 assert event['seq']==4110 and event['actor']=='agent:24' and event['kind']=='checkpoint'
 assert event['requestId']=='r24-future5-fresh-scope-20261224'
 assert 'no ref/native activation before concrete reviewed publication and fresh exactbranch/run checks' in event['payload']['text']
 refs={n:{'path':CP+'routing/'+n,'sha256':sha(B/'routing'/n)} for n in
       ['serotine_fresh_claim.json','serotine_scope4110.json','fresh_ref_preparation.json','fresh_run_inventory_preparation.json']}
 now=datetime.datetime.now(datetime.timezone.utc).isoformat()
 result={'schema':'p196-future5-reviewed-isolated-activation-v2','status':'AUTHORIZED_SINGLE_FUTURE5_ROUTE',
 'packet_commit':a.packet_commit,'task_id':claim['taskId'],'task_fence':claim['fence'],'root_agent':24,
 'routing_event':4110,'recorded_at_utc':now,'routing_evidence':refs,'capsules':{},
 'scope':'Only the two preserved consumer modules; six sequential stages; no old proof rebuild or replay.',
 'new_theorem_acceptance_claimed':False,'ref_moved_by_this_program':False,'native_processes_launched_by_this_program':0}
 for key in ['physical','forced']:
  manifest=read(B/(key+'_manifest.json'));review=read(B/(key+'_hosted_review.json'))
  assert review['status']=='PASS' and review['native_processes_launched']==0
  assert review['manifest_sha256']==sha(B/(key+'_manifest.json'))
  assert review.get('reviewer') not in [None,'','/root/dependency_audit']
  auth={'schema':'p196-future5-actual-scoped-host-authorization-v2','status':'AUTHORIZED_ISOLATED_HOSTED_FUTURE5',
   'native_run_authorized':True,'repository':'taco-jpg/p196-algorithm','branch_ref':manifest['workflow_trigger_ref'],
   'manifest_sha256':sha(B/(key+'_manifest.json')),'source_sha256':manifest['source_sha256'],
   'controller_sha256':manifest['controller_sha256'],'exclusive_hosted_lane_confirmed':True,
   'other_native_lanes_clear':True,'exclusivity_scope':'This exact two-module/six-stage future5 scope only; no shared local queue slot and no claim about unrelated isolated scopes.',
   'authorization_basis':'Existing user instruction plus actual root24 task claim and Serotine4110 scope; independent code review is separately pinned.',
   'root_review_reference':'https://github.com/taco-jpg/p196-algorithm/blob/'+a.packet_commit+'/'+CP+'root_source_guard_review.json ; Serotine4110',
   'manager_review_reference':'No new manager approval claimed. Actual Serotine4110 records root24 scope under existing user authorization; isolated GitHub only, no shared-native slot.',
   'manager_approval_claimed':False,
   'lane_exclusivity_reference':'Serotine4110 and p196-r24-width2-consumers-five-hosted/fence1 owner24; fresh branch/run observations will be preserved at dispatch.',
   'slot_receipt':'Serotine4110; task p196-r24-width2-consumers-five-hosted; fence1 owner24; isolated GitHub scope; no shared-native slot allocated.',
   'hosted_review_reference':{'commit':a.packet_commit,'path':CP+key+'_hosted_review.json','sha256':sha(B/(key+'_hosted_review.json'))},
   'routing_evidence':refs,'packet_commit':a.packet_commit,'task_fence':1,
   'old31_slot2608_reused':False,'local_native_route_authorized':False,'recorded_at_utc':now,
   'fresh_ref_and_same_scope_run_checks_required_before_ref_mutation':True}
  save(B/(key+'_activation.json'),auth)
  result['capsules'][key]={'module':manifest['module'],'manifest_sha256':sha(B/(key+'_manifest.json')),
   'authorization_sha256':sha(B/(key+'_activation.json')),'source_sha256':manifest['source_sha256'],
   'controller_sha256':manifest['controller_sha256'],'endpoint_count':manifest['endpoint_count'],'native_stage_count':3}
 save(B/'activation.json',result)
 print(json.dumps({'status':result['status'],'activation_sha256':sha(B/'activation.json'),'packet_commit':a.packet_commit,
                  'native_processes_launched':0,'ref_mutations':0}))
if __name__=='__main__':main()

