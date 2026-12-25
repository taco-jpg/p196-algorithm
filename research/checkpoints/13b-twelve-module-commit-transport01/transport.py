#!/usr/bin/env python3
"""Import one reviewed Git bundle and publish one temporary result ref only."""
from pathlib import Path
import base64, hashlib, json, os, subprocess, sys, time
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ['RUNNER_TEMP'])/'twelve-module-commit-transport01'
OUT.mkdir(parents=True,exist_ok=True)
sequence=0

def digest(b): return hashlib.sha256(b).hexdigest()
def save(label,value):
 global sequence
 sequence+=1
 p=OUT/(f'{sequence:03d}_'+label+'.json')
 with p.open('x') as f:
  json.dump(value,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
 return p

def git(args,timeout=120):
 command=['git',*args]
 p=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,timeout=timeout)
 save('git',{'command':command,'exit_code':p.returncode,'stdout':p.stdout,'stderr':p.stderr})
 if p.returncode: raise RuntimeError('Git command failed; no automatic retry')
 return p.stdout.strip()

def main():
 own=Path(__file__).read_bytes()
 assert digest(own)==os.environ['TRANSPORT_SOURCE_SHA256']
 data=(HERE/'INTENT.record').read_bytes()
 assert digest(data)==os.environ['TRANSPORT_INTENT_SHA256']
 intent=json.loads(data)
 event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
 assert os.environ['GITHUB_EVENT_NAME']=='push'
 assert os.environ['GITHUB_RUN_ATTEMPT']=='1'
 assert os.environ['GITHUB_REPOSITORY']==intent['repository']
 assert os.environ['GITHUB_REF']=='refs/heads/'+intent['activation_branch']
 assert event.get('created') is True and event.get('deleted') is False
 assert event.get('before')=='0'*40
 assert event.get('after')==os.environ['GITHUB_SHA']==git(['rev-parse','HEAD'])
 assert event['repository']['full_name']==intent['repository']
 assert intent['target_main_mutation_permitted'] is False
 assert intent['result_branch']=='publication/13b-twelve-module-exact-commit-20261223-01'
 assert intent['target_commit']=='eb05d8e9a8c829c026de09023bfa7bdd470744d3'
 assert intent['base_commit']=='3d03a41f4020310b9087ea4a60f6cc2cf6dbe18d'
 assert intent['target_tree']=='977f15aec9d82a0c88d994153a84319b396ebf2b'
 assert digest(own)==intent['source_sha256']
 for item in intent['reviewed_records']:
  b=(HERE/item['path']).read_bytes()
  assert len(b)==item['bytes'] and digest(b)==item['sha256']
 save('preflight',{'status':'PASS','source_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':1,'intent_sha256':digest(data),'source_sha256':digest(own),'result_branch':intent['result_branch'],'main_mutation_permitted':False})
 bundle=OUT/'twelve_module_exact_commit.bundle'
 h=hashlib.sha256(); size=0
 with bundle.open('xb') as out:
  for item in intent['parts']:
   encoded=(HERE/item['path']).read_bytes()
   assert len(encoded)==item['encoded_bytes'] and digest(encoded)==item['encoded_sha256']
   chunk=base64.b64decode(encoded,validate=True)
   assert len(chunk)==item['bytes'] and digest(chunk)==item['sha256']
   out.write(chunk);h.update(chunk);size+=len(chunk)
  out.flush();os.fsync(out.fileno())
 assert size==intent['bundle_bytes'] and h.hexdigest()==intent['bundle_sha256']
 save('bundle',{'status':'EXACT','bytes':size,'sha256':h.hexdigest(),'part_count':len(intent['parts'])})
 git(['fetch','--no-tags','--depth=1','origin',intent['base_commit']])
 git(['bundle','verify',str(bundle)])
 assert git(['bundle','list-heads',str(bundle)])==intent['target_commit']+' HEAD'
 git(['fetch','--no-tags',str(bundle),'HEAD'])
 assert git(['rev-parse','FETCH_HEAD'])==intent['target_commit']
 assert git(['rev-parse',intent['target_commit']+'^{tree}'])==intent['target_tree']
 assert git(['rev-list','--parents','-n','1',intent['target_commit']]).split()==[intent['target_commit'],intent['base_commit']]
 actual=git(['diff','--name-status',intent['base_commit'],intent['target_commit']]).splitlines()
 assert actual==intent['exact_delta_name_status']
 assert len(actual)==71
 objects=set(git(['rev-list','--objects','--no-object-names',intent['target_commit'],'^'+intent['base_commit']]).splitlines())
 assert not objects.intersection(intent['permanently_forbidden_object_ids'])
 assert digest(('\n'.join(sorted(objects))+'\n').encode())==intent['new_object_set_sha256']
 ref='refs/heads/'+intent['result_branch']
 assert git(['ls-remote','--refs','origin',ref])==''
 save('push_claim',{'status':'FIRST_AND_ONLY_RESULT_REF_PUSH_RESERVED','target_commit':intent['target_commit'],'target_ref':ref,'main_mutation_permitted':False,'automatic_retry':False})
 git(['push','--porcelain','origin',intent['target_commit']+':'+ref])
 observed=git(['ls-remote','--refs','origin',ref])
 assert observed.split()==[intent['target_commit'],ref]
 save('result',{'status':'EXACT_TEMPORARY_RESULT_REF_PUBLISHED','commit':intent['target_commit'],'tree':intent['target_tree'],'base_commit':intent['base_commit'],'ref':ref,'main_mutated':False,'source_compiler_query_calls':0,'maintenance_repeated':False,'original_artifact_transfers':0})
 print('EXACT_TEMPORARY_RESULT_REF_PUBLISHED '+intent['target_commit'],flush=True)

if __name__=='__main__':
 try: main()
 except BaseException as error:
  save('failure',{'status':'STOPPED_WITHOUT_RETRY','error_type':type(error).__name__,'error':str(error),'main_mutated':False,'subsequent_push_permitted':False})
  raise
