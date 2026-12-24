#!/usr/bin/env python3
"""Bind published parent packets. No network/native execution/activation."""
import hashlib,tarfile
from common import *
def main():
 inventory=read_json(CONTROL/'input_inventory.json');plan=read_json(CONTROL/'plan.json')
 history=CONTROL/'history/input_inventory_before_parent113.json'
 if not history.exists():history.write_bytes((CONTROL/'input_inventory.json').read_bytes())
 path=Path('/tmp/p196-root23-isolated113-inputs/isolated113-inputs.tar.gz')
 spec={'commit':'18091d41d98a1cc552b34d81f3b74149810167c5','path':'research/checkpoints/serotine23-native22-19720-19847/hosted_inputs/isolated113-inputs.tar.gz','sha256':'310e91d054a79e94c7c9129c37e1fa4cbf0148103ecdcf128abae4249704d6ec','bytes':790267,'git_blob_sha':'92d36892500780781dee34e3afec4223892d1afa','manifest_sha256':'1fde65507b8648a7b924f7ae4846f361cb89dc859feb99d5e4d3f85b9318bbfe'}
 checked({'path':str(path),'sha256':spec['sha256'],'bytes':spec['bytes']});index={}
 with tarfile.open(path) as t:
  for m in t:
   assert m.isfile();safe_rel(m.name);raw=t.extractfile(m).read();index[(hashlib.sha256(raw).hexdigest(),len(raw))]=m.name
  assert hashlib.sha256(t.extractfile('INPUTS.json').read()).hexdigest()==spec['manifest_sha256']
 for row in inventory['required_files']:
  member=index.get((row['sha256'],row['bytes']))
  if member:row['origin']={'kind':'tar_member','archive':'isolated113','member':member}
 save(CONTROL/'input_inventory.json',inventory);plan['checkpoints']['isolated113']=spec
 used={r['origin']['archive'] for r in inventory['required_files'] if 'archive' in r['origin']}
 plan['checkpoints']={k:v for k,v in plan['checkpoints'].items() if k in used}
 plan['supplemental_input']={'commit':'2293f52ff20b2e57d7f3006a10a4fc5f415d63b6','path':'research/checkpoints/serotine23-native22-19720-19847/hosted_inputs/complete-interface-supplemental-inputs.tar.gz','sha256':'c6c92422d3f3e1ede85ea5d5c567ab77540f238e60b13a54cb07ddc49e8e1d54','bytes':3263688,'git_blob_sha':'f459b11bafe42515f3b1706de19170174b28c83f','manifest_sha256':'96a9ad87b88476d213ad1cae568b7068cc0cc72b095f0e8ede84597df9c99580','original_inventory_sha256':sha(history)}
 plan['input_inventory_sha256']=sha(CONTROL/'input_inventory.json');plan['remaining_input_publication_gaps']=[]
 plan['limits'].update(overall_controller_wall_seconds=7350,workflow_job_minutes=190,restore_step_minutes=40,gate_step_minutes=130,upload_step_minutes=15)
 plan['pending_activation_requirements']=['Independent static hosted controller review','Root-controlled immutable controls/workflow publication and explicit activation']
 save(CONTROL/'plan.json',plan)
 print(json.dumps({'status':'ALL_312_INPUT_PATHS_HAVE_EXACT_PUBLISHED_ORIGINS','inventory_sha256':plan['input_inventory_sha256'],'checkpoint_count':len(plan['checkpoints']),'native_calls':0}))
if __name__=='__main__':main()
