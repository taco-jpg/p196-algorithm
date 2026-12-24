#!/usr/bin/env python3
"""Bind both unchanged UniversalConstraint manifests to supported file maps."""
from pathlib import Path
import argparse,hashlib,json,re
if not __debug__:raise RuntimeError("Assertions are required; Python -O is forbidden")
ROOT=Path(__file__).resolve().parents[3]
PROJECT='Actual196UniversalStateConstraint'
MODULE='P196.FoldedDFAMonitor.TwentyOneStateLowerBound.UniversalConstraint'
DEPENDENCY='P196.FoldedDFAMonitor.TwentyOneStateLowerBound.MinimumStates'
DIRECTORY='reports/research/'+PROJECT+'/'
CHECKPOINT='research/checkpoints/41ada-universal-manifest-compatibility/'
VALIDATOR=CHECKPOINT+'verify-universal-manifest-binding.py'
ORIGINAL_COMMIT='120654292790a5aa424a0a1052594cfe6ac83430'
ORIGINALS={
 'publication_manifest.json':('e14a823f787a23ce1c4f4fb7958555c920bee1ef','e265cab83e634b767b28857df6ce3f4d97cafbf2d216c7d72c298f653952da76'),
 'source_manifest.json':('2bfb10a9aaaff11e0e80b4d1391f73bdd11e666f','10befef3ba91d83aa2b4a22973608a22a3e33a0e356f9ec2ed66a178d86a006f')}
RECEIPT_SHA='2c39a6deca6dc7de4012380cd1f1fbc99311baf2042d0e01e8fe47cb62d6ba37'
RECEIPT_BLOB='b4e4ce9c62e16ef9281f5143f7dbb3e8c6d3ab23'
REGISTRY_SHA='454071e17f773d6e41813b5dc7041a293c23c16cd0a617bacc12af096747a6df'
REGISTRY_BLOB='f8f353c69f89f35259bc085c8f457b408b349c65'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def module_path(name):return 'lean/'+name.replace('.','/')+'.lean'
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',type=Path);args=parser.parse_args()
 originals={};currents={}
 validator_hash=sha(Path(__file__).read_bytes())
 for name,(old_blob,old_hash) in ORIGINALS.items():
  old_raw=(ROOT/CHECKPOINT/(name+'.before.txt')).read_bytes()
  assert blob(old_raw)==old_blob and sha(old_raw)==old_hash
  old=json.loads(old_raw);raw=(ROOT/DIRECTORY/name).read_bytes();current=json.loads(raw)
  assert set(current)==set(old)|{'files','integrity_binding'}
  assert {k:v for k,v in current.items() if k not in {'files','integrity_binding'}}==old
  binding=current['integrity_binding']
  assert binding==dict(original_commit=ORIGINAL_COMMIT,original_manifest_git_blob=old_blob,
   original_manifest_sha256=old_hash,canonical_receipt_git_blob=RECEIPT_BLOB,
   canonical_receipt_sha256=RECEIPT_SHA,validator=VALIDATOR,validator_sha256=validator_hash,
   scope='Metadata integrity and correspondence only; original fields and proof bytes unchanged.')
  originals[name]=old;currents[name]=(current,sha(raw))
 publication=originals['publication_manifest.json'];intake=originals['source_manifest.json']
 assert publication['project']==PROJECT
 assert publication['source_count']==intake['source_count']==1
 assert publication['audited_endpoint_count']==intake['endpoint_count']==2
 assert len(publication['modules'])==len(intake['sources'])==1
 row=publication['modules'][0];source=intake['sources'][0]
 assert row['module']==MODULE and source['path']==module_path(MODULE)
 assert source['sha256']==row['source_sha256']
 assert source['imports']==[DEPENDENCY] and set(intake['direct_dependency_source_pin'])=={DEPENDENCY}
 expected={}
 for name,pin in [(MODULE,row['source_sha256']),(DEPENDENCY,intake['direct_dependency_source_pin'][DEPENDENCY])]:
  path=module_path(name);raw=(ROOT/path).read_bytes()
  assert sha(raw)==pin
  if name==MODULE:
   assert blob(raw)==row['git_blob']
   imports=[word for line in raw.decode().splitlines() if line.startswith('import ') for word in line[7:].split()]
   assert imports==source['imports']
  expected[path]={'sha256':pin,'bytes':len(raw)}
 registry_path=intake['registry_path'];assert registry_path=='lean/registry.d/'+PROJECT+'.json'
 registry_raw=(ROOT/registry_path).read_bytes()
 assert sha(registry_raw)==REGISTRY_SHA and blob(registry_raw)==REGISTRY_BLOB
 registry=json.loads(registry_raw);assert set(registry)=={PROJECT};registry=registry[PROJECT]
 assert registry['modules']==registry['roots']==[MODULE]
 endpoints=row['endpoints'];owners={e:MODULE for e in endpoints}
 assert len(endpoints)==len(set(endpoints))==2
 assert registry['endpoints']==endpoints and registry['endpoint_modules']==owners
 receipt_path=DIRECTORY+'verification.json';receipt_raw=(ROOT/receipt_path).read_bytes()
 assert sha(receipt_raw)==RECEIPT_SHA and blob(receipt_raw)==RECEIPT_BLOB
 receipt=json.loads(receipt_raw);assert receipt['status']=='passed' and receipt['errors']==[]
 assert PROJECT in receipt['requested_audit_projects']
 assert receipt['phases']['build']['status']=='passed'
 replay=receipt['phases']['kernel_replay']
 assert replay['status']=='passed' and replay['incomplete_count']==0 and replay['module_count']==1
 assert set(replay['accepted_module_keys'])=={MODULE}
 assert receipt['phases']['axioms']['status']=='passed' and receipt['phases']['axioms']['endpoint_entries_checked']==2
 observed=receipt['endpoint_audits'][PROJECT]['observed_axioms']
 assert set(observed)==set(endpoints)
 assert all(set(axioms)<={'propext','Classical.choice','Quot.sound'} for axioms in observed.values())
 for name in [MODULE,DEPENDENCY]:assert receipt['source_modules_sha256'][name]==expected[module_path(name)]['sha256']
 source_text=(ROOT/module_path(MODULE)).read_text()
 short_prints=[line.removeprefix('#print axioms ').strip() for line in source_text.splitlines() if line.startswith('#print axioms ')]
 assert short_prints==[e.rsplit('.',1)[1] for e in endpoints]
 expected[registry_path]={'sha256':REGISTRY_SHA,'bytes':len(registry_raw)}
 expected[receipt_path]={'sha256':RECEIPT_SHA,'bytes':len(receipt_raw)}
 assert len(expected)==4
 for current,_ in currents.values():assert current['files']==expected
 result=dict(status='PASS_EXACT_UNIVERSAL_METADATA_BINDING',original_commit=ORIGINAL_COMMIT,
  original_manifest_count=2,file_identity_count_per_manifest=4,source_count=1,direct_dependency_count=1,
  endpoint_count=2,canonical_source_commit=receipt['source_commit'],canonical_receipt_sha256=RECEIPT_SHA,
  current_manifest_sha256={k:v[1] for k,v in currents.items()},validator_sha256=validator_hash,
  all_original_fields_preserved=True,unchanged_auditor=True,unchanged_verifier=True,
  new_Lean_compiler_calls=0,new_kernel_replays=0,scope='Existing accepted proof reused; metadata compatibility only.')
 if args.output:
  args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
