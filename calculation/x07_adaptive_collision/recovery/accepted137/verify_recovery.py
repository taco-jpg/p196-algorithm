"""Read-only verification of the permanent accepted137 recovery map.

This program hashes ZIP members. It never invokes Lean, restores an active
object, or creates/changes any native replay ledger entry.
"""
from pathlib import Path
import argparse,hashlib,json,zipfile

EXPECTED={
 'map':'0a05d2c44b486163293f4abea598c5a42aa18af939f361339109b5aded36baac',
 'base':'78cc2a637edeb39d8ef23758e465bf36422384f2dfe8711cb4bcbe6557ab1e3b',
 'history':'bc05bb2f00f04d60c583d57f0fcb9c22c000fb37f63d2352c7299458ed4fab6a',
 'delta':'98aa0411180bbe4b8c84879fd51c3003380c5fe48cdb23d4c31ffa4422ab27d1',
 'intake':'8afcd8e9ece040e0fc9d9736b8b3a2c40eb201bb96248b7a13c481265df15d3d',
 'manifest':'80f3e10727fb12ad140da81bce866c19288c87b311016c48acfa9604f9ff442f',
 'ledger':'f1974873942152425a31d6588e07de4f464a62e5975ac6fd0c257d64e9d24144',
 'binding':'a4b73eeb856533cc3ca6cb1c6c446cae5ea594a4caae58b49c1819abecaf4aff',
 'report':'77b48725b95aac993fbeb14a662102370ba0c1044f294efb2f2ba1ef3900219c'}

def digest(f):
 h=hashlib.sha256();n=0
 while True:
  b=f.read(1048576)
  if not b:break
  h.update(b);n+=len(b)
 return h.hexdigest(),n

def file_digest(p):
 with p.open('rb') as f:return digest(f)

def require(b,msg):
 if not b:raise ValueError(msg)

def verify(args):
 paths={key:Path(getattr(args,key)) for key in ['map','base','history','delta','intake']}
 for key,p in paths.items():require(file_digest(p)[0]==EXPECTED[key],key+' archive or map hash mismatch')
 m=json.loads(paths['map'].read_text())
 require(m['missing_components']==[],'recovery map has unresolved components')
 require(m['native_ledger_entries_created_or_modified'] is False,'ledger mutation claim')
 require(m['proof_processes_started']==0 and m['active_lean_objects_restored'] is False,'unexpected execution or restoration claim')
 zs={key:zipfile.ZipFile(paths[key]) for key in ['base','history','delta','intake']}
 try:
  for key,z in zs.items():require(len(z.namelist())==len(set(z.namelist())),key+' contains duplicate entries')
  zi=zs['intake'];raw=zi.read('original/manifest.json')
  require(hashlib.sha256(raw).hexdigest()==EXPECTED['manifest'],'original manifest hash mismatch')
  original=json.loads(raw)
  expected={f['path']:f for mod in original['modules'] for f in mod['files']}
  actual={f['path']:f for f in m['files']}
  require(len(actual)==len(m['files'])==819,'duplicate/missing map file')
  require(set(actual)==set(expected),'map differs from original819-file inventory')
  require(original['module_count']==273 and m['closure_modules']==273,'wrong module closure')
  require(original['github_sha']=='101a0d1980ee4e6d4c63766f40e900c80b4bab02','wrong accepted137 source')
  counts={key:0 for key in ['base','history','delta']}
  for n,f in actual.items():
   e=expected[n]
   require(f['sha256']==e['sha256'] and f['bytes']==e['bytes'],n+' differs from original manifest')
   require(f['archive'] in counts and f['member']==n,n+' has an unexpected locator')
   counts[f['archive']]+=1
   with zs[f['archive']].open(f['member']) as src:require(digest(src)==(e['sha256'],e['bytes']),n+' bytes do not match original manifest')
  require(counts=={'base':777,'history':15,'delta':27},'unexpected archive split')
  require(len(zs['delta'].namelist())==27,'delta has unlisted entries')
  for n,key in [('manifest.json','manifest'),('kernel-replay-ok.json','ledger'),('native_replay_ledger_binding.json','binding'),('verification.json','report')]:
   require(hashlib.sha256(zi.read('original/'+n)).hexdigest()==EXPECTED[key],n+' original bytes mismatch')
  for f in m['original_metadata']:
   require(f['archive']=='intake','metadata is not from original intake')
   with zi.open(f['member']) as src:require(digest(src)==(f['sha256'],f['bytes']),'metadata hash mismatch')
  binding=json.loads(zi.read('original/native_replay_ledger_binding.json'))
  require(binding==m['original_binding'],'original binding was altered')
  require(binding['entries_created_or_modified'] is False and binding['accepted_selected_modules']==137,'binding acceptance scope mismatch')
  require(binding['ledger_sha256']==EXPECTED['ledger'] and binding['report_sha256']==EXPECTED['report'],'binding does not identify originals')
  require(binding['source_commit']=='101a0d1980ee4e6d4c63766f40e900c80b4bab02' and binding['run_id']=='51599670150','binding source/run mismatch')
  return {'status':'PASS_EXACT_BYTE_RECOVERY_ONLY','closure_modules':273,'closure_files_checked':819,'original_metadata_files_checked':len(m['original_metadata']),'file_origin_counts':counts,'original_binding':binding,'missing_components':[],'proof_processes_started':0,'active_lean_objects_restored':False,'native_ledger_entries_created_or_modified':False,'verifier_sha256':file_digest(Path(__file__))[0],'input_sha256':{key:file_digest(p)[0] for key,p in paths.items()}}
 finally:
  for z in zs.values():z.close()

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 for key in ['map','base','history','delta','intake']:p.add_argument('--'+key,required=True)
 p.add_argument('--receipt',required=True)
 a=p.parse_args();result=verify(a)
 Path(a.receipt).write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result))
