#!/usr/bin/env python3
"""Restoration controls only; no compiler/checker/solver process."""
import ast, json, stat, sys, tempfile, warnings, zipfile
from pathlib import Path
from unittest import mock
import restore_bootstrap as B
HERE=Path(__file__).resolve().parent
def rejects(fn,label):
 try: fn()
 except (ValueError,FileExistsError,KeyError): return label
 raise ValueError('Negative control accepted: '+label)
def main():
 checks=[]
 for name in ['restore_bootstrap.py','restore_completed_increments.py','make_packet.py','make_increment_plan.py']:
  ast.parse((HERE/name).read_text());checks.append('AST:'+name)
 with mock.patch.object(B.subprocess,'run',side_effect=AssertionError('No process allowed')):
  with tempfile.TemporaryDirectory(prefix='p196_bootstrap_controls_') as temp:
   root=Path(temp)
   B.need(B.relative('safe/nested/file')==Path('safe/nested/file'),'safe path');checks.append('safe_relative_path')
   for name in ['../outside','/absolute','x/../../outside','x\\y','./x','x//y','']:
    checks.append(rejects(lambda n=name:B.relative(n),'reject_path:'+repr(name)))
   good=root/'good.zip'
   with zipfile.ZipFile(good,'w') as z:z.writestr('nested/value.txt','exact bytes')
   B.unpack_zip(good,root/'good');B.need((root/'good/nested/value.txt').read_text()=='exact bytes','ZIP roundtrip')
   checks.append('ZIP_regular_file_roundtrip')
   checks.append(rejects(lambda:B.unpack_zip(good,root/'good'),'reject_existing_destination'))
   for label,names in [('traversal',['../outside']),('duplicate',['x','x'])]:
    bad=root/(label+'.zip')
    with warnings.catch_warnings():
     warnings.simplefilter('ignore')
     with zipfile.ZipFile(bad,'w') as z:
      for name in names:z.writestr(name,'x')
    checks.append(rejects(lambda p=bad,n=label:B.unpack_zip(p,root/n),'reject_ZIP_'+label))
   bad=root/'symlink.zip'
   with zipfile.ZipFile(bad,'w') as z:
    info=zipfile.ZipInfo('link');info.create_system=3;info.external_attr=(stat.S_IFLNK|0o777)<<16;z.writestr(info,'../outside')
   checks.append(rejects(lambda:B.unpack_zip(bad,root/'symlink'),'reject_ZIP_symlink'))
   plan=json.loads((HERE/'plan.json').read_text());bundle=Path(plan['small_import_bundle']['local_path'])
   B.bound(bundle,plan['small_import_bundle'])
   manifest=B.unpack_small(bundle,root/'small',(HERE/'small_imports_manifest.json').read_bytes())
   B.check_small_receipts(manifest,root/'small',plan)
   checks.append('actual81_payloads_15accepted_1pending_partition')
   wrong=dict(plan['small_import_bundle'],bytes=plan['small_import_bundle']['bytes']+1)
   checks.append(rejects(lambda:B.bound(bundle,wrong),'reject_bundle_byte_count'))
   wrong=dict(plan['small_import_bundle'],sha256='0'*64)
   checks.append(rejects(lambda:B.bound(bundle,wrong),'reject_bundle_hash'))
   source=root/'copy_source';source.write_text('correct')
   target=root/'copy_target';target.write_text('different')
   checks.append(rejects(lambda:B.copy_exact(source,target),'reject_existing_different_payload'))
   B.need(target.read_text()=='different','prior payload survives')
   old=sys.argv
   try:
    sys.argv=['restore_bootstrap.py','--artifact-directory',str(root),'--small-bundle',str(bundle)]
    checks.append(rejects(B.main,'reject_live_workspace_before_process'))
   finally:sys.argv=old
 result={'status':'PASS_RESTORATION_SOURCE_CONTROLS_ONLY','checks':checks,
  'files':{n:B.digest(HERE/n) for n in ['restore_bootstrap.py','restore_completed_increments.py','plan.json','completed_increments.json','small_imports_manifest.json','legacy_exports.json']},
  'subprocess_invocations':0,'Lean_invocations':0,'official_replays':0,'solver_calls':0,
  'hosted_bootstrap_executed':False,'full_runtime_zip_downloaded_here':False}
 B.write_json(HERE/'controls.json',result)
 print(json.dumps({'status':result['status'],'checks':len(checks),'source_sha256':result['files']['restore_bootstrap.py'],'increment_source_sha256':result['files']['restore_completed_increments.py']}))
if __name__=='__main__':main()
