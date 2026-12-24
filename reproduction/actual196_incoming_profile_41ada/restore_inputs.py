#!/usr/bin/env python3
"""Restore exact source/object inputs without compiling or replaying a project module."""
import gzip, json, os, shutil, stat, subprocess, sys, zipfile
from pathlib import Path
from common import ROOT, OWN, BASE, PACKAGE, need, plan, sha, raw_sha, safe, write_new, record, protected_snapshot
def checked_zip(path):
    z=zipfile.ZipFile(path); seen=set()
    for info in z.infolist():
        safe(info.filename.rstrip('/'))
        need(info.filename not in seen and not stat.S_ISLNK(info.external_attr>>16),'Unsafe ZIP member')
        seen.add(info.filename)
    need(z.testzip() is None,'Artifact CRC failure')
    return z
def main():
    value, dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','Hosted first attempt only')
    need(not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN'),'No artifact credential in runtime stage')
    need(not ROOT.exists(),'Fresh restored workspace required')
    raw=Path(os.environ['RUNNER_TEMP'])/'incoming_profile_raw_artifacts'
    download=json.loads((raw/'download_receipt.json').read_text())
    need(download['status']=='PASS_THREE_EXACT_ARTIFACT_ARCHIVES' and len(download['completed'])==3,'Completed exact downloads required')
    for row in value['artifacts']:
        p=raw/row['file_name']
        need(p.stat().st_size==row['bytes'] and sha(p)==row['sha256'],'Archive binding changed')
    runtime=Path(os.environ['RUNNER_TEMP'])/'incoming_profile_runtime'
    runtime_row=value['artifacts'][0]
    subprocess.run([sys.executable,'-E',str(PACKAGE/'restore_runtime_portable.py'),
                    '--artifact',str(raw/'runtime.zip'),'--artifact-sha256',runtime_row['sha256'],
                    '--destination',str(runtime)],check=True)
    ready=json.loads((runtime/'NATIVE_RUNTIME_READY.json').read_text())
    need(ready['status']=='READY_PINNED_TOOLS_ONLY' and
         ready['lean_sha256']==value['runtime']['lean_sha256'] and
         ready['checker_sha256']==value['runtime']['checker_sha256'] and
         ready['bundle_sha256']==value['runtime']['bundle_sha256'],'Runtime identity differs')
    ROOT.mkdir(parents=True)
    (ROOT/'toolchains').mkdir()
    (ROOT/'toolchains/lean-4.19.0-linux').symlink_to(runtime/'runtime/toolchain',target_is_directory=True)
    BASE.mkdir(parents=True)
    archives={name:checked_zip(raw/name) for name in ['prefix.zip','factoring.zip']}
    try:
        prefix=archives['prefix.zip'].read('common-import-recovery/factoring_prefix_bundle.json')
        report=archives['factoring.zip'].read('native-closure-factoring-verification.json')
        objects=archives['factoring.zip'].read('accepted-native-closure-factoring-objects/accepted_objects.json')
        need(raw_sha(prefix)==value['evidence']['prefix_bundle_sha256'],'Prefix evidence changed')
        need(raw_sha(report)==value['evidence']['factoring_report_sha256'],'Factoring primary report changed')
        need(raw_sha(objects)==value['evidence']['factoring_objects_sha256'],'Factoring object manifest changed')
        pjson=json.loads(prefix); fjson=json.loads(objects)
        need(len(pjson['modules'])==20 and len(fjson['modules'])==5,'Exact import partition')
        pm={r['module']:r for r in pjson['modules']};fm={r['module']:r for r in fjson['modules']}
        need(set(pm)|set(fm)=={r['module']for r in value['imports']} and not(set(pm)&set(fm)),'Exact25 imported modules')
        for row in value['imports']:
            source=PACKAGE/safe(row['source_file'])
            need(sha(source)==row['source_sha256'],'Imported source hash differs')
            if row['archive']=='prefix.zip':
                original=pm[row['module']]
                obj=next(r for r in original['files']if r['cache_path'].endswith('.olean'))
                need(original['source_sha256']==row['source_sha256'] and
                     obj['sha256']==row['object_sha256'] and
                     'common-import-recovery/'+obj['artifact_member']==row['object_member'],'Prefix source/object map differs')
            else:
                original=fm[row['module']]
                need(original['files']['source.lean']['sha256']==row['source_sha256'] and
                     original['files']['module.olean']['sha256']==row['object_sha256'] and
                     original['accepted_key']==row['accepted_key'],'Factoring accepted identity differs')
                need(archives['factoring.zip'].read(row['source_member'])==source.read_bytes(),'Factoring source bytes differ')
            data=archives[row['archive']].read(row['object_member'])
            need(len(data)==row['object_bytes'] and raw_sha(data)==row['object_sha256'],'Imported object bytes differ')
            stem=BASE/Path(*row['module'].split('.'))
            write_new(stem.with_suffix('.lean'),source.read_bytes())
            write_new(stem.with_suffix('.olean'),data)
        for name,data in [('prefix_bundle.json',prefix),('factoring_verification.json',report),('factoring_objects.json',objects)]:
            write_new(OWN/'evidence'/name,data)
    finally:
        for z in archives.values():z.close()
    for target in value['targets']:
        source=PACKAGE/safe(target['source_file'])
        need(sha(source)==target['source_sha256'],'New target source differs')
        write_new(BASE/Path(*target['module'].split('.')).with_suffix('.lean'),source.read_bytes())
    generic=value['targets'][0]
    data=gzip.decompress((PACKAGE/safe(generic['compiled_object']['file'])).read_bytes())
    need(len(data)==generic['compiled_object']['object_bytes'] and raw_sha(data)==generic['compiled_object']['object_sha256'],'Preserved generic object differs')
    write_new(BASE/Path(*generic['module'].split('.')).with_suffix('.olean'),data)
    for rel in value['history_files']:
        write_new(OWN/safe(rel), (PACKAGE/'history'/safe(rel)).read_bytes())
    c=json.loads((OWN/'compile_history/generic/attempt_0001/receipt.json').read_text())
    f=json.loads((OWN/'compile_history/finite_table/attempt_0001/receipt.json').read_text())
    need(c['status']=='COMPILER_SUCCESS' and c['returncode']==0 and
         c['source_sha256']==generic['source_sha256'] and
         c['object_sha256']==raw_sha(data),'Original generic compilation differs')
    need(sha(OWN/'compile_history/generic/attempt_0001/compiler.log')==c['compiler_log_sha256'],'Original compile log differs')
    need(f['returncode']==-9 and f['source_sha256']==value['targets'][1]['source_sha256'] and
         sha(OWN/'compile_history/finite_table/attempt_0001/compiler.log')==f['compiler_log_sha256'],'Original interrupted finite attempt differs')
    write_new(OWN/'compile_history/generic/attempt_0001/module.olean',data)
    write_new(OWN/'compile_new_module.py',(PACKAGE/'compile_new_module.py').read_bytes())
    current=protected_snapshot(value)
    record(OWN/'bootstrap_receipt.json',{'status':'PASS_EXACT25_IMPORTS_AND_PENDING_GENERIC_OBJECT',
        'protected_source_object_pairs':current,'generic_object_sha256':raw_sha(data),
        'runtime_ready':ready,'runtime_ready_sha256':sha(runtime/'NATIVE_RUNTIME_READY.json'),
        'old_project_compiles':0,'old_official_replays':0,'ledger_writes':0})
    print('PASS_EXACT25_IMPORTS_AND_PENDING_GENERIC_OBJECT')
if __name__=='__main__':main()
