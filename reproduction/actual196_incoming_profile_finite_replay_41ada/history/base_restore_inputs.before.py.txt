#!/usr/bin/env python3
"""Restore27 accepted source/object pairs and one new quotient source without a proof run."""
import json, os, stat, subprocess, sys, zipfile
from pathlib import Path
from common import ROOT, OWN, BASE, PACKAGE, need, plan, sha, raw_sha, safe, write_new, record, protected_snapshot
def checked_zip(path):
    z=zipfile.ZipFile(path);seen=set()
    for info in z.infolist():
        safe(info.filename.rstrip('/'))
        need(info.filename not in seen and not stat.S_ISLNK(info.external_attr>>16),'Unsafe ZIP member')
        seen.add(info.filename)
    need(z.testzip() is None,'Artifact CRC failure')
    return z
def main():
    value,dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','Hosted first attempt only')
    need(not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN'),'No artifact credential in restore stage')
    need(not ROOT.exists(),'Fresh proof workspace required')
    raw=Path(os.environ['RUNNER_TEMP'])/'incoming_quotient_raw_artifacts'
    download=json.loads((raw/'download_receipt.json').read_text())
    need(download['status']=='PASS_FOUR_EXACT_ARTIFACT_ARCHIVES' and len(download['completed'])==4,'Exact completed downloads')
    for r in value['artifacts']:
        p=raw/r['file_name']
        need(p.stat().st_size==r['bytes'] and sha(p)==r['sha256'],'Archive differs')
    runtime=Path(os.environ['RUNNER_TEMP'])/'incoming_quotient_runtime'
    subprocess.run([sys.executable,'-E',str(PACKAGE/'restore_runtime_portable.py'),
        '--artifact',str(raw/'runtime.zip'),'--artifact-sha256',value['artifacts'][0]['sha256'],
        '--destination',str(runtime)],check=True)
    ready=json.loads((runtime/'NATIVE_RUNTIME_READY.json').read_text())
    need(ready['status']=='READY_PINNED_TOOLS_ONLY' and ready['lean_sha256']==value['runtime']['lean_sha256'] and
         ready['checker_sha256']==value['runtime']['checker_sha256'] and ready['bundle_sha256']==value['runtime']['bundle_sha256'],'Runtime binding')
    ROOT.mkdir(parents=True);(ROOT/'toolchains').mkdir()
    (ROOT/'toolchains/lean-4.19.0-linux').symlink_to(runtime/'runtime/toolchain',target_is_directory=True)
    BASE.mkdir(parents=True)
    archives={n:checked_zip(raw/n) for n in ['prefix.zip','factoring.zip','profile.zip']}
    try:
        prefix=archives['prefix.zip'].read('common-import-recovery/factoring_prefix_bundle.json')
        factor_report=archives['factoring.zip'].read('native-closure-factoring-verification.json')
        factor_objects=archives['factoring.zip'].read('accepted-native-closure-factoring-objects/accepted_objects.json')
        profile_report=archives['profile.zip'].read('two_module_verification.json')
        for name,data in [('prefix_bundle',prefix),('factoring_report',factor_report),('factoring_objects',factor_objects),('profile_report',profile_report)]:
            need(raw_sha(data)==value['evidence'][name+'_sha256'],'Accepted evidence differs: '+name)
        pm={r['module']:r for r in json.loads(prefix)['modules']}
        fm={r['module']:r for r in json.loads(factor_objects)['modules']}
        accepted=json.loads(profile_report)
        need(accepted['status']=='PASS_TWO_NEW_MODULES_NINE_ENDPOINTS' and
             accepted['official_replays']==2 and accepted['audit_endpoints']==9 and
             accepted['old_dependency_compiles']==accepted['old_official_replays']==accepted['ledger_writes']==0,
             'Completed profile2 acceptance')
        qm={r['module']:r for r in accepted['targets']}
        stages={accepted[k]['module']:accepted[k]for k in ['generic_stage','finite_stage']}
        need(len(pm)==20 and len(fm)==5 and len(qm)==2 and
             not(set(pm)&set(fm) or set(pm)&set(qm) or set(fm)&set(qm)) and
             set(pm)|set(fm)|set(qm)=={r['module']for r in value['imports']},'Exact27 accepted imports')
        for row in value['imports']:
            source=PACKAGE/safe(row['source_file'])
            need(sha(source)==row['source_sha256'],'Imported source differs')
            if row['archive']=='prefix.zip':
                original=pm[row['module']]
                obj=next(r for r in original['files']if r['cache_path'].endswith('.olean'))
                need(original['source_sha256']==row['source_sha256'] and obj['sha256']==row['object_sha256'] and
                     'common-import-recovery/'+obj['artifact_member']==row['object_member'],'Prefix identity')
            elif row['archive']=='factoring.zip':
                original=fm[row['module']]
                need(original['files']['source.lean']['sha256']==row['source_sha256'] and
                     original['files']['module.olean']['sha256']==row['object_sha256'] and
                     original['accepted_key']==row['accepted_key'],'Factoring identity')
                need(archives['factoring.zip'].read(row['source_member'])==source.read_bytes(),'Factoring source bytes')
            else:
                need(row['archive']=='profile.zip' and row['module']in qm,'Unexpected archive/module')
                root=row['export_directory'];a=archives['profile.zip']
                gate=json.loads(a.read(root+'/module_gate.json'))
                official_raw=a.read(root+'/official/receipt.json');official=json.loads(official_raw)
                stage=stages[row['module']]
                need(qm[row['module']]['source_sha256']==row['source_sha256'] and
                     stage['status']=='PASS_NEW_OWNED_STAGE' and stage['source_sha256']==row['source_sha256'] and
                     stage['object_sha256']==row['object_sha256'] and
                     gate['status']=='PASS_NEW_MODULE_OFFICIAL_REPLAY_AND_AXIOM_AUDIT' and
                     gate['source_sha256']==row['source_sha256'] and gate['object_sha256']==row['object_sha256'] and
                     gate['official_receipt_sha256']==stage['official_receipt_sha256']==raw_sha(official_raw),
                     'Accepted profile source/object/receipt')
                need(official['status']=='PASS' and official['before']==official['after'] and
                     official['module']==row['module'] and official['endpoints']==qm[row['module']]['endpoints'] and
                     len(official['steps'])==2 and all(s['returncode']==0 for s in official['steps']),'Accepted profile complete gate')
                for s in official['steps']:
                    need(raw_sha(a.read(root+'/official/'+s['stage']+'.log'))==s['log_sha256'],'Accepted profile log binding')
                need(a.read(row['source_member'])==source.read_bytes(),'Profile source bytes')
            objdata=archives[row['archive']].read(row['object_member'])
            need(len(objdata)==row['object_bytes'] and raw_sha(objdata)==row['object_sha256'],'Imported object bytes')
            stem=BASE/Path(*row['module'].split('.'))
            write_new(stem.with_suffix('.lean'),source.read_bytes())
            write_new(stem.with_suffix('.olean'),objdata)
        for name,data in [('prefix_bundle.json',prefix),('factoring_verification.json',factor_report),
                          ('factoring_objects.json',factor_objects),('profile_verification.json',profile_report)]:
            write_new(OWN/'quotient_evidence'/name,data)
    finally:
        for z in archives.values():z.close()
    target=value['targets'][0]
    write_new(BASE/Path(*target['module'].split('.')).with_suffix('.lean'),
              (PACKAGE/safe(target['source_file'])).read_bytes())
    write_new(OWN/'compile_quotient_module.py',(PACKAGE/'compile_quotient_module.py').read_bytes())
    write_new(OWN/'quotient_evidence/local_interruption.json',(PACKAGE/'history/local_interruption.json').read_bytes())
    record(OWN/'quotient_bootstrap_receipt.json',{'status':'PASS_EXACT27_ACCEPTED_IMPORTS',
        'protected_source_object_pairs':protected_snapshot(value),'runtime_ready':ready,
        'runtime_ready_sha256':sha(runtime/'NATIVE_RUNTIME_READY.json'),
        'old_project_compiles':0,'old_official_replays':0,'ledger_writes':0})
    print('PASS_EXACT27_ACCEPTED_IMPORTS')
if __name__=='__main__':main()
