#!/usr/bin/env python3
"""Restore pinned existing bytes on a fresh hosted runner; never compile or replay."""
import argparse, hashlib, json, os, shutil, stat, tarfile, urllib.parse, urllib.request, zipfile
from pathlib import Path
import host_runner as host

RUNTIME_PARENT=Path('/workspace/scratch/ffba608bf883/native_runtime')
RUNTIME=RUNTIME_PARENT/'runtime'
CHECKPOINTS = frozenset(['23c40522c67ab9f4482f0f2bebc7e962826c821a', '306c506952ec725fb602e5ad6b60474ebdda285f', '846c34444dbb2de1ee763d3ffa552682e810fc83'])
CP='research/checkpoints/serotine24-same-tail-20261224/'
REPO='taco-jpg/p196-algorithm'

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        host.need(urllib.parse.urlsplit(newurl).scheme=='https','Non-HTTPS artifact redirect')
        out=super().redirect_request(req,fp,code,msg,headers,newurl)
        if urllib.parse.urlsplit(req.full_url).netloc!=urllib.parse.urlsplit(newurl).netloc:
            out.remove_header('Authorization')
        return out

def download_artifact(item,cache):
    artifact_id=int(item['id']); target=cache/(str(artifact_id)+'.zip')
    if target.exists():
        host.need(target.stat().st_size==item['size_in_bytes'] and host.sha(target)==item['digest'].removeprefix('sha256:'),'Cached artifact differs')
        return target
    request=urllib.request.Request('https://api.github.com/repos/'+REPO+'/actions/artifacts/'+str(artifact_id)+'/zip',
              headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json',
                       'X-GitHub-Api-Version':'2022-11-28','User-Agent':'p196-frozen-v2-restorer'})
    temporary=target.with_suffix('.partial')
    opener=urllib.request.build_opener(SafeRedirect())
    with opener.open(request,timeout=120) as response,temporary.open('xb') as output:
        shutil.copyfileobj(response,output,1024*1024)
    host.need(temporary.stat().st_size==item['size_in_bytes'] and host.sha(temporary)==item['digest'].removeprefix('sha256:'),'Downloaded artifact differs')
    temporary.rename(target); return target

def member(archive,name):
    with zipfile.ZipFile(archive) as z:
        matches=[i for i in z.infolist() if i.filename==name]
        host.need(len(matches)==1 and not matches[0].is_dir(),'ZIP member missing or duplicated: '+name)
        host.need(not stat.S_ISLNK(matches[0].external_attr>>16),'ZIP member is a symlink')
        return z.read(matches[0])

def restore_runtime(archive,inventory,cache):
    info=inventory['runtime']; tarpath=cache/'runtime.tar.gz'
    with zipfile.ZipFile(archive) as z:
        names=[i.filename for i in z.infolist()]
        host.need(names.count(info['outer_zip_member'])==1 and names.count(info['outer_zip_manifest_member'])==1,'Runtime ZIP layout differs')
        manifest=z.read(info['outer_zip_manifest_member'])
        host.need(hashlib.sha256(manifest).hexdigest()==info['manifest_sha256'],'Runtime manifest differs')
        with z.open(info['outer_zip_member']) as src,tarpath.open('xb') as dst:
            shutil.copyfileobj(src,dst,1024*1024)
    host.need(tarpath.stat().st_size==info['tar_bytes'] and host.sha(tarpath)==info['tar_sha256'],'Runtime tar differs')
    expected_links={x['path']:x['target'] for x in info['symlinks']}; links=[]
    counts={'directories':0,'regular_files':0,'symlinks':0}; total=0; seen=set()
    with tarfile.open(tarpath,'r:gz') as tar:
        for item in tar:
            rel=Path(item.name)
            host.need(not rel.is_absolute() and '..' not in rel.parts and rel.parts[0]=='runtime','Unsafe runtime path')
            host.need(item.name not in seen,'Duplicate runtime tar member'); seen.add(item.name)
            destination=RUNTIME_PARENT/rel
            if item.isdir():
                counts['directories']+=1; destination.mkdir(parents=True,exist_ok=True)
            elif item.isfile():
                counts['regular_files']+=1; total+=item.size; destination.parent.mkdir(parents=True,exist_ok=True)
                with tar.extractfile(item) as src,destination.open('xb') as dst:
                    shutil.copyfileobj(src,dst,1024*1024)
                destination.chmod(item.mode&0o777)
            elif item.issym():
                counts['symlinks']+=1
                host.need(expected_links.get(item.name)==item.linkname,'Runtime symlink differs')
                host.need((destination.parent/item.linkname).resolve().is_relative_to(RUNTIME),'Runtime symlink escapes')
                links.append((destination,item.linkname))
            else:
                raise RuntimeError('Unsupported runtime tar member')
    host.need(counts==info['tar_member_counts'] and total==info['tar_uncompressed_file_bytes'],'Runtime inventory differs')
    host.need(len(links)==len(expected_links),'Runtime symlink inventory differs')
    for destination,target in links:
        destination.parent.mkdir(parents=True,exist_ok=True); destination.symlink_to(target)
    for key in ['lean','checker']:
        binary=RUNTIME_PARENT/info[key]['tar_member']
        host.need(host.sha(binary)==info[key]['sha256'] and binary.stat().st_size==info[key]['bytes'],'Pinned runtime binary differs')
    export=RUNTIME_PARENT/'export_evidence'; export.mkdir()
    (export/'runtime_manifest.json').write_bytes(manifest)
    return {'counts':counts,'regular_file_bytes':total,'outer_sha256':host.sha(archive),
            'tar_sha256':host.sha(tarpath),'manifest_sha256':hashlib.sha256(manifest).hexdigest(),
            'proof_executables_launched':0}

def restore_file(row,archives,workspace):
    locator=row['locator']; destination=Path(row['destination'])
    host.need(destination.is_absolute() and destination.is_relative_to(host.ROOT),'Restore destination outside exact root')
    host.need(locator['repository']==REPO,'Foreign repository locator')
    if locator['provider']=='github_actions_artifact':
        archive=archives[int(locator['artifact_id'])]
        chain=locator['archive_member_chain']; host.need(len(chain)==1,'Unexpected artifact member chain')
        data=member(archive,chain[0])
    else:
        host.need(locator['provider']=='github_repository' and locator['commit'] in CHECKPOINTS,'Unpinned repository locator')
        relative=Path(locator['path'])
        host.need(not relative.is_absolute() and '..' not in relative.parts and str(relative).startswith(CP),'Unexpected checkpoint path')
        source=workspace/relative; host.need(source.is_file() and not source.is_symlink(),'Checkpoint source not regular')
        chain=locator['archive_member_chain']; host.need(len(chain)<=1,'Unexpected repository member chain')
        if chain:
            expected_archive=locator.get('archive_sha256','8456a4ea1d25188486bf78c7edf996099586d6c64074fe6c2b3d8e8cfdda6db3')
            host.need(expected_archive in {'8456a4ea1d25188486bf78c7edf996099586d6c64074fe6c2b3d8e8cfdda6db3','5b976148778194278ca99226bee44ceac9cc34016817b7704fb2bd1841d4da0c'},'Unreviewed repository archive')
            host.need(host.sha(source)==expected_archive,'Pinned repository archive differs')
            data=member(source,chain[0])
        else:
            data=source.read_bytes()
    host.need(len(data)==row['expected_bytes'] and hashlib.sha256(data).hexdigest()==row['expected_sha256'],'Input bytes differ: '+str(destination))
    destination.parent.mkdir(parents=True,exist_ok=True)
    with destination.open('xb') as f:
        f.write(data)
    return {'path':str(destination),'sha256':row['expected_sha256'],'bytes':len(data)}


def main():
    p=argparse.ArgumentParser(); p.add_argument('--manifest',type=Path,required=True); p.add_argument('--authorization',type=Path,required=True)
    args=p.parse_args(); packet=args.manifest.resolve().parent
    host.check_manifest(args.manifest); host.authorization(args.authorization,args.manifest)
    host.need(not host.ROOT.exists() and not RUNTIME_PARENT.exists(),'Fresh hosted roots required; refusing shared/existing paths')
    host.need(os.environ.get('RUNNER_OS')=='Linux' and os.uname().machine=='x86_64','Unexpected runner architecture')
    workspace=Path(os.environ['GITHUB_WORKSPACE']).resolve(); inventory=host.read(packet/'artifact_inventory.json')
    locators=host.read(packet/'input_byte_locators.json'); extra=host.read(packet/'checkpoint_restore_map.json')
    rows=locators['required_overlay_files']+extra['files']
    host.need(len(locators['required_overlay_files'])==312 and locators['pair_count']==156,'Import locator count differs')
    unique={}
    for row in rows:
        dest=row['destination']
        if dest in unique:
            host.need(unique[dest]['expected_sha256']==row['expected_sha256'],'Conflicting restore destination')
        else:
            unique[dest]=row
    host.need(len(extra['files'])==262 and len(unique)==574,'Repair restore inventory differs')
    host.need(set(extra['allowed_repository_commits']).issubset(CHECKPOINTS),'Restore-map commit set differs')
    host.need(not any(Path(dest).name in {'EightBulkWidthTwoPhysicalReturnExclusion.lean','EightBulkForcedPrefixInletMismatch.lean','EightBulkThirdCoefficientMismatch.lean'} for dest in unique),'Unrelated new consumer included')
    cache=Path(os.environ['RUNNER_TEMP'])/'p196-r24-existing-artifacts'; cache.mkdir(exist_ok=False)
    providers=inventory['providers']; archives={}
    for key in ['runtime_artifact','e8_artifact','suffix_artifact']:
        item=providers[key]; archives[int(item['id'])]=download_artifact(item,cache)
    runtime=restore_runtime(archives[int(providers['runtime_artifact']['id'])],inventory,cache)
    restored=[restore_file(row,archives,workspace) for _,row in sorted(unique.items())]
    host.need(host.sha(host.GATE)==host.CONTROLLER_SHA,'Reviewed repair controller changed during restoration')
    gate=host.load_gate(); plan,config,inputs,specs=host.prepared(gate)
    host.need(not gate.state_check(config,inputs),'A new-module stage was improperly preaccepted')
    host.need(not Path(config['target']['object']).exists(),'New-module object already exists')
    host.save(packet/'restore_receipt.json',{'schema':'p196-isolated-hosted-successor-six-restore-v1','status':'RESTORED_AND_SOURCE_PREFLIGHT_PASS',
              'module':host.MODULE,'source_sha256':host.SOURCE_SHA,'controller_sha256':host.CONTROLLER_SHA,
              'input_pair_count':156,'runtime':runtime,'restored_files':restored,'input_snapshot_sha256':gate.json_sha(inputs),
              'native_processes_launched':0,'new_module_proof_credit':0,'accepted_proofs_rebuilt':0,'accepted_proofs_replayed':0,
              'github_sha':os.environ['GITHUB_SHA'],'github_run_id':os.environ['GITHUB_RUN_ID']})
    print(json.dumps({'status':'RESTORED_AND_SOURCE_PREFLIGHT_PASS','files':len(restored),'native_processes_launched':0}),flush=True)


if __name__=='__main__':
    main()
