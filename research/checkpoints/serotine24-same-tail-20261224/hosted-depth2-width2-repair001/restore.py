#!/usr/bin/env python3
"""Restore pinned existing bytes on a fresh hosted runner; never compile or replay."""
import argparse, hashlib, json, os, shutil, stat, tarfile, urllib.parse, urllib.request, zipfile
from pathlib import Path
import host_runner as host

RUNTIME_PARENT=Path('/workspace/scratch/ffba608bf883/native_runtime')
RUNTIME=RUNTIME_PARENT/'runtime'
CHECKPOINT='10f4d40bfbb7ec293248883ee51f7178d0838ac4'
CP='research/checkpoints/serotine24-same-tail-20261224/'
REPO='taco-jpg/p196-algorithm'
REPAIR_CARRIER_PATH='research/checkpoints/serotine24-same-tail-20261224/research/depth2_reviewed_repair_gate/reviewed_controller_source.zip'
REPAIR_CARRIER_SHA='deb8225a182bde92d1674a63a69b09224fae2a5f2dc2c02ec1de4bc569e8a074'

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

def restore_file(row,archives,workspace,inventory):
    locator=row['locator']; destination=Path(row['destination'])
    host.need(destination.is_absolute() and '..' not in destination.parts and destination.is_relative_to(host.ROOT),
              'Restore destination outside exact owned root')
    host.need(locator['repository']==REPO,'Foreign repository locator')
    chain=locator['archive_member_chain']; host.need(len(chain)==1,'Expected one exact archive member')
    if locator['provider']=='github_actions_artifact':
        host.need(int(locator['artifact_id'])==17787307302,'Unexpected accepted-input artifact')
        data=member(archives[int(locator['artifact_id'])],chain[0])
    else:
        host.need(locator['provider']=='github_repository','Unsupported byte provider')
        carriers={item['path']:item for item in inventory['repository_carriers']}
        host.need(locator['path'] in carriers,'Unpinned repository carrier')
        carrier=carriers[locator['path']]
        repair=inventory['repair_carrier']
        host.need(repair['path']==REPAIR_CARRIER_PATH and repair['sha256']==REPAIR_CARRIER_SHA,
                  'Repair carrier identity differs')
        commit=repair['commit']
        host.need(isinstance(commit,str) and len(commit)==40 and all(c in '0123456789abcdef' for c in commit),
                  'Repair carrier publication is unresolved')
        host.need(locator['commit']==carrier['commit'] and locator['commit'] in
                  [CHECKPOINT,'361fdff2f1eed499384c2c637e2be07d4c48c7e6',commit],'Repository carrier commit differs')
        relative=Path(locator['path'])
        host.need(not relative.is_absolute() and '..' not in relative.parts and str(relative).startswith(CP),
                  'Unsafe checkpoint carrier path')
        source=workspace/relative
        host.need(source.is_file() and not source.is_symlink() and source.stat().st_size==carrier['bytes'] and
                  host.sha(source)==carrier['sha256'],'Exact existing checkpoint carrier differs')
        data=member(source,chain[0])
    host.need(len(data)==row['expected_bytes'] and hashlib.sha256(data).hexdigest()==row['expected_sha256'],
              'Restored bytes differ: '+str(destination))
    destination.parent.mkdir(parents=True,exist_ok=True)
    with destination.open('xb') as f:
        f.write(data)
    return {'path':str(destination),'sha256':row['expected_sha256'],'bytes':len(data)}

def main():
    p=argparse.ArgumentParser(); p.add_argument('--manifest',type=Path,required=True); p.add_argument('--authorization',type=Path,required=True)
    args=p.parse_args(); packet=args.manifest.resolve().parent
    host.check_manifest(args.manifest); host.authorization(args.authorization,args.manifest)
    host.need(not host.ROOT.exists() and not RUNTIME_PARENT.exists(),
              'Fresh hosted roots required; refusing shared or existing paths')
    host.need(os.environ.get('RUNNER_OS')=='Linux' and os.uname().machine=='x86_64','Unexpected runner architecture')
    workspace=Path(os.environ['GITHUB_WORKSPACE']).resolve()
    inventory=host.read(packet/'artifact_inventory.json')
    locators=host.read(packet/'input_byte_locators.json'); extra=host.read(packet/'checkpoint_restore_map.json')
    rows=locators['required_overlay_files']+extra['files']
    host.need(len(locators['required_overlay_files'])==206 and locators['pair_count']==103,
              'Expected exactly103 accepted pairs')
    unique={}
    for row in rows:
        dest=row['destination']
        host.need(dest not in unique,'Duplicate restore destination')
        unique[dest]=row
    host.need(len(unique)==270,'Exact restore-file count differs')
    host.need(not any('EightBulkWidthTwoPhysicalReturnExclusion' in dest or
                     'EightBulkCompleteWidthContinuationV2.lean' in dest for dest in unique),
              'Excluded physical consumer or V2 source included')
    host.need(str(host.OUT/'overlay'/host.TARGET.with_suffix('.olean')) not in unique,
              'Uncompiled new target object must not be restored')
    cache=Path(os.environ['RUNNER_TEMP'])/'p196-r24-depth2-existing-artifacts'; cache.mkdir(exist_ok=False)
    providers=inventory['providers']; archives={}
    host.need(set(providers)=={'runtime_artifact','e8_artifact'},'Unexpected artifact provider')
    for key in ['runtime_artifact','e8_artifact']:
        item=providers[key]; archives[int(item['id'])]=download_artifact(item,cache)
    runtime=restore_runtime(archives[int(providers['runtime_artifact']['id'])],inventory,cache)
    restored=[restore_file(row,archives,workspace,inventory) for _,row in sorted(unique.items())]
    host.need(host.sha(host.GATE)==host.CONTROLLER_SHA,'Frozen depth2 controller changed during restoration')
    gate=host.load_gate(); plan,config,inputs,specs=host.prepared(gate)
    host.need(not gate.state_check(config,inputs),'A new-module stage was improperly preaccepted')
    host.need(not Path(config['target']['object']).exists(),'New target object already exists')
    host.save(packet/'restore_receipt.json',{'schema':'p196-isolated-hosted-depth2-restore-v1',
              'status':'RESTORED_AND_SOURCE_PREFLIGHT_PASS','module':host.MODULE,
              'source_sha256':host.SOURCE_SHA,'controller_sha256':host.CONTROLLER_SHA,
              'input_pair_count':103,'runtime':runtime,'restored_files':restored,
              'input_snapshot_sha256':gate.json_sha(inputs),'native_processes_launched':0,
              'new_module_proof_credit':0,'accepted_proofs_rebuilt':0,'accepted_proofs_replayed':0,
              'github_sha':os.environ['GITHUB_SHA'],'github_run_id':os.environ['GITHUB_RUN_ID']})
    print(json.dumps({'status':'RESTORED_AND_SOURCE_PREFLIGHT_PASS','files':len(restored),
                      'native_processes_launched':0}),flush=True)

if __name__=='__main__':
    main()
