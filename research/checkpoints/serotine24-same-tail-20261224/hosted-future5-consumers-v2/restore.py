#!/usr/bin/env python3
"""Restore exact existing bytes on one fresh hosted runner; no compilation or replay."""
import argparse,hashlib,json,os,shutil,stat,tarfile,urllib.parse,urllib.request,zipfile
from pathlib import Path
import physical_runner as host
import forced_runner as forced
RUNTIME_PARENT=Path('/workspace/scratch/ffba608bf883/native_runtime')
RUNTIME=RUNTIME_PARENT/'runtime'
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


# New binding functions only; runtime download/extraction helpers are unchanged.
BASE = host.ROOT / 'evidence/future5_controls_v2'
ACCEPTED = host.ROOT / 'evidence/depth2_run_51668827495'

def pinned_carrier(key, inventory, workspace):
    carrier = inventory['repository_carriers'][key]
    rel = Path(carrier['path'])
    host.need(not rel.is_absolute() and '..' not in rel.parts and str(rel).startswith(CP), 'Unsafe carrier path')
    host.need(carrier['repository'] == REPO and len(carrier['commit']) == 40, 'Carrier provenance differs')
    p = workspace / rel
    host.need(p.is_file() and not p.is_symlink() and p.stat().st_size == carrier['bytes'] and
              host.sha(p) == carrier['sha256'], 'Exact repository carrier differs: ' + key)
    return p


def safe_members(archive):
    with zipfile.ZipFile(archive) as z:
        seen = set()
        for item in z.infolist():
            rel = Path(item.filename)
            host.need(not rel.is_absolute() and '..' not in rel.parts and '\\' not in item.filename and
                      str(rel) == item.filename.rstrip('/'), 'Unsafe ZIP member')
            host.need(item.filename not in seen, 'Duplicate ZIP member')
            seen.add(item.filename)
            mode = (item.external_attr >> 16) & 0xffff
            host.need(not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in [0,stat.S_IFREG,stat.S_IFDIR],
                      'Nonregular ZIP member')
            if not item.is_dir():
                yield item.filename, z.read(item)


def write_exact(destination, data, expected_sha, expected_bytes, restored):
    destination = Path(destination)
    host.need(destination.is_absolute() and '..' not in destination.parts and destination.is_relative_to(host.ROOT),
              'Destination outside the exact owned root')
    host.need(len(data) == expected_bytes and hashlib.sha256(data).hexdigest() == expected_sha,
              'Restored bytes differ: ' + str(destination))
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open('xb') as f:
        f.write(data)
    restored.append({'path': str(destination), 'sha256': expected_sha, 'bytes': len(data)})


def restore_controls(archive, inventory, restored):
    expected = {x['path']:x for x in inventory['control_files']}
    found = set()
    for name, data in safe_members(archive):
        host.need(name in expected, 'Unexpected small-control file')
        item = expected[name]
        write_exact(BASE/name, data, item['sha256'], item['bytes'], restored)
        found.add(name)
    host.need(found == set(expected) and len(found) == 35, 'Small-control inventory differs')


def restore_certificate(archive, inventory, restored):
    expected = {x['path']:x for x in inventory['certificate_carrier_members']}
    found = set()
    for name, data in safe_members(archive):
        host.need(name in expected, 'Unexpected prior-acceptance carrier member')
        item = expected[name]
        write_exact(ACCEPTED/name, data, item['sha256'], item['bytes'], restored)
        found.add(name)
    host.need(found == set(expected) and len(found) == 15, 'Prior-acceptance carrier inventory differs')
    raw = ACCEPTED/'original-final.zip'
    records = {}
    for name,data in safe_members(raw):
        digest = hashlib.sha256(data).hexdigest()
        write_exact(ACCEPTED/'snapshot'/name,data,digest,len(data),restored)
        records[name] = {'sha256':digest,'bytes':len(data)}
    manifest_path = ACCEPTED/'snapshot/artifact_manifest.json'
    host.need(host.sha(manifest_path) == inventory['certificate_artifact_manifest_sha256'],
              'Prior actual artifact manifest differs')
    manifest = host.read(manifest_path)
    host.need(len(manifest['files']) == 242 and set(records) ==
              {'artifact_manifest.json'} | {x['snapshot'] for x in manifest['files']},
              'Prior actual artifact coverage differs')
    for item in manifest['files']:
        host.need(records[item['snapshot']] == {k:item[k] for k in ['sha256','bytes']},
                  'Prior actual artifact member differs')


def restore_input(row, archives, carriers, restored):
    locator = row['locator']
    host.need(locator['repository'] == REPO, 'Foreign input locator')
    if locator['provider'] == 'github_actions_artifact':
        host.need(locator['artifact_id'] == 17787307302, 'Unexpected accepted library artifact')
        archive = archives[locator['artifact_id']]
    else:
        host.need(locator['provider'] == 'github_repository' and locator['carrier_key'] in
                  ['additional13','accepted_width2'], 'Unexpected accepted repository library carrier')
        archive = carriers[locator['carrier_key']]
    chain = locator['archive_member_chain']
    host.need(len(chain) == 1, 'Expected one exact accepted member')
    data = member(archive,chain[0])
    write_exact(row['destination'],data,row['expected_sha256'],row['expected_bytes'],restored)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--packet', type=Path, required=True)
    a = p.parse_args()
    packet = a.packet.resolve()
    for runner,key in [(host,'physical'),(forced,'forced')]:
        runner.check_manifest(packet/(key+'_manifest.json'))
        runner.authorization(packet/(key+'_activation.json'),packet/(key+'_manifest.json'))
    host.need(not host.ROOT.exists() and not RUNTIME_PARENT.exists(),
              'Fresh hosted roots required; refusing an existing or shared root')
    host.need(os.environ.get('RUNNER_OS') == 'Linux' and os.uname().machine == 'x86_64',
              'Unexpected runner architecture')
    workspace = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    inventory = host.read(packet/'artifact_inventory.json')
    locators = host.read(packet/'input_byte_locators.json')
    host.need(locators['pair_count_per_capsule'] == 113 and len(locators['files']) == 452,
              'Expected two independent regular-file overlays of113 accepted pairs')
    destinations = [r['destination'] for r in locators['files']]
    host.need(len(set(destinations)) == 452, 'Repeated overlay destination')
    for runner in [host,forced]:
        host.need(str(runner.OUT/'overlay'/runner.TARGET.with_suffix('.olean')) not in destinations,
                  'An uncompiled consumer object was included in restoration')
    cache = Path(os.environ['RUNNER_TEMP'])/'p196-r24-future5-existing-artifacts'
    cache.mkdir(exist_ok=False)
    providers = inventory['providers']
    host.need(set(providers) == {'runtime_artifact','e8_artifact'}, 'Unexpected artifact providers')
    archives = {}
    for key in ['runtime_artifact','e8_artifact']:
        item = providers[key]
        archives[int(item['id'])] = download_artifact(item,cache)
    runtime = restore_runtime(archives[int(providers['runtime_artifact']['id'])],inventory,cache)
    carriers = {key:pinned_carrier(key,inventory,workspace) for key in inventory['repository_carriers']}
    host.need(set(carriers) == {'controls','additional13','accepted_width2'}, 'Unexpected repository carriers')
    restored = []
    restore_controls(carriers['controls'],inventory,restored)
    restore_certificate(carriers['accepted_width2'],inventory,restored)
    for row in sorted(locators['files'],key=lambda r:r['destination']):
        restore_input(row,archives,carriers,restored)
    for runner in [host,forced]:
        manifest = host.read(runner.OUT/'input_manifest.json')
        target = manifest['target']
        data = Path(target['source']).read_bytes()
        write_exact(target['compile_source'],data,runner.SOURCE_SHA,len(data),restored)
    plans = []
    for runner in [host,forced]:
        gate = runner.load_gate()
        plan,config,inputs,specs = runner.prepared(gate)
        host.need(not gate.state_check(config,inputs), 'A new consumer stage was improperly preaccepted')
        host.need(not Path(config['target']['object']).exists(), 'New consumer object already exists')
        plans.append({'module':runner.MODULE,'source_sha256':runner.SOURCE_SHA,
                      'controller_sha256':runner.CONTROLLER_SHA,'input_pair_count':113,
                      'input_snapshot_sha256':gate.json_sha(inputs),'stage_count':len(specs),
                      'imported_endpoint_count':len(config['target']['endpoints'])})
    host.save(packet/'restore_receipt.json',{
        'schema':'p196-future5-hosted-restore-v2','status':'RESTORED_AND_BOTH_SOURCE_PREFLIGHTS_PASS',
        'runtime':runtime,'restored_files':restored,'capsules':plans,
        'native_processes_launched':0,'accepted_proofs_rebuilt':0,'accepted_proofs_replayed':0,
        'new_consumer_proof_credit':0,'github_sha':os.environ['GITHUB_SHA'],
        'github_run_id':os.environ['GITHUB_RUN_ID']})
    print(json.dumps({'status':'RESTORED_AND_BOTH_SOURCE_PREFLIGHTS_PASS',
                      'restored_files':len(restored),'native_processes_launched':0}),flush=True)


if __name__ == '__main__':
    main()

