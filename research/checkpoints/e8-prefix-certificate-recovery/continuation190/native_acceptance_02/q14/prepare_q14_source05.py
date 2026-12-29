#!/usr/bin/env python3
"""Prepare exact Q14 source05 and a unified accepted105 import root."""
from pathlib import Path
import hashlib, json, os, re, subprocess

ROOT = Path('/tmp/p196-root190-q14')
SHARED = Path('/tmp/p196-root190-native')
REPO = '/workspace/scratch/b18db2e8ff6b/repo'
COMMIT = 'acd18cc91edc9e09fc7e7cd4e05042ffa2de23c8'
TARGET = 'P196.NeutralNineCap.EightBulkFourteenSeventhBoundary'
SIXTH = 'P196.NeutralNineCap.EightBulkPhaseNineSixthProfile'
SOURCE_PIN = {'git_blob':'8b69201001fd2bb55cdd633438b24e0f8587c3ad','sha256':'54cb63e3c80d29ee9eab680dfe20035178d7fd3ee4e9abe37e6a0c2ac0bb24a1','bytes':48343}
REQUIRED_PIN = {'git_blob':'e83a6ba311e657c931d2c2505651bec0b5b99144','sha256':'9b0ce0446fc779cd182e57803767724c1d6ad1b48f9f41f63b6628a82f89059a','bytes':160955}
ENV = os.environ.copy()
ENV['GIT_OBJECT_DIRECTORY'] = str(ROOT / 'git-objects')
ENV['GIT_ALTERNATE_OBJECT_DIRECTORIES'] = str(SHARED / 'git-objects') + ':' + REPO + '/.git/objects'

def pin(data):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}

def git(*args):
    return subprocess.run(['git','-C',REPO,*args],env=ENV,check=True,capture_output=True,timeout=55).stdout

def save(path, value):
    data=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
    tmp=path.with_suffix(path.suffix+'.tmp');tmp.write_bytes(data);tmp.replace(path)
    return pin(data)

def install(path, data, expected):
    assert pin(data)==expected, (str(path),'identity mismatch')
    if path.exists():
        assert path.read_bytes()==data, (str(path),'existing bytes differ')
    else:
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as stream: stream.write(data)
    assert pin(path.read_bytes())==expected
    path.chmod(0o444)

def main():
    required_raw=(ROOT/'REQUIRED105.json').read_bytes()
    assert pin(required_raw)==REQUIRED_PIN
    required=json.loads(required_raw);records=required['records'];assert len(records)==105
    selection_raw=(SHARED/'accepted104-selection.json').read_bytes();selection=json.loads(selection_raw)
    shared_raw=(SHARED/'RESTORE_RECEIPT.json').read_bytes();shared=json.loads(shared_raw)
    assert shared['status']=='EXACT104_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT'
    assert shared['module_count']==104 and shared['file_count']==208
    assert shared['selection_sha256']==hashlib.sha256(selection_raw).hexdigest()
    assert selection['commit']==shared['fixed_commit']==COMMIT
    assert selection['map']==shared['accepted_map']
    map_raw=git('cat-file','blob',selection['map']['git_blob'])
    assert pin(map_raw)==selection['map']
    accepted=json.loads(map_raw);assert len(accepted)==625
    assert required['input']['modules_sha256']==selection['map']['sha256']
    assert all(accepted[name]==record for name,record in records.items())
    shared_names={row['module'] for row in selection['required']}
    assert set(records)-shared_names=={SIXTH} and shared_names==set(records)-{SIXTH}
    for row in selection['required']:
        for key in ('source','source_sha256','object','object_sha256','imports','endpoints'):
            assert row.get(key)==records[row['module']].get(key), (row['module'],key)
    source_path=ROOT/'source'/(TARGET.replace('.','/')+'.lean')
    source_raw=source_path.read_bytes();assert pin(source_raw)==SOURCE_PIN
    source=source_raw.decode();imports=re.findall(r'^import (\S+)$',source,re.M);assert imports==[SIXTH]
    names=re.findall(r'^theorem (\S+)',source,re.M)
    prints=re.findall(r'^#print axioms (\S+)$',source,re.M)
    assert names==prints and len(names)==2
    namespace=re.findall(r'^namespace (\S+)$',source,re.M)
    assert namespace==['NeutralNineCap.EightBulkFourteenSeventhBoundary']
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b',source)
    endpoints=[namespace[0]+'.'+name for name in prints]
    seen=set();active=set();order=[]
    def visit(name):
        if name in seen:return
        assert name in records and name not in active,name
        active.add(name)
        for child in records[name]['imports']:
            if child.startswith('P196.'):visit(child)
        active.remove(name);seen.add(name);order.append(name)
    for name in imports:visit(name)
    assert seen==set(records)
    prefix=selection['prefix'];sixth=records[SIXTH]
    paths=[prefix+'/'+sixth[kind] for kind in ('source','object')]
    tree_raw=git('ls-tree','-z',COMMIT,'--',*paths);tree={}
    for line in tree_raw.split(b'\0'):
        if not line:continue
        metadata,pathname=line.split(b'\t',1);mode,kind,oid=metadata.decode().split()
        assert mode=='100644' and kind=='blob';tree[pathname.decode()]=oid
    assert set(tree)==set(paths)
    restored=[]
    for kind in ('source','object'):
        published=prefix+'/'+sixth[kind];oid=tree[published]
        dest=ROOT/'accepted-extra'/sixth[kind]
        data=dest.read_bytes() if dest.exists() else git('cat-file','blob',oid)
        identity=pin(data)
        assert identity['git_blob']==oid and identity['sha256']==sixth[kind+'_sha256']
        install(dest,data,identity)
        restored.append({'module':SIXTH,'kind':kind,'local':str(dest),'publication_commit':COMMIT,
                         'publication_path':published,**identity})
    by_pair={(row['module'],row['kind']):row for row in shared['files']}
    object_root=ROOT/'objects';copied=[];source_bindings=[]
    for name in order:
        record=records[name]
        if name==SIXTH:
            source_local=ROOT/'accepted-extra'/record['source'];object_local=ROOT/'accepted-extra'/record['object']
            authority=next(row for row in restored if row['kind']=='object')
            source_authority=next(row for row in restored if row['kind']=='source')
        else:
            source_local=Path(by_pair[(name,'source')]['local']);object_local=Path(by_pair[(name,'object')]['local'])
            authority=by_pair[(name,'object')];source_authority=by_pair[(name,'source')]
        source_data,object_data=source_local.read_bytes(),object_local.read_bytes()
        source_id,object_id=pin(source_data),pin(object_data)
        assert source_id['sha256']==record['source_sha256'] and object_id['sha256']==record['object_sha256']
        for key in ('git_blob','sha256','bytes'):
            assert source_id[key]==source_authority[key] and object_id[key]==authority[key]
        dest=object_root/(name.replace('.','/')+'.olean');install(dest,object_data,object_id)
        copied.append({'module':name,'local':str(dest),'source_local':str(object_local),
                       'publication_commit':COMMIT,'publication_path':authority['publication_path'],**object_id})
        source_bindings.append({'module':name,'local':str(source_local),**source_id})
    assert len(copied)==105 and not (object_root/(TARGET.replace('.','/')+'.olean')).exists()
    five_raw=(SHARED/'FIVE_PLAN.json').read_bytes();five=json.loads(five_raw)
    for name in ('lean','checker'):
        assert hashlib.sha256(Path(five['runtime'][name]).read_bytes()).hexdigest()==five['runtime'][name+'_sha256']
    assert five['limits']=={'one_cpu':True,'as_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1260}
    receipt={'schema':'p196.root190.q14-source05-accepted105-local-restoration.v1',
             'status':'EXACT105_UNIFIED_IMPORT_ROOT_READY_NO_LEAN_ACTIVATION','required105':REQUIRED_PIN,
             'accepted625_map':selection['map'],
             'shared104_receipt':{'path':str(SHARED/'RESTORE_RECEIPT.json'),**pin(shared_raw)},
             'shared104_selection':{'path':str(SHARED/'accepted104-selection.json'),**pin(selection_raw)},
             'additional_module':SIXTH,'additional_files_restored':restored,
             'accepted_source_bindings':source_bindings,'unified_objects':copied,
             'dependency_first_order':order,'object_root':str(object_root),'module_count':105,
             'copied_objects':105,'additional_source_object_pairs':1,
             'target_source':{'path':str(source_path),**SOURCE_PIN},
             'accepted_compile':0,'accepted_replay':0,'new_target_compile':0,'new_target_replay':0,
             'original_artifact_requests':0,'job_log_requests':0,'git_listing_without_size_materialization':True,
             'initial_request_correction':'Q13 was an incorrect shorthand. Exact source05 imports accepted SixthProfile; required105 and the accepted625 map determine the actual closure. No Q13 object was requested or installed.'}
    receipt_pin=save(ROOT/'RESTORE_RECEIPT.json',receipt)
    runtime_bin=str(Path(five['runtime']['lean']).parent)
    plan={'schema':'p196.root190.q14-source05-local-native-plan.v1',
          'status':'READY_FOR_ROOT_ACTIVATION_UNCOMPILED','fixed_publication_commit':COMMIT,
          'source_root':str(ROOT/'source'),'object_root':str(object_root),'lean_path':str(object_root),
          'runtime':five['runtime'],'limits':five['limits'],
          'environment':{'LEAN_PATH':str(object_root),'PATH':runtime_bin+':'+os.environ.get('PATH',''),
                         'required_PATH_prefix':runtime_bin},
          'modules':[{'module':TARGET,'relative':TARGET.replace('.','/')+'.lean','source_pin':SOURCE_PIN,
                      'source_path':str(source_path),'imports':imports,'endpoints':endpoints}],
          'accepted105':{'required':REQUIRED_PIN,'restoration':receipt_pin,'restoration_path':str(ROOT/'RESTORE_RECEIPT.json')},
          'source05_authority':{'closed_preparation_author':'e1a833fa2b4b00edcc2f7dba02177271735a8586',
                                'bounded_source_genuine':'e1ef0702b23d3ff9cea4d2b4332b774915983c0f',
                                'complete_current_source_API':'6e1ab4c6671d135c8e1695c1a8b66505afc7b78d',
                                'complete_current_dependencies':'f91b8b033306726153328ced73369b68185e63ae'},
          'source_runtime_plan':{'path':str(SHARED/'FIVE_PLAN.json'),**pin(five_raw)},
          'first_new_source_attempt':True,'activation_owner':'/root','accepted_old_recompile':0,
          'accepted_old_replay':0,'new_source_compile_calls':0,'new_kernel_credit':0}
    plan_pin=save(ROOT/'Q14_PLAN.json',plan)
    print(json.dumps({'status':plan['status'],'plan_path':str(ROOT/'Q14_PLAN.json'),'plan_pin':plan_pin,
                      'receipt_pin':receipt_pin,'accepted_objects':len(copied),
                      'additional_files':restored,'source':SOURCE_PIN,'endpoints':endpoints}))

if __name__=='__main__':main()
