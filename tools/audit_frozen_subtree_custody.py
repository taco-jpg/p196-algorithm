"""Check completeness of a frozen subtree, separately from raw Git payload audit.

The corresponding p196-git-evidence-reuse-v1 manifest verifies every complete
original blob and restores the original logical paths. This index proves that
the entire declared subtree is represented, not just a selected subset.
"""
import hashlib
import json
from pathlib import Path
import subprocess

import git_evidence_reuse as evidence

SCHEMA='p196-whole-frozen-subtree-index-v1'


def identity(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}


def regular(root,name):
    path=root/evidence.safe_path(name)
    evidence.require(path.resolve()==path and path.is_file(),'missing or unsafe custody metadata file')
    return path


def metadata(root,commit,prefix):
    evidence.safe_path(prefix)
    direct=evidence.git(root,'ls-tree','-z',commit,'--',prefix).split(b'\0')
    evidence.require(len(direct)==2 and direct[-1]==b'','missing exact source subtree')
    meta,path=direct[0].split(b'\t',1);mode,kind,tree=meta.decode().split()
    evidence.require((mode,kind,path.decode())==('040000','tree',prefix),'source is not exact tree')
    raw=evidence.git(root,'ls-tree','-r','-z',commit,'--',prefix)
    records={}
    for line in raw.split(b'\0')[:-1]:
        meta,path=line.split(b'\t',1);mode,kind,blob=meta.decode().split();name=path.decode()
        evidence.require(name.startswith(prefix+'/') and kind=='blob' and mode in ('100644','100755') and name not in records,'nonregular or duplicate subtree path')
        evidence.safe_path(name);records[name]=(mode,blob)
    evidence.require(raw.endswith(b'\0') and records,'empty subtree inventory')
    return tree,hashlib.sha256(raw).hexdigest(),records


def verify(root,value):
    root=Path(root).resolve()
    evidence.exact_fields(value,'schema repository source_ref source_commit payload_manifest subtrees')
    evidence.require(value['schema']==SCHEMA and value['repository']==evidence.REPOSITORY,'wrong subtree schema')
    evidence.check_source(root,value)
    pin=value['payload_manifest'];evidence.exact_fields(pin,'path git_blob sha256 bytes')
    p=regular(root,pin['path']);raw=p.read_bytes()
    evidence.require(identity(raw)=={k:pin[k] for k in ('git_blob','sha256','bytes')},'payload manifest identity differs')
    manifest=evidence.read_manifest(p)
    evidence.require((manifest['source_ref'],manifest['source_commit'])==(value['source_ref'],value['source_commit']),'subtree source differs from payload manifest')
    tracked={p.decode() for p in evidence.git(root,'ls-files','-z','--cached').split(b'\0') if p}
    roots=set();result=[]
    evidence.require(isinstance(value['subtrees'],list) and value['subtrees'],'empty complete subtree index')
    for item in value['subtrees']:
        evidence.exact_fields(item,'root tree paths inventory_sha256 closure_receipts')
        prefix=evidence.safe_path(item['root']);evidence.require(prefix not in roots and not any(prefix.startswith(q+'/') or q.startswith(prefix+'/') for q in roots),'overlapping subtree roots');roots.add(prefix)
        tree,digest,records=metadata(root,value['source_commit'],prefix)
        evidence.require((tree,digest,len(records))==(item['tree'],item['inventory_sha256'],item['paths']),'complete original subtree differs')
        under=[r for r in manifest['entries'] if r['path'].startswith(prefix+'/')]
        evidence.require(all(r['path']==r['source_path'] for r in under),'nonoriginal source path in complete subtree')
        actual={r['path']:(r['mode'],r['git_blob']) for r in under}
        evidence.require(actual==records,'payload manifest does not exactly cover complete original subtree')
        current=root/prefix
        evidence.require(not any(name.startswith(prefix+'/') for name in tracked)
                         and not current.is_symlink()
                         and (not current.exists() or (current.is_dir() and not any(current.iterdir()))),
                         'frozen subtree paths still live')
        evidence.require(isinstance(item['closure_receipts'],list) and item['closure_receipts'],'missing terminal receipt custody')
        for receipt in item['closure_receipts']:
            evidence.exact_fields(receipt,'path git_blob sha256 bytes')
            raw=regular(root,receipt['path']).read_bytes()
            evidence.require(identity(raw)=={k:receipt[k] for k in ('git_blob','sha256','bytes')},'closure receipt identity differs')
            _,historical=evidence.lookup(root,value['source_commit'],receipt['path']);evidence.require(historical==receipt['git_blob'],'closure receipt historical path differs')
        result.append({'root':prefix,'tree':tree,'paths':len(records),'inventory_sha256':digest})
    return result


def inspect(name,value,rows,*,root):
    if not isinstance(value,dict) or value.get('schema')!=SCHEMA:return None
    result={'path':name,'schema':SCHEMA,'status':'needs-schema-review','compiler_acceptance_claimed':False}
    try:
        actual=json.loads(regular(Path(root).resolve(),name).read_bytes(),object_pairs_hook=evidence.unique_object)
        evidence.require(actual==value,'complete subtree index changed during audit')
        result.update(status='inspected-archive-metadata',complete_subtrees=verify(root,actual),note='Exact original Git subtree completeness checked; separate payload manifest validates and restores each original byte.')
    except (ValueError,TypeError,KeyError,OSError,subprocess.SubprocessError) as error:result['error']=str(error)
    return result
