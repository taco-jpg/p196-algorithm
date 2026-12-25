from pathlib import Path
import os, json, hashlib, subprocess
ROOT=Path('/tmp/p196_transition_image_preparation_original_51842800549_0001')
REPO='/tmp/p196-local-13b'
ENV=dict(os.environ); ENV['GIT_NO_LAZY_FETCH']='1'; ENV['GIT_TERMINAL_PROMPT']='0'
contract=json.loads((ROOT/'staging_contract.json').read_text())
trees=json.loads((ROOT/'parent_scoped_tree_inventory.json').read_text())
def git(args, data=None):
    p=subprocess.run(['git','-C',REPO,*args],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=ENV,timeout=45)
    if p.returncode: raise RuntimeError('local Git read failed: '+args[0])
    return p.stdout
def tree(commit,prefix):
    result={}
    for rec in git(['ls-tree','-r','-z',commit,prefix]).split(b'\0'):
        if rec:
            meta,p=rec.split(b'\t',1); mode,kind,g=meta.decode().split()
            name=p.decode()[len(prefix)+1:]
            assert mode=='100644' and kind=='blob'
            result[name]=g
    return result
new_tree=tree(contract['source_commit'],contract['new_prefix'])
rows=[]
for e in contract['new_rows']:
    assert new_tree[e['path']]==e['git_blob']
    rows.append({'path':contract['new_prefix']+'/'+e['path'],**{k:e[k] for k in ('git_blob','sha256','bytes')}})
extra=set(new_tree)-{e['path'] for e in contract['new_rows']}
assert len(extra)==2 and 'source_review.json' in extra, extra
for name in sorted(extra):
    rows.append({'path':contract['new_prefix']+'/'+name,'git_blob':new_tree[name]})
for typ in ('parent','reverse'):
    prefix=contract[typ+'_prefix']
    entries={e['path']:e for e in trees[prefix]}
    names=set(contract[typ+'_metadata'])|{n for n in entries if n.startswith('source/')}
    assert len([n for n in names if n.startswith('source/')])==({'parent':374,'reverse':263}[typ])
    for name in sorted(names):
        e=entries[name]; assert e['mode']=='100644' and e['kind']=='blob'
        rows.append({'path':prefix+'/'+name,'git_blob':e['git_blob']})
assert len({r['path'] for r in rows})==len(rows)
gits=sorted({r['git_blob'] for r in rows})
check=git(['cat-file','--batch-check=%(objectname) %(objecttype) %(objectsize)'],('\n'.join(gits)+'\n').encode()).decode().splitlines()
missing=[];sizes={}
for g,line in zip(gits,check):
    bits=line.split()
    if len(bits)!=3 or bits[0]!=g or bits[1]!='blob': missing.append(g)
    else:sizes[g]=int(bits[2])
for r in rows:
    if r['git_blob'] in sizes:
        assert 'bytes' not in r or r['bytes']==sizes[r['git_blob']]
        r['bytes']=sizes[r['git_blob']]
report={'schema':'p196-preparation-intake-staging-input-inventory-v1','source_commit':contract['source_commit'],'base_commit':contract['base_commit'],'files':rows,'unique_blobs':len(gits),'missing_local_blobs':missing,'new_active_metadata_paths':sorted(extra),'archive_scans':0,'reader_invocations':0,'proof_calls':0}
raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
out=ROOT/'staging_input_inventory.json'
assert not out.exists()
out.write_bytes(raw)
print(json.dumps({'status':'READY' if not missing else 'MISSING_LOCAL_GIT_OBJECTS','files':len(rows),'unique_blobs':len(gits),'missing':missing,'new_active_metadata_paths':sorted(extra),'inventory_sha256':hashlib.sha256(raw).hexdigest(),'inventory_bytes':len(raw)}))
