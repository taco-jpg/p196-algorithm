import base64, gzip, tarfile, io, json, subprocess, hashlib
from pathlib import Path
deps=Path('deps')
p=json.loads((deps/'research/checkpoints/serotine77-terminal-bridge/accepted/51668216015/raw/input_plan.json').read_bytes())
prefix=deps/p['repository_prefix']
archive=b''.join(b.read_bytes() for b in sorted((prefix/'inputs/legacy132/parts').glob('part-*.bin')))
def sha(data):return hashlib.sha256(data).hexdigest()
assert sha(archive)==p['transport_catalog']['legacy_portable132_tar_gzip']['sha256']
tar=tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz')
def recover(b):
    if b['kind']=='archive-member': return tar.extractfile(b['member']).read()
    raw=(prefix/b['file']).read_bytes()
    return gzip.decompress(base64.b64decode(raw)) if b['kind']=='gzip-base64-git-blob' else raw
report={}
def put(name,s,o,sh,oh):
    assert sha(s)==sh and sha(o)==oh,(name,sha(s),sha(o),sh,oh)
    path=Path(name.replace('.','/'))
    for root,ext,raw in [('imports','.lean',s),('lib','.olean',o)]:
        f=Path(root)/path.with_suffix(ext)
        f.parent.mkdir(exist_ok=True,parents=True)
        if f.exists():assert f.read_bytes()==raw
        else:f.write_bytes(raw)
    report[name]=[sh,oh]
for name,info in p['accepted_modules'].items():
    put(name,recover(info['source_transport_binding']),recover(info['object_transport_binding']),info['source_sha256'],info['object_sha256'])
print('accepted source/object hash pairs restored:',len(report),flush=True)
extra={"FirstCellTransition":["27b10fbd280d88d65f6cbb07c2d2df6be0d5bdbec0316c74e2e531c562171dfa","017cbe2e00def235b9bba7da1c574abe8f6c65eab6fdedf93c6ceabf1904cbca"],"NinePairBoundary":["66699d8f7f8416740e7ed546b7f883f60595bbd74475cf1b171852469034d0df","f8a07e71f570ccec8df46acb6eb815538126bf69f98add1577ed198b20b84d12"],"NinePairPropagation":["6c2f105110bbe2d45a973bd7ec0cda106725d2fccd9cacdb9c6781836e20b738","cc143c4cbfef9d6a8ac43a780597e19b3eeac25cc83bc4dfb51952ebea3e88df"],"EvenSmallJumpSeed":["10005fd83589546211d8ea5e496145b73835d7e5aa3df93236dae632c70482bb","cc38a1788741fce0a8326d1c42394066ab880b44fe2f171fa8ca5d0756730bf0"],"FinitePhysicalTripleProjection":["d43b11fd2fe4a82df664d7bb5b192128bf2e57f204f238db6374d97733c46483","5b6743905b69b304d63a32edbe486e7302055adea50a7564664ab3a53ac35124"],"EvenZeroInletEnvelope":["1823024138137c7f616f3d711e71460555f63f0223a3f12b571202603e01b416","ba56c1334cc3350680d3f24ed65bb746c930f7f1d734255b6cdc2b92786a4f49"]}
rows=Path('extra.list').read_text().splitlines()
blobs={}
def readobject(r):
    key=r.split()[2]
    if key not in blobs:blobs[key]=subprocess.check_output(['git','-C','deps','cat-file','blob',key])
    return blobs[key]
for n,(sh,oh) in extra.items():
    src=next(readobject(r) for r in rows if r.endswith(n+'.lean') and sha(readobject(r))==sh)
    obj=next(gzip.decompress(base64.b64decode(readobject(r))) for r in rows if n in r and r.endswith('.b64') and sha(gzip.decompress(base64.b64decode(readobject(r))))==oh)
    put('P196.UniformSixRelaxationProbe.'+n,src,obj,sh,oh)
print('all accepted pairs:',len(report))
Path('evidence/inputs.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
