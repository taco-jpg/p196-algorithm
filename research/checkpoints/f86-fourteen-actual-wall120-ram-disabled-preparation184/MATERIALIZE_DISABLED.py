from pathlib import Path
import hashlib,json,os,stat
root=Path(__file__).resolve().parent
old=Path("/workspace/scratch/cap-fourteen-actual-wall120-retry183")
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())['native_enabled'] is False
delta=json.loads((root/'INPUT_HOSTING_EXACT_DELTA.json').read_text())
s=(old/'INPUT_BINDINGS.json').read_text()
assert pin(old/'INPUT_BINDINGS.json')==delta['before']
assert all(ord(c)<=65535 for c in s)
for x in delta['operations']:
    a=x['offset'];assert s[a:a+len(x['before'])]==x['before'],x['label']
    s=s[:a]+x['after']+s[a+len(x['before']):]
target=root/'INPUT_BINDINGS.json'
if target.exists():assert target.read_text()==s
else:
    with target.open('x') as f:f.write(s)
assert pin(target)==delta['after']
rows=json.loads((root/'INHERITED_OPERATIONAL_FILES.json').read_text())['files']
linked=[]
for x in rows:
    src=Path(x['source_local']);dst=Path(x['destination_local'])
    assert str(dst)==str(root/x['file'])
    assert src.is_file() and not src.is_symlink()
    expected={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert pin(src)==expected,x['file']
    dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():assert not dst.is_symlink() and os.path.samefile(src,dst),x['file']
    else:os.link(src,dst)
    assert os.path.samefile(src,dst)
    linked.append({'file':x['file'],'binding':expected,'same_inode':True,'permissions':stat.S_IMODE(dst.stat().st_mode)})
(root/'objects').mkdir(exist_ok=True)
assert not any((root/'objects').iterdir())
out={'schema':1,'status':'PASS_DISABLED_EXACT_HARDLINK_MATERIALIZATION','root':str(root),'baseline':str(old),'input_binding':pin(target),'inherited_files':linked,'hardlinks':len(linked),'source_copies':0,'project_object_copies':0,'native_processes':0,'native_enabled':False}
with (root/'CURRENT_MATERIALIZATION.json').open('x') as f:f.write(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'hardlinks':len(linked),'native_processes':0}))
