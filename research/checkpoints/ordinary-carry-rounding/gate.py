"""Run only one new module, saving each command and its exact output."""
import hashlib, json, os, pathlib, shutil, subprocess, sys, time
P = pathlib.Path
base = P(os.environ['OBJECT_ROOT']).resolve()
lean = P(os.environ['LEAN_BIN']).resolve()
checker = P(os.environ['CHECKER']).resolve()
root = P.cwd()
mod, version = sys.argv[1:]
path = P('P196/TemporalCarry')
path.mkdir(parents=True,exist_ok=True)
log = P('logs') / (mod + '-' + version)
log.mkdir(parents=True,exist_ok=False)
os.environ['PATH'] = str(lean) + ':' + os.environ['PATH']
os.environ['LEAN_PATH'] = str(root)
def digest(p):
    return hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
deps = {
    'P196/Foundations/LychrelDigitSums.olean':'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4',
    'P196/TemporalCarry/Row.olean':'c2ec29c861c01ab0bbcb0681bfeb9d1762cf5cf97cadcda3b3a901f3dae6c3b9',
    'P196/TemporalCarry/Window.olean':'07e3b74bdc924e3cd334ed989258ab6b8465ffaa24bef1bdaeee4ddbf70e25ea'}
if mod != 'Forward':
    deps['P196/TemporalCarry/Forward.olean']='934fa3c03833b27ee6a76c9d13a5e4ac264eb41210ddb4e893e3d0a0b667ad60'
if mod == 'Half':
    deps['P196/TemporalCarry/Prefix.olean']='bc9cd39e728de9991e50b0bfb44540ba54bb3ec1f920380fbd3233c567e3bf6c'
for file,h in deps.items():
    p=P(file)
    p.parent.mkdir(parents=True,exist_ok=True)
    if not p.exists(): p.symlink_to(base / file)
    assert digest(p)==h
assert digest(lean/'lean')=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert digest(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
source = path / (mod+'.lean')
obj = path / (mod+'.olean')
audit = P(mod+'Audit.lean')
cmd = [str(lean/'lean'),'-D','Elab.async=false','-D','warningAsError=true','-j1']
def run(stage,argv):
    t=time.monotonic()
    r=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    elapsed=round(time.monotonic()-t,4)
    outfile=log/(stage+'.log')
    outfile.write_bytes(r.stdout)
    record=dict(argv=argv,exit=r.returncode,elapsed=elapsed,cwd=str(root),
        LEAN_PATH=os.environ['LEAN_PATH'],PATH_prefix=str(lean),deps=deps,
        log_sha256=digest(outfile),source_sha256=digest(source),audit_sha256=digest(audit))
    if obj.exists(): record.update(object_sha256=digest(obj))
    (log/(stage+'.json')).write_text(json.dumps(record,indent=2)+'\n')
    print(stage,r.returncode,elapsed,r.stdout.decode(),flush=True)
    if r.returncode:
        shutil.copyfile(source,log/(source.name+'.txt'))
        shutil.copyfile(audit,log/(audit.name+'.txt'))
        sys.exit(r.returncode)
run('compile',cmd+['-o',str(obj),str(source)])
run('replay',[str(checker),'P196.TemporalCarry.'+mod])
run('audit',cmd+[str(audit)])
print('source',digest(source),'object',digest(obj),flush=True)
