from pathlib import Path
import subprocess, os, sys, time, hashlib, json, re, resource

ROOT = Path(__file__).resolve().parent
BIN = Path(os.environ.get('P196_LEAN_BIN', '/workspace/scratch/760d409a103a/runtime/lean-4.19.0-linux/bin'))
CHECKER = Path(os.environ.get('P196_CHECKER', '/workspace/scratch/760d409a103a/runtime/lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f/.lake/build/bin/lean4checker'))
ENV = dict(os.environ, LEAN_PATH=str(ROOT/'obj'), LEAN_NUM_THREADS='1', PATH=str(BIN)+os.pathsep+os.environ['PATH'])

def limit():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))

def run(module, stage, command, attempt):
    log = ROOT/'log'/f'{module.replace(".","_")}.{attempt:02d}.{stage}.log'
    if log.exists(): raise RuntimeError('Refuse to overwrite receipt '+str(log))
    start = time.monotonic()
    with log.open('w') as out:
        out.write('COMMAND '+json.dumps(command)+'\nCWD '+str(ROOT/'src')+'\nLEAN_PATH '+ENV['LEAN_PATH']+'\n')
        out.flush()
        try:
            p = subprocess.run(command, cwd=ROOT/'src', env=ENV, stdout=out, stderr=subprocess.STDOUT, timeout=1200, preexec_fn=limit)
            code = p.returncode
        except subprocess.TimeoutExpired:
            code = 124
        out.write(f'\nEXIT {code}\nSECONDS {time.monotonic()-start:.6f}\n')
    receipt = dict(module=module,stage=stage,attempt=attempt,command=command,cwd=str(ROOT/'src'),LEAN_PATH=ENV['LEAN_PATH'],exit_code=code,seconds=time.monotonic()-start,log=str(log.relative_to(ROOT)))
    with (ROOT/'receipts.jsonl').open('a') as out:out.write(json.dumps(receipt)+'\n')
    print(json.dumps(receipt),flush=True)
    if code: print(log.read_text()[-14000:],flush=True)
    return code

def build(module, attempt, verify):
    source=ROOT/'src'/Path(*module.split('.')).with_suffix('.lean')
    obj=ROOT/'obj'/Path(*module.split('.')).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    if run(module,'compile',[str(BIN/'lean'),'-j1','-DElab.async=false','-DwarningAsError=true','-o',str(obj),str(source)],attempt):return False
    hashes={'module':module,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest()}
    with (ROOT/'objects.jsonl').open('a') as f:f.write(json.dumps(hashes)+'\n')
    if not verify:return True
    if run(module,'check',[str(CHECKER),'-v',module],attempt):return False
    names=re.findall(r'^theorem\s+(\w+)',source.read_text(),re.M)
    namespace=re.search(r'^namespace\s+(\S+)',source.read_text(),re.M).group(1)
    audit=ROOT/'src'/f'{module.replace(".","_")}Audit.lean'
    audit.write_text('import '+module+'\n'+''.join('#check '+namespace+'.'+n+'\n#print axioms '+namespace+'.'+n+'\n' for n in names))
    if run(module,'audit',[str(BIN/'lean'),'-j1','-DElab.async=false','-DwarningAsError=true',str(audit)],attempt):return False
    return True

if __name__=='__main__':
    attempt=int(os.environ.get('P196_ATTEMPT','1'))
    verify='--verify' in sys.argv
    for module in [x for x in sys.argv[1:] if not x.startswith('--')]:
        if not build(module,attempt,verify):sys.exit(1)
