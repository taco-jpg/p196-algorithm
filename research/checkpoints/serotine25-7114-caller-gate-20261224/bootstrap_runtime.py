#!/usr/bin/env python3
"""Use the existing root toolchain/bootstrap route; record actual official tool bytes."""
from pathlib import Path
import argparse, hashlib, importlib.util, json, os, subprocess, sys, time
sys.dont_write_bytecode=True
def sha(b):return hashlib.sha256(b).hexdigest()
def save(p,d):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--packet',type=Path,required=True)
    ap.add_argument('--output',type=Path,required=True);ap.add_argument('--expected-control',required=True);a=ap.parse_args()
    a.repo=a.repo.resolve();a.packet=a.packet.resolve();a.output=a.output.resolve()
    raw=(a.packet/'control.json').read_bytes();assert sha(raw)==a.expected_control;c=json.loads(raw)
    assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==c['authorized_branch']
    out=a.output/'runtime';out.mkdir(parents=True,exist_ok=False)
    def command(name,args,cwd,env=None):
        start=time.monotonic();error=None
        try:
            p=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
            body=p.stdout;code=p.returncode
        except subprocess.TimeoutExpired as e:
            body=e.stdout or b'';code=124;error=repr(e)
        except OSError as e:
            body=str(e).encode();code=None;error=repr(e)
        log=out/(name+'.log');log.write_bytes(body)
        save(out/(name+'.json'),{'command':args,'cwd':str(cwd),'returncode':code,'error':error,
             'seconds':time.monotonic()-start,'log_sha256':sha(body),'role':'tooling bootstrap only; no P196 proof compilation'})
        assert code==0,name
        return body.decode().strip()
    command('install-toolchain',['elan','toolchain','install',c['toolchain']],a.repo)
    locator_env=dict(os.environ,ELAN_TOOLCHAIN=c['toolchain'])
    compiler=Path(command('locate-compiler',['elan','which','lean'],a.repo,locator_env)).resolve()
    sysroot=compiler.parent.parent
    assert sha(compiler.read_bytes())==c['compiler_sha256']
    shared=sysroot/'lib/lean/libleanshared.so';assert sha(shared.read_bytes())==c['lean_shared_sha256']
    version=command('compiler-version',[str(compiler),'--version'],a.repo)
    assert version==c['compiler_version']
    env=dict(os.environ,PATH=str(compiler.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_NUM_THREADS='1')
    env.pop('LEAN_PATH',None);env.pop('LEAN_SYSROOT',None)
    checker_dir=a.repo/'lean/.lake/lean4checker'
    if not checker_dir.exists():
        checker_dir.parent.mkdir(parents=True,exist_ok=True)
        command('checker-clone',['git','clone','--depth','1','--branch','v4.19.0',
                'https://github.com/leanprover/lean4checker.git',str(checker_dir)],a.repo)
    commit=command('checker-commit',['git','rev-parse','HEAD'],checker_dir)
    assert commit==c['checker_commit']
    assert command('checker-clean',['git','status','--porcelain','--untracked-files=no'],checker_dir)==''
    tracked=command('checker-tracked-files',['git','ls-files'],checker_dir).splitlines()
    source_hashes={str(checker_dir/p):sha((checker_dir/p).read_bytes()) for p in tracked}
    assert (checker_dir/'lean-toolchain').read_text().strip()==c['toolchain']
    command('checker-library-build',[str(compiler.parent/'lake'),'build','Lean4Checker'],checker_dir,env)
    command('checker-executable-build',[str(compiler.parent/'lake'),'build','lean4checker'],checker_dir,env)
    checker=checker_dir/'.lake/build/bin/lean4checker';assert checker.is_file()
    assert command('checker-after-clean',['git','status','--porcelain','--untracked-files=no'],checker_dir)==''
    assert all(sha(Path(p).read_bytes())==s for p,s in source_hashes.items())
    bound={str(compiler):sha(compiler.read_bytes()),str(shared):sha(shared.read_bytes()),str(checker):sha(checker.read_bytes()),**source_hashes}
    save(out/'runtime-identity.json',{'status':'PINNED_OFFICIAL_TOOLCHAIN_AND_CHECKER_READY','toolchain':c['toolchain'],
         'compiler':str(compiler),'compiler_sha256':sha(compiler.read_bytes()),'compiler_version':version,
         'checker':str(checker),'checker_sha256':sha(checker.read_bytes()),'checker_source_commit':commit,
         'prior_official_checker_sha256':c['prior_official_checker_sha256'],
         'matches_prior_official_checker_binary':sha(checker.read_bytes())==c['prior_official_checker_sha256'],
         'sysroot':str(sysroot),'bound_runtime_files':bound,'p196_proof_compilations':0,'p196_proof_replays':0,
         'runtime_route':'Original root elan4.19 + official pinned checker-source build; no exported runtime receipt fabricated'})
    print(json.dumps({'status':'PINNED_OFFICIAL_TOOLCHAIN_AND_CHECKER_READY','compiler_sha256':bound[str(compiler)],'checker_sha256':bound[str(checker)]}))
if __name__=='__main__':main()
