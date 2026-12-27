#!/usr/bin/env python3
"""Fresh hosted strict gate over 163 exact accepted source/object dependency pairs.

Only new targets are compiled, replayed, and audited. The existing strict
stage utility is reused byte-for-byte. All original source/object inputs,
source reviews, control files, and runtime binaries remain hash-pinned.
"""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, re, shutil, stat, sys, traceback
sys.dont_write_bytecode=True

ROOT=Path(__file__).resolve().parent
US='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
CS='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
KS='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT='e11f65c651edd58d68ba260015d2bfde5102cd7f'
MIN_FREE_BYTES=64*1024**2
GROUPS={'a0':(23,51),'b':(43,100),'full_b':(2,5),'finite_recovery':(2,4)}

def digest(data):return hashlib.sha256(data).hexdigest()
def sha(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def atomic(path,value):
    path=Path(path);temp=path.with_name(path.name+'.tmp')
    temp.write_text(json.dumps(value,indent=2)+'\n');temp.replace(path)
def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and '..' not in p.parts and '\\' not in name
    assert p.as_posix()==name
    return p
def imports(data):
    return [v for line in data.decode().splitlines() if line.startswith('import ')
            for v in line[7:].split()]
def readonly(path):
    assert path.is_file() and not path.is_symlink()
    s=path.stat();assert stat.S_ISREG(s.st_mode) and not s.st_mode&0o222

def main():
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    host_root=Path(os.environ['RUNNER_TEMP']).resolve()/'p196-hosted-actual196-a0-history09'
    assert ROOT==host_root/'controls'
    assert not host_root.is_relative_to(Path('/dev/shm'))
    assert len(sys.argv)==2 and sys.argv[1] in GROUPS
    group=sys.argv[1]
    plan_path=ROOT/'plans'/(group+'.json')
    assert sha(plan_path)==os.environ['PINS_SHA256']
    plan=json.loads(plan_path.read_bytes())
    assert plan['group']==group and plan['controller_sha256']==sha(__file__)
    assert plan['utility_sha256']==US and sha(ROOT/'utility.py')==US
    assert len(plan['modules'])==163
    count,eps=GROUPS[group]
    assert len(plan['target_order'])==len(plan['targets'])==count
    assert sum(len(v['endpoints']) for v in plan['targets'].values())==eps
    assert not set(plan['targets'])&set(plan['modules'])
    assert set(plan['target_order'])==set(plan['targets'])
    assert plan['strict_limits']=={'cpu_seconds':1200,'wall_seconds':1210,
        'address_space_bytes':8589934592,'threads':1,'min_free_output_bytes':MIN_FREE_BYTES}
    assert len(os.sched_getaffinity(0))==1 and os.environ['LEAN_NUM_THREADS']=='1'
    out=(ROOT.parent/safe(plan['output_path'])).resolve()
    assert out.parent==ROOT.parent/'outputs' and out.name=='hosted_actual196_a0_history09_'+group+'_attempt01'
    assert not out.exists() and shutil.disk_usage(out.parent).free>=MIN_FREE_BYTES
    out.mkdir()
    receipt=out/'strict-object-verification.json'
    record={'schema':'p196.registry-gate.actual.v1','status':'preflight_running',
        'group':group,'targets':{},'actions':[],'completed_targets':[],
        'existing_modules_recompiled':False,'existing_modules_replayed':False,
        'census_or_solver_invocations':0,'p196_status':'UNRESOLVED',
        'controller_sha256':sha(__file__),'source_plan_sha256':sha(plan_path),
        'registry_sha256':plan['registry_sha256'],'accepted_input_count':163,
        'strict_utility_sha256':US,'compiler_sha256':CS,'checker_sha256':KS,
        'checker_commit':CHECKER_COMMIT,'strict_limits':plan['strict_limits'],
        'independent_groups':list(GROUPS),'target_order':plan['target_order']}
    atomic(receipt,record)
    try:
        registry_path=ROOT/'ACCEPTED_PAIR_REGISTRY.json'
        assert sha(registry_path)==plan['registry_sha256']
        registry=json.loads(registry_path.read_bytes())
        expected={(x['module'],x['source_sha256'],x['object_sha256']) for x in registry['pairs']}
        actual={(n,x['source_sha256'],x['object_sha256']) for n,x in plan['modules'].items()}
        assert registry['count']==163 and len(expected)==163 and expected==actual
        for rel,wanted in plan['control_hashes'].items():
            p=ROOT/safe(rel);readonly(p);assert sha(p)==wanted
        for rel,wanted in plan['provenance_hashes'].items():
            p=ROOT/safe(rel);readonly(p);assert sha(p)==wanted
        payload=out/'payload';(payload/'sources').mkdir(parents=True);(payload/'lib').mkdir()
        input_bytes=sum((ROOT.parent/safe(binding[kind+'_input_path'])).stat().st_size
            for binding in plan['modules'].values() for kind in ('source','object'))
        assert shutil.disk_usage(out).free>=input_bytes+MIN_FREE_BYTES
        input_copies={};source_controls={}
        for name,binding in plan['modules'].items():
            rel=name.replace('.','/')
            assert binding['source']=='sources/'+rel+'.lean'
            assert binding['object']=='lib/'+rel+'.olean'
            for kind in ('source','object'):
                original=ROOT.parent/safe(binding[kind+'_input_path']);readonly(original)
                assert original.resolve().is_relative_to(ROOT.parent/'accepted_inputs')
                assert sha(original)==binding[kind+'_sha256']
                dest=payload/safe(binding[kind]);dest.parent.mkdir(parents=True,exist_ok=True)
                assert not dest.exists()
                mode=original.stat().st_mode
                shutil.copyfile(original,dest,follow_symlinks=False)
                dest.chmod(stat.S_IMODE(mode));readonly(dest)
                assert not os.path.samefile(original,dest) and dest.stat().st_nlink==1
                assert original.stat().st_mode==dest.stat().st_mode==mode
                assert sha(original)==sha(dest)==binding[kind+'_sha256']
                input_copies[str(dest)]=(original,mode,binding[kind+'_sha256'])
            data=(payload/binding['source']).read_bytes()
            assert imports(data)==binding['imports']
            assert all(i in plan['modules'] for i in binding['imports'] if i.startswith('P196.'))
        ready=set(plan['modules'])
        for name in plan['target_order']:
            binding=plan['targets'][name];rel=name.replace('.','/')
            assert binding['source']=='sources/'+rel+'.lean' and binding['object']=='lib/'+rel+'.olean'
            path=ROOT/safe(binding['control_source']);readonly(path);data=path.read_bytes()
            assert digest(data)==binding['source_sha256'] and imports(data)==binding['imports']
            assert all(i in ready for i in binding['imports'] if i.startswith('P196.'))
            assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s',data.decode(),re.M)
            declared=[line.strip()[14:].strip() for line in data.decode().splitlines()
                if line.strip().startswith('#print axioms ')]
            namespace=binding['namespace']
            assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*',namespace)
            namespace_declarations=binding['namespace_declarations']
            assert isinstance(namespace_declarations,list) and namespace_declarations
            assert namespace_declarations[0]==namespace
            assert all(isinstance(n,str) and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*',n)
                       for n in namespace_declarations)
            assert [line[10:] for line in data.decode().splitlines() if line.startswith('namespace ')]==namespace_declarations
            namespace=namespace+'.'
            assert [n if n.startswith(namespace) else namespace+n for n in declared]==binding['endpoints']
            assert binding['source_reviews']
            for review in binding['source_reviews']:
                assert sha(ROOT/safe(review['control_path']))==review['sha256']
                assert review['status']=='SOURCE_REVIEWED_STRICT_PENDING'
            target=payload/binding['source'];target.parent.mkdir(parents=True,exist_ok=True)
            assert not target.exists() and not (payload/binding['object']).exists()
            target.write_bytes(data);target.chmod(0o444)
            source_controls[name]=path;ready.add(name)
        compiler=ROOT.parent/safe(plan['compiler_path']);checker=ROOT.parent/safe(plan['checker_path'])
        assert sha(compiler)==CS and sha(checker)==KS and plan['checker_commit']==CHECKER_COMMIT
        temp_root=out/'tmp';temp_root.mkdir()
        env=dict(os.environ,LEAN_PATH=str(payload/'lib'),LEAN_NUM_THREADS='1',
                 LEAN_SYSROOT=str(compiler.parent.parent),
                 TMPDIR=str(temp_root),TMP=str(temp_root),TEMP=str(temp_root))
        spec=importlib.util.spec_from_file_location('outside01_unchanged_strict_utility',ROOT/'utility.py')
        util=importlib.util.module_from_spec(spec);spec.loader.exec_module(util)
        generated={}
        def check_inputs():
            assert shutil.disk_usage(out).free>=MIN_FREE_BYTES
            assert sha(plan_path)==os.environ['PINS_SHA256'] and sha(__file__)==plan['controller_sha256']
            assert sha(ROOT/'utility.py')==US and sha(registry_path)==plan['registry_sha256']
            assert sha(compiler)==CS and sha(checker)==KS
            assert len(os.sched_getaffinity(0))==1
            for rel,wanted in plan['control_hashes'].items():
                readonly(ROOT/safe(rel));assert sha(ROOT/rel)==wanted
            for rel,wanted in plan['provenance_hashes'].items():
                readonly(ROOT/safe(rel));assert sha(ROOT/rel)==wanted
            for target,(original,mode,wanted) in input_copies.items():
                p=Path(target);readonly(p);readonly(original)
                assert not os.path.samefile(p,original) and p.stat().st_nlink==1
                assert original.stat().st_mode==p.stat().st_mode==mode
                assert sha(p)==wanted and sha(original)==wanted
            for name,binding in plan['targets'].items():
                path=payload/binding['source'];readonly(path)
                assert sha(path)==binding['source_sha256']==sha(source_controls[name])
                obj=payload/binding['object']
                if name in generated:
                    readonly(obj);assert sha(obj)==generated[name]
                else:assert not obj.exists()
            object_paths={p.relative_to(payload).as_posix() for p in (payload/'lib').rglob('*.olean')}
            wanted={v['object'] for v in plan['modules'].values()}|{plan['targets'][n]['object'] for n in generated}
            assert object_paths==wanted
        check_inputs()
        record.update(status='strict_gate_running',all_preflight_inputs_verified=True,
            all163_inputs_bound_to_root_registry=True,all326_readonly_inputs_verified=True,
            accepted_inputs_materialization='verified_readonly_copies',
            accepted_input_hardlinks_claimed=False,all_new_outputs_in_ram=False,
            all_new_outputs_under_runner_temp=True,
            preflight_cpu_affinity=list(os.sched_getaffinity(0)))
        atomic(receipt,record)
        util.run_targets(plan,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)
        check_inputs()
        assert record['completed_targets']==plan['target_order']
        assert all(record['targets'][n]['status']=='passed' for n in plan['target_order'])
        record.update(status='passed',all_input_bytes_unchanged=True,
            strict_objects_and_replayed_objects_identical=True)
    except BaseException as error:
        record.update(status='failed',error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt,record)
        atomic(out/'artifact_files.json',{p.relative_to(out).as_posix():sha(p)
            for p in out.rglob('*') if p.is_file()})

if __name__=='__main__':main()
