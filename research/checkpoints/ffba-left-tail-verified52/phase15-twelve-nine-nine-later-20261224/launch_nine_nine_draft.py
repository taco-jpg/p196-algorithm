from pathlib import Path
import hashlib,json,importlib.util,os,sys
root=Path('/workspace/scratch/ffba608bf883')
source=root/'p196-runtime/root40/source/RootEightPhaseFifteenTwelveNineNineLater.lean'
work=Path('/dev/shm/p196_root_nine_nine_draft')
assert not work.exists(), 'Fresh draft work already exists'
core_dir=root/'p196-runtime/root38_original_result/extracted/new_proof_gate/lean'
core_raw=(root/'p196-runtime/root38_original_acceptance/accepted_core.json').read_bytes()
assert hashlib.sha256(core_raw).hexdigest()=='236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a'
by_name={r['module']:r for r in json.loads(core_raw)['pairs']}
seen=set()
def validate(name):
    if name in seen or not name.startswith('P196.'): return
    r=by_name[name]
    p=core_dir/name.replace('.','/')
    for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
        assert hashlib.sha256(p.with_suffix(ext).read_bytes()).hexdigest()==r[key], (name,key)
    seen.add(name)
    for dep in r['imports']: validate(dep)
validate('P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical')
adapter_dir=root/'p196-runtime/accepted514-preparation/frozen_v2'
config=json.loads((adapter_dir/'cohort_binding.json').read_text())
builder=adapter_dir/'helpers/build.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()==config['evidence_files']['helpers/build.py']['sha256']
assert hashlib.sha256(source.read_bytes()).hexdigest()=='fec38f99cf750fd997239bee3186fe6909ff10b4392b19d762881aa2e07b359e'
module='P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater'
dest=work/(module.replace('.','/')+'.lean')
dest.parent.mkdir(parents=True)
dest.write_bytes(source.read_bytes())
(work/'accepted_context.json').write_text(json.dumps({'core_sha256':hashlib.sha256(core_raw).hexdigest(),'core_count':514,'validated_import_closure':sorted(seen),'new_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'accepted_compilations':0,'accepted_replays':0},indent=2)+'\n')
sys.argv=['build.py']
spec=importlib.util.spec_from_file_location('p196_root_new_nine_nine_builder',builder)
b=importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
b.ROOT=work
b.LEAN=Path('/dev/shm/p196-native-runtime36/lean4/bin/lean')
b.CHECKER=Path('/dev/shm/p196-native-runtime36/checker/.lake/build/bin/lean4checker')
b.ENV=dict(os.environ,LEAN_PATH=str(work)+':'+str(core_dir),LEAN_SYSROOT='/dev/shm/p196-native-runtime36/lean4',LEAN_NUM_THREADS='1')
assert b.sha(b.LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert b.sha(b.CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
b.build(module)
