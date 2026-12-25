from pathlib import Path
import hashlib,json,importlib.util,os,sys,shutil
root=Path('/workspace/scratch/ffba608bf883')
work=Path('/dev/shm/p196_root_nine_nine_draft')
core_dir=root/'p196-runtime/root38_original_result/extracted/new_proof_gate/lean'
source=root/'p196-runtime/root40/source/RootEightPhaseFifteenTwelveNineNineLater.lean'
assert len(sys.argv)==2
wanted=sys.argv[1]
assert hashlib.sha256(source.read_bytes()).hexdigest()==wanted
context=json.loads((work/'accepted_context.json').read_text())
core_raw=(root/'p196-runtime/root38_original_acceptance/accepted_core.json').read_bytes()
assert hashlib.sha256(core_raw).hexdigest()==context['core_sha256']
by_name={r['module']:r for r in json.loads(core_raw)['pairs']}
for name in context['validated_import_closure']:
    row=by_name[name]
    rel=name.replace('.','/')
    for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
        src=core_dir/(rel+ext)
        dst=work/(rel+ext)
        assert hashlib.sha256(src.read_bytes()).hexdigest()==row[key]
        dst.parent.mkdir(parents=True,exist_ok=True)
        if not dst.exists(): shutil.copyfile(src,dst)
        assert hashlib.sha256(dst.read_bytes()).hexdigest()==row[key]
module='P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater'
(work/(module.replace('.','/')+'.lean')).write_bytes(source.read_bytes())
adapter=root/'p196-runtime/accepted514-preparation/frozen_v2'
builder=adapter/'helpers/build.py'
cfg=json.loads((adapter/'cohort_binding.json').read_text())
assert hashlib.sha256(builder.read_bytes()).hexdigest()==cfg['evidence_files']['helpers/build.py']['sha256']
sys.argv=['build.py']
spec=importlib.util.spec_from_file_location('p196_nine_nine_builder',builder)
b=importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
b.ROOT=work
b.LEAN=Path('/dev/shm/p196-native-runtime36/lean4/bin/lean')
b.CHECKER=Path('/dev/shm/p196-native-runtime36/checker/.lake/build/bin/lean4checker')
b.ENV=dict(os.environ,LEAN_PATH=str(work),LEAN_SYSROOT='/dev/shm/p196-native-runtime36/lean4',LEAN_NUM_THREADS='1')
assert b.sha(b.LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert b.sha(b.CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
b.build(module)
