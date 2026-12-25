"""Verify only the new later second-cell port module, preserving original attempts."""
from pathlib import Path
import hashlib,importlib.util,json,os,re,shutil,sys
base=Path('/workspace/library-files/.p196-ffba-runtime39-private')
work=base/'late_second_ports_draft'
accepted=base/'continuation40'
project=Path('/workspace/scratch/ffba608bf883')
source=project/'p196-runtime/root42/source/RootEightPhaseTwentySevenNineNineSecond.lean'
module='P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert len(sys.argv)==2
wanted=sys.argv[1]
assert sha(source)==wanted
core_raw=(accepted/'core516.json').read_bytes()
assert hashlib.sha256(core_raw).hexdigest()=='e26f92131230118a2892686c77cb94c04f2beae79d8183f4b1256de3c3b2ab8b'
rows={r['module']:r for r in json.loads(core_raw)['pairs']}
third=base/'third_four_draft'
third_record=json.loads((third/'original_result.json').read_text())
assert third_record['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_TWO_IN_MODULE_AXIOM_AUDITS'
assert third_record['source_sha256']=='1b98a9eff74cefa1a20036312847c061eb955065dd51fc510730a5d4be0ed09d'
third_name=third_record['module']
third_source=third/(third_name.replace('.','/')+'.lean')
assert sha(third_source)==third_record['source_sha256']
assert sha(Path(third_record['receipt']))==third_record['receipt_sha256']
rows[third_name]={'module':third_name,'source_sha256':third_record['source_sha256'],
 'object_sha256':third_record['object_sha256'],'imports':re.findall(r'^import (\S+)',third_source.read_text(),re.M)}
second=base/'second_support_draft'
second_record=json.loads((second/'original_result.json').read_text())
assert second_record['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_TWO_IN_MODULE_AXIOM_AUDITS'
assert second_record['source_sha256']=='b1453c5467851e6e817fdb6daaa5f48837edd5ebf80471b232f2295f7076c718'
second_name=second_record['module']
second_source=second/(second_name.replace('.','/')+'.lean')
assert sha(second_source)==second_record['source_sha256']
assert sha(Path(second_record['receipt']))==second_record['receipt_sha256']
rows[second_name]={'module':second_name,'source_sha256':second_record['source_sha256'],
 'object_sha256':second_record['object_sha256'],'imports':re.findall(r'^import (\S+)',second_source.read_text(),re.M)}
closure=set()
def visit(n):
    if not n.startswith('P196.') or n in closure:return
    r=rows[n]
    closure.add(n)
    for dep in r['imports']:visit(dep)
for n in re.findall(r'^import (\S+)',source.read_text(),re.M):visit(n)
context={'core_sha256':hashlib.sha256(core_raw).hexdigest(),'core_count':516,
         'validated_import_closure':sorted(closure),'accepted_compilations':0,
         'accepted_replays':0,'original40_unchanged':True,
         'supplemental_original_receipts':{third_name:third_record['receipt_sha256'],second_name:second_record['receipt_sha256']},
         'supplemental_verified_modules':[third_name,second_name],'context_count':518}
if not work.exists():
    work.mkdir()
    (work/'accepted_context.json').write_text(json.dumps(context,indent=2)+'\n')
else:
    assert json.loads((work/'accepted_context.json').read_text())==context
for n in sorted(closure):
    r=rows[n]
    for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
        rel=n.replace('.','/')+ext
        origin=(third if n==third_name else second if n==second_name else accepted/'lean')/rel
        target=work/rel
        assert sha(origin)==r[key],(n,key,'origin')
        target.parent.mkdir(parents=True,exist_ok=True)
        if not target.exists():shutil.copyfile(origin,target)
        assert sha(target)==r[key],(n,key,'copy')
target=work/(module.replace('.','/')+'.lean')
old_latest=work/'verification'/module.replace('.','_')/'latest.json'
if old_latest.exists():
    assert not json.loads(old_latest.read_text())['passed'],'Never repeat an accepted module'
obj=target.with_suffix('.olean')
assert not obj.exists(),'Preserve any prior unaccepted object before retry'
target.parent.mkdir(parents=True,exist_ok=True)
target.write_bytes(source.read_bytes())
builder=accepted/'trusted_build.py'
assert sha(builder)=='28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
tools=json.loads((accepted/'runtime_binding.json').read_text())
assert hashlib.sha256((accepted/'runtime_binding.json').read_bytes()).hexdigest()=='fde0b6e598ef68297a32e2eda46392abb9f522718e72c0d842739486dc206ddd'
sys.argv=['build.py']
spec=importlib.util.spec_from_file_location('p196_late_second_ports_original_builder',builder)
b=importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
b.ROOT=work
b.LEAN=Path(tools['lean'])
b.CHECKER=Path(tools['checker'])
os.environ['P196_BUILD_CPU_SLOT']='9'
b.ENV=dict(os.environ,LEAN_PATH=str(work),LEAN_SYSROOT=tools['lean_sysroot'],LEAN_NUM_THREADS='1')
assert sha(b.LEAN)==tools['lean_sha256'] and sha(b.CHECKER)==tools['checker_sha256']
print(json.dumps({'new_module':module,'closure':len(closure),'source_sha256':wanted,'accepted_compilations':0,'accepted_replays':0}),flush=True)
b.build(module)
latest=json.loads(old_latest.read_text())
receipt=Path(latest['receipt'])
record=json.loads(receipt.read_text())
assert record['passed'] and record['source_sha256']==wanted and record['source_unchanged']
assert set(record['axioms'])=={
 'UniformCapLeftTailDynamics.PhaseTwentySevenNineNineSecond.phase29_ten_second_not_four_nine',
 'UniformCapLeftTailDynamics.PhaseTwentySevenNineNineSecond.phase27_one_second_support',
 'UniformCapLeftTailDynamics.PhaseTwentySevenNineNineSecond.phase25_five_later_second_ports',
 'UniformCapLeftTailDynamics.PhaseTwentySevenNineNineSecond.same_trace_late_second_ports',
 'UniformCapLeftTailDynamics.PhaseTwentySevenNineNineSecond.returning_nine_nine_late_second_ports'}
for n in closure:
    r=rows[n]
    for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
        assert sha(work/(n.replace('.','/')+ext))==r[key]
obj.chmod(0o444)
(work/'original_result.json').write_text(json.dumps({
 'status':'PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_FIVE_IN_MODULE_AXIOM_AUDITS',
 'module':module,'source_sha256':wanted,'object_sha256':sha(obj),
 'receipt':str(receipt),'receipt_sha256':sha(receipt),'axioms':record['axioms'],
 'accepted_context':context,'separate_imported_audit_claimed':False,
 'p196_decided':False},indent=2)+'\n')
