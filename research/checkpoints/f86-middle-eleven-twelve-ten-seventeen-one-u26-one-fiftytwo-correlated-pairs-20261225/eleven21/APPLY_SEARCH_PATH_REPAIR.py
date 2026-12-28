from pathlib import Path
import shutil,json,hashlib
P=Path(__file__).resolve().parent;D=P/'failed_attempt1';D.mkdir(exist_ok=False)
for n in ['SeventeenOneU26OneEleven28TwentyOneRows29.lean','SeventeenOneU26OneEleven28TwentyOneRows29Audit.lean','build_source.py','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:shutil.copy2(P/n,D/n)
s=(P/'verify_three_stages.py').read_text()
line="dependency_objects['/workspace/scratch/audit-same-one-double-growth-port-0001/OneDoubleGrowthPort.olean'] = 'e819333904a1b5fd961f5a51eae403e6e6b54422e597ec85c7195a6fc56da072'\n"
assert s.count(line)==1
t=s.replace(line,'');ix=t.index('for path, expected in dependency_objects.items():');t=t[:ix]+line+t[ix:]
a="env['LEAN_PATH'] = os.pathsep.join([str(root),";b=a+"'/workspace/scratch/audit-same-one-double-growth-port-0001',"
assert t.count(a)==1;t=t.replace(a,b)
(P/'verify_three_stages.py').write_text(t)
(P/'SEARCH_PATH_REPAIR.json').write_text(json.dumps({'schema':1,'observed_failure':'unknown module prefix OneDoubleGrowthPort before proof elaboration','failed_compile_seconds':0.1175662759997067,'source_audit_unchanged':True,'native_successful_stage_repetitions':0,'operations':[{'kind':'move exact existing pin before preflight dependency hash loop','text':line},{'before':a,'after':b}],'before_sha256':hashlib.sha256(s.encode()).hexdigest(),'after_sha256':hashlib.sha256(t.encode()).hexdigest()},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
print('Preserved search-path failure; exact new dependency is pinned before and after every stage.')
