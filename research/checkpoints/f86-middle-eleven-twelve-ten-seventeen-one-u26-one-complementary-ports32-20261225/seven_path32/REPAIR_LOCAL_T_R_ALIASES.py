from pathlib import Path
import shutil,json
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementarySeven32';r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
h=P/'failed_attempt1';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','build_source.py']:shutil.copy2(P/n,h/n)
s=P.joinpath(m+'.lean').read_text();before='  change 33<V at bound\n';after='  change T U L 32=9 at t32\n  change R U L 32=9 at r32\n  change carry (T U L) 32=0 at tl32\n  change carry (R U L) 32=1 at rl32\n'+before
assert s.count(before)==1;t=s.replace(before,after);assert t.replace(after,before)==s;P.joinpath(m+'.lean').write_text(t)
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'complete_inverse':True,'public_type_audit_unchanged':True,'observed_error':'rw did not match the folded T/R aliases against the expanded generic nextColumns terms; four definitionally equal local changes align the row-low recurrence.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
