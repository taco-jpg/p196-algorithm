from pathlib import Path
import json,hashlib,shutil
P=Path(__file__).resolve().parent;m='ComplementaryFutureNineEighteenNine';s=(P/(m+'.lean')).read_text()
old='    simp_all only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceLe,Nat.reduceEq, and_self,not_false_eq_true]'
new='    simp only [Nat.reduceAdd,Nat.reduceMod] at hd <;> omega'
assert s.count(old)==1 and not (P/(m+'.olean')).exists()
f=P/'failed_attempt1';f.mkdir()
for n in [m+'.lean',m+'Audit.lean','LEAN_VERIFICATION.json','compile.log','compile.resource.json','verify_three_stages.py','SOURCE_SCOPE.json','build_source.py']:shutil.copy2(P/n,f/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
t=s.replace(old,new);assert t.replace(new,old)==s
(P/(m+'.lean')).write_text(t)
fp=lambda x:{'bytes':len(x.encode()),'sha256':hashlib.sha256(x.encode()).hexdigest()}
(P/'SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'whole_before':fp(s),'whole_after':fp(t),'inverse_exact':True,'reason':'Observed unknown Nat.reduceLe/Nat.reduceEq names. The four already-closed numeric cases now use the available reductions and omega.','public_type_unchanged':True,'literal_audit_unchanged':True,'failed_compile_saved':'failed_attempt1','failed_sorryAx_not_admitted':True},indent=2)+'\n')
print(json.dumps({'source':fp(t),'change':'private closed numerical cases'}))
