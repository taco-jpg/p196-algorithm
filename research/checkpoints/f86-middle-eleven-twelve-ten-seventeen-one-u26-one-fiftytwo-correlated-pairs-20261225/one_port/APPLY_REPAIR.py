from pathlib import Path
import json,hashlib,shutil
P=Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
old=P/'failed_attempt1';old.mkdir(exist_ok=False)
for n in ['OneDoubleGrowthPort.lean','OneDoubleGrowthPortAudit.lean','build_source.py','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:
 shutil.copy2(P/n,old/n)
s=(P/'OneDoubleGrowthPort.lean').read_text()
a='''        rw [p1] at he
        exact he.trans (Nat.div_eq_of_lt (by omega))'''
b='''        change carry P (W - (i + 1)) = (P (i + 1) + carry P (W - (i + 2))) / 10 at he
        rw [p1] at he
        exact he.trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left ph2b 1) (by decide : 1 + 1 < 10)))'''
assert s.count(a)==1;t=s.replace(a,b)
au=(P/'OneDoubleGrowthPortAudit.lean').read_text()
aa=' := same_one_double_growth_port\n';bb=' := by\n  exact same_one_double_growth_port A P U V W i hA hP hWV hi hGrowA hGrowP hAP hPU hA0 hAi hAl hPi hPl hUpos\n'
assert au.count(aa)==1;av=au.replace(aa,bb)
(P/'OneDoubleGrowthPort.lean').write_text(t);(P/'OneDoubleGrowthPortAudit.lean').write_text(av)
(P/'SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'before_source':fp(s),'after_source':fp(t),'source_operation':{'before':a,'after':b},'audit_operation':{'before':aa,'after':bb},'before_audit':fp(au),'after_audit':fp(av),'public_type_unchanged':True,'audit_type_unchanged':True,'failure':'The first compile could not normalize the equivalent reflected successor index in the boundary carry quotient. Exact change fixes that index and uses the retained bit bound directly.','audit_correction':'Before any audit invocation, explicitly apply all public arguments to the unchanged exact public type.','initial_failed_compile_seconds':6.199923633001163,'native_successful_stages_repeated':0},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
assert t.replace(b,a)==s and av.replace(bb,aa)==au
print('Preserved failed compile and exact two proof-only inverses.')
