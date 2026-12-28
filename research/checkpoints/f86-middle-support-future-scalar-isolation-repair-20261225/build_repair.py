from pathlib import Path
import hashlib,json,re

root=Path(__file__).resolve().parent
original=Path('/workspace/scratch/root64-six-r92-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native')
source_path=original/'lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean'
audit_path=original/'lean/Audits/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean'
source=source_path.read_text()
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(name,b):
    b=b.encode() if isinstance(b,str) else b
    p=root/name;p.parent.mkdir(parents=True,exist_ok=True)
    assert not p.exists(),name
    p.write_bytes(b)
start=source.index('private theorem middle_future_scalar\n')
end=source.index('private theorem future_middle_data\n',start)
old=source[start:end]
header,old_body=old.split(' := by\n',1)
finish='''      rcases bit_cases qh21 hqh21 with hq | hq <;>
      rcases bit_cases bh21 hbh21 with hb | hb <;>
      rcases bit_cases ch20 hch20 with hc | hc <;>
      rcases bit_cases ch21 hch21 with hd | hd <;>
      subst qh21 bh21 ch20 ch21 qh20 b20 bh20 c19 c20 <;>
      simp_all
'''
body='''  have bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
    clear hqh21 hbh21 hch20 hch21 hqback hbback hcback hbe hce19 hce20 hd19 hd20
    omega
  constructor
  · intro h19
    subst q19
    refine ⟨?_, ?_, ?_⟩ <;>
      intro h20 <;>
      subst q20 <;>
'''+finish+'''  · intro h19
    subst q19
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h20 <;>
      subst q20 <;>
'''+finish
new=header+' := by\n'+body+'\n\n'
assert source.count(old)==1
repaired=source.replace(old,new,1)
assert repaired.replace(new,old,1)==source
module='MiddleFutureScalarIsolated'
public_header=header.removeprefix('private ')
standalone='import Std.Tactic.Omega\n\nnamespace P196.Research.MiddleFutureScalarIsolated\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n'+public_header+' := by\n'+body+'\n#print axioms middle_future_scalar\nend P196.Research.MiddleFutureScalarIsolated\n'
audit='import '+module+'\n\nnamespace P196.Research.MiddleFutureScalarIsolatedAudit\nopen P196.Research.MiddleFutureScalarIsolated\nset_option autoImplicit false\nset_option Elab.async false\n\n'+public_header.replace('theorem middle_future_scalar','theorem literal',1)+' :=\n  middle_future_scalar q19 q20 qh20 qh21 b20 bh20 bh21 c19 c20 ch20 ch21\n    hqh21 hbh21 hch20 hch21 hqback hbback hcback hbe hce19 hce20 hd19 hd20\n#print axioms literal\nend P196.Research.MiddleFutureScalarIsolatedAudit\n'
save('history/ORIGINAL_MIDDLE_SOURCE.lean',source)
save('history/ORIGINAL_FULL_TYPE_AUDIT.lean',audit_path.read_bytes())
save('history/ORIGINAL_COMPILE.log',(original/'evidence/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.compile.log').read_bytes())
save(module+'.lean',standalone)
save(module+'Audit.lean',audit)
save('draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt',repaired)
save('draft/FullTypeAudit.lean.txt',audit_path.read_bytes())
delta={'schema':1,'status':'UNCOMPILED_TARGETED_PRIVATE_PROOF_REPAIR','observation':'The actual original compile emitted only INTERNAL PANIC: out of memory at 409.262895451 seconds. No declaration or internal tactic locator exists.','cost_hypothesis':'middle_future_scalar repeatedly presents unrelated quotient and remainder hypotheses to 24 omega calls. The replacement eliminates q19/q20 only in their negative branches, splits the four carry bits, and reduces the resulting closed constraints.','original_source':pin(source.encode()),'current_source':pin(repaired.encode()),'unchanged_audit':pin(audit_path.read_bytes()),'declaration':'middle_future_scalar','header_unchanged':True,'entire_prefix_suffix_unchanged':True,'public_proof_unchanged':True,'public_type_unchanged':True,'operations':[{'before':old,'after':new,'before_pin':pin(old.encode()),'after_pin':pin(new.encode())}],'native_failure_scope':'First target compile only; targets=[], no object/replay/audit; original acquisition belongs to Root.','full_consumer_compiled':False,'resource_limits_unchanged':True,'scope':'One private proof body only. No claim that this declaration was the measured OOM hotspot.'}
save('EXACT_PRIVATE_PROOF_DELTA.json',json.dumps(delta,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'source':delta['current_source'],'old_declaration':delta['operations'][0]['before_pin'],'new_declaration':delta['operations'][0]['after_pin'],'standalone':pin(standalone.encode()),'audit':pin(audit.encode())}))
