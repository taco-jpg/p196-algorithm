from pathlib import Path
import json
P=Path(__file__).resolve().parent;old=Path('/home/agent/audit-one-eight-one-future-frames-0001');m='OneDoubleNineFutureStep';name='future_one_double_nine_step_unrestricted_low'
s=(old/'OneEightOneFutureFrames.lean').read_text()
private=s[s.index('private theorem row_bit'):s.index('theorem future_one_eight_one_double_nine')]
block=s[s.index('theorem future_one_double_nine_step\n'):s.index('\n#print axioms future_one_eight_one_double_nine')]
oldheader,proof=block.split(' := by',1)
header=oldheader.replace('theorem future_one_double_nine_step','theorem '+name).replace(' (hql : carry q i=0)','')
before='  have ql1 : carry q (i+1)=0 := by rw [row_low q i,hqi,hql]'
after='''  have qlow_bound := row_bit q L i hq (by omega)
  have ql1 : carry q (i+1)=0 := by
    rw [row_low q i,hqi]
    exact Nat.div_eq_of_lt (bit_one_small _ qlow_bound)'''
assert proof.count(before)==1;proof=proof.replace(before,after)
source='''import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneDoubleNineFutureStep
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+private+header+' := by'+proof+'\n#print axioms '+name+'\nend P196.Research.OneDoubleNineFutureStep\n'
args='q L i hq hB hg hB0 hC0 hsmall hi hqi hBi hCi hBl hCl hBh hCh'
audit='''import OneDoubleNineFutureStep
namespace P196.Research.OneDoubleNineFutureStepAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.OneDoubleNineFutureStep.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.OneDoubleNineFutureStepAudit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name)},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'status':'UNCOMPILED_PREPARATION','scope':'Actual growing q and non-growing B/C, digit-small D, q_i=1 and double-nine B/C frame imply nextq8or17 and the next double-nine B/C frame, with no lowq_i=0 premise. The q_i=1 condition is not retained, so no unconditional propagation is claimed.'},indent=2)+'\n')
(P/'EXACT_GENERALIZATION.json').write_text(json.dumps({'schema':1,'baseline_source':str(old/'OneEightOneFutureFrames.lean'),'baseline_public_header':oldheader,'current_public_header':header,'removed_premise':'hql : carry q i=0','before':before,'after':after,'reason':'Admissibility bounds carry q i by1; therefore q_i=1 already forces next lowcarry0. All remaining proof text is exact.'},indent=2)+'\n')
runner=(old/'verify_three_stages.py').read_text().replace("module = 'OneEightOneFutureFrames'","module = '"+m+"'").replace('len(groups)==4','len(groups)==2')
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode())}))
