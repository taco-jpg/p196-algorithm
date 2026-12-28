from pathlib import Path
import json,re
P=Path(__file__).resolve().parent;m='OneSixNineFutureExclusion';name='future_one_six_excludes_nine'
oldp=Path('/workspace/scratch/audit-one-zero-low-future-exclusions-0001')
old=(oldp/'OneZeroLowFutureExclusions.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('private def bn')]
oldhead=json.loads((oldp/'PUBLIC_TYPES.json').read_text())['complete_source_header']
header=oldhead[:oldhead.index(' :\n    q (i+1)')].replace('theorem future_one_zero_low_exclusions','theorem '+name).replace('(hi : i+1<L)','(hi : i+2<L)')+' :\n    q (i+1)=6 → q (i+2)≠9'
privates='''private theorem bit_one_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega
private theorem bit_two_small (b : Nat) (hb : b≤1) : 2+b<10 := by omega
private theorem bit_six_small (b : Nat) (hb : b≤1) : 6+b<10 := by omega
private theorem bit_seven_small (b : Nat) (hb : b≤1) : 7+b<10 := by omega

private theorem finite_fourteen : ∀ (b c : Fin 2),
    (14+b.val)%10+(14+b.val+c.val)%10≤9 → b.val=0 := by decide

private theorem fourteen_small (b c : Nat) (hb : b≤1) (hc : c≤1)
    (hs : (14+b)%10+(14+b+c)%10≤9) : b=0 :=
  finite_fourteen ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hs

'''
proof=''' := by
  intro q6 q9
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=1 at hBi
  change carry B i=0 at hBl
  change carry C i=0 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := by omega
  have hi1 : i+1<L := by omega
  have hiB : i<L+1 := by omega
  have hi1B : i+1<L+1 := by omega
  have hi2B : i+2<L+1 := by omega
  have qbit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qh1 : carry q (L-(i+1))=0 := by
    have he := row_high q L (i+1) hq hi1
    simp only [Nat.add_assoc,q6] at he
    exact he.trans (Nat.div_eq_of_lt (bit_six_small _ qbit))
  have ql1 : carry q (i+1)=0 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i+2)=0 := by
    simpa only [Nat.add_assoc,q6,ql1] using row_low q (i+1)
  have bn1 : B (i+1)=7 := by
    simpa only [B,hqi,q6,ql1,qh1] using row_grow q L i hq hi1 hg
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have bcur := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have ci : C i=2+carry B ((L+1)-(i+1)) := by
    have he := row_ng B (L+1) i hB hiB hB0
    rw [hBi,hBl] at he
    rw [Nat.mod_eq_of_lt (bit_one_small _ bcur)] at he
    simpa only [C,←Nat.add_assoc,Nat.reduceAdd,Nat.reduceMod] using he
  have cl1 : carry C (i+1)=0 := by
    rw [row_low C i,ci,hCl,Nat.add_zero]
    exact Nat.div_eq_of_lt (bit_two_small _ bcur)
  have b2 := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have c2 := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have cn1 : C (i+1)=14+carry B ((L+1)-(i+2)) := by
    have he := row_ng B (L+1) (i+1) hB hi1B hB0
    simp only [Nat.add_assoc,bn1,bl1,Nat.add_zero] at he
    rw [Nat.mod_eq_of_lt (bit_seven_small _ b2)] at he
    simpa only [C,←Nat.add_assoc,Nat.reduceMod,Nat.reduceAdd] using he
  have small := hsmall (i+1) hi1B
  have ed := row_ng C (L+1) (i+1) hC hi1B hC0
  simp only [Nat.add_assoc,cn1,cl1,Nat.add_zero] at ed
  rw [ed] at small
  have bh2 : carry B ((L+1)-(i+2))=0 := fourteen_small _ _ b2 c2 (by simpa only [Nat.add_assoc] using small)
  have bn2 : B (i+2)=15+carry q (L-(i+2)) := by
    have he := row_grow q L (i+1) hq (by simpa only [Nat.add_assoc] using hi) hg
    simp only [Nat.add_assoc,q6,q9,ql2,Nat.add_zero] at he
    rw [Nat.mod_eq_of_lt (bit_six_small _ qbit)] at he
    simpa only [B,←Nat.add_assoc,Nat.reduceMod,Nat.reduceAdd] using he
  have eh := row_high B (L+1) (i+2) hB hi2B
  rw [bh2,bn2] at eh
  omega
'''
source='''import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneSixNineFutureExclusion
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+helpers+privates+header+proof+'\n#print axioms '+name+'\nend P196.Research.OneSixNineFutureExclusion\n'
oldaudit=(oldp/'OneZeroLowFutureExclusionsAudit.lean').read_text()
args=re.search(r'\.future_one_zero_low_exclusions (.*?)\n#print',oldaudit,re.S).group(1)
audit='''import OneSixNineFutureExclusion
namespace P196.Research.OneSixNineFutureExclusionAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.OneSixNineFutureExclusion.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.OneSixNineFutureExclusionAudit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name)},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Pure actual growing q / nongrowing B,C / digit-small D: q_i=B_i=1 with all three low carries0 and q_(i+1)=6 excludes q_(i+2)=9. No A/P/U premise.'},indent=2)+'\n')
runner=(oldp/'verify_three_stages.py').read_text().replace("module = 'OneZeroLowFutureExclusions'","module = '"+m+"'")
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode())}))
