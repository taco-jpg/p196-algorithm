from pathlib import Path
import json,re
P=Path(__file__).resolve().parent;m='OneEightExcludesTwo';name='future_one_eight_excludes_two'
oldp=Path('/home/agent/audit-one-eight-one-future-frames-0001');old=(oldp/'OneEightOneFutureFrames.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('set_option synthInstance.maxSize 4096 in')]
header=old[old.index('theorem future_one_eight_one_double_nine'):old.index(' := by\n  let B')]
header=header[:header.index(' (h1 : q (i+2)=1)')]+''' :
    q (i+2)≠2'''
header=header.replace('theorem future_one_eight_one_double_nine','theorem '+name)
proof=(oldp/'PREFIX_PROOF.lean.txt').read_text().split('  have bb3 :=',1)[0]
proof=proof.replace(' := by\n',' := by\n  intro h1\n',1).replace('have bn2 : B (i+2)=9','have bn2 : B (i+2)=10')
proof=proof.replace('Nat.div_eq_of_lt (bit_one_small _ qb3)','Nat.div_eq_of_lt (bit_two_small _ qb3)')
proof+='''  have bl2 : carry B (i+2)=0 := by simpa only [Nat.add_assoc,bn1,bl1] using row_low B (i+1)
  have cl2 : carry C (i+2)=0 := by simpa only [Nat.add_assoc,c1,cl1] using row_low C (i+1)
  have bb3 := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
  have cb3 := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
  have cn2 : C (i+2)=carry B ((L+1)-(i+3)) := by
    have he := row_ng B (L+1) (i+2) hB hi2B hB0
    simp only [Nat.add_assoc,bn2,bl2,Nat.add_zero,Nat.reduceMod,Nat.zero_add] at he
    have rem : (10+carry B ((L+1)-(i+3)))%10=carry B ((L+1)-(i+3)) := by omega
    simpa only [C,rem] using he
  have high := row_high C (L+1) (i+2) hC hi2B
  simp only [Nat.add_assoc,Nat.reduceAdd] at high
  rw [ch2,cn2] at high
  omega
'''
head='''import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneEightExcludesTwo
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
source=head+helpers+header+proof+'\n#print axioms '+name+'\nend P196.Research.OneEightExcludesTwo\n'
args='q L i hq hB hg hB0 hC0 hsmall hi hqi hql hBi hBl hCl h8'
audit='''import OneEightExcludesTwo
namespace P196.Research.OneEightExcludesTwoAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.OneEightExcludesTwo.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.OneEightExcludesTwoAudit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name)},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Pure same q/B/C/D history: q=B=1, zero low q/B/C, and next q=8 exclude the following q=2 under the actual growing/nongrowing/smallness hypotheses.'},indent=2)+'\n')
runner=(oldp/'verify_three_stages.py').read_text().replace("module = 'OneEightOneFutureFrames'","module = '"+m+"'")
assert runner.count('len(groups)==4')==1;runner=runner.replace('len(groups)==4','len(groups)==2');(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode())}))
