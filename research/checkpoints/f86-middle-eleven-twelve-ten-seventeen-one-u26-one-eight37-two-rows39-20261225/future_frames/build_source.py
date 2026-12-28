from pathlib import Path
import json
P=Path(__file__).resolve().parent;m='OneEightOneFutureFrames'
oldp=Path('/workspace/scratch/audit-one-zero-low-future-exclusions-0001');old=(oldp/'OneZeroLowFutureExclusions.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('private def bn')]
common='''    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
'''
frame=lambda j:'''carry q ('''+j+''')=0 ∧ nextColumns q L ('''+j+''')=9 ∧
    nextColumns (nextColumns q L) (L+1) ('''+j+''')=9 ∧
    carry (nextColumns q L) ('''+j+''')=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ('''+j+''')=0'''
h1='''theorem future_one_eight_one_double_nine
'''+common+'''    (hi : i+2<L) (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=1) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (h8 : q (i+1)=8) (h1 : q (i+2)=1) :
    '''+frame('i+2')+''' ∧
    carry (nextColumns q L) ((L+1)-(i+3))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+3))=1'''
h2='''theorem future_one_double_nine_step
'''+common+'''    (hi : i+1<L) (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    (q (i+1)=8 ∨ q (i+1)=17) ∧
    '''+frame('i+1')+''' ∧
    carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1'''
privates='''private theorem bit_one_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega
private theorem bit_two_small (b : Nat) (hb : b≤1) : 2+b<10 := by omega
private theorem bit_eight_small (b : Nat) (hb : b≤1) : 8+b<10 := by omega
private theorem nine_high_one (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega

private theorem finite_prefix : ∀ (b c : Fin 2),
    let x := 9+(9+b.val)%10
    x%10+(x+c.val)%10≤9 → b.val=1 ∧ c.val=1 ∧ x=9 := by decide

private theorem prefix_small (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (he : x=9+(9+b)%10) (hs : x%10+(x+c)%10≤9) : b=1 ∧ c=1 ∧ x=9 := by
  subst x
  exact finite_prefix ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hs

set_option synthInstance.maxSize 4096 in
private theorem finite_pair : ∀ (b : Fin 12) (d e : Fin 2),
    let c := b.val%10+(b.val+d.val)%10
    (b.val+d.val)/10=1 → (c+e.val)/10=1 →
    c%10+(c+e.val)%10≤9 → b.val=9 ∧ c=9 ∧ d.val=1 ∧ e.val=1 := by
  dsimp only
  decide

private theorem small_pair (b c d e : Nat) (hb : b≤11) (hd : d≤1) (he : e≤1)
    (ec : c=b%10+(b+d)%10) (hB : (b+d)/10=1) (hC : (c+e)/10=1)
    (hs : c%10+(c+e)%10≤9) : b=9 ∧ c=9 ∧ d=1 ∧ e=1 := by
  subst c
  exact finite_pair ⟨b,Nat.lt_succ_of_le hb⟩ ⟨d,Nat.lt_succ_of_le hd⟩ ⟨e,Nat.lt_succ_of_le he⟩ hB hC hs

private theorem finite_q_port : ∀ (q : Fin 19) (a : Fin 2),
    q.val%10+1+(q.val+a.val)/10=9 → q.val=8 ∨ q.val=17 := by decide

private theorem q_port (q a : Nat) (hq : q≤18) (ha : a≤1)
    (he : q%10+1+(q+a)/10=9) : q=8 ∨ q=17 :=
  finite_q_port ⟨q,Nat.lt_succ_of_le hq⟩ ⟨a,Nat.lt_succ_of_le ha⟩ he

'''
head='''import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneEightOneFutureFrames
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
source=head+helpers+privates+h1+(P/'PREFIX_PROOF.lean.txt').read_text()+'\n'+h2+(P/'STEP_PROOF.lean.txt').read_text()+'\n#print axioms future_one_eight_one_double_nine\n#print axioms future_one_double_nine_step\nend P196.Research.OneEightOneFutureFrames\n'
args1='q L i hq hB hg hB0 hC0 hsmall hi hqi hql hBi hBl hCl h8 h1'
args2='q L i hq hB hg hB0 hC0 hsmall hi hqi hql hBi hCi hBl hCl hBh hCh'
audit='''import OneEightOneFutureFrames
namespace P196.Research.OneEightOneFutureFramesAudit
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
'''
for h,args,name in [(h1,args1,'future_one_eight_one_double_nine'),(h2,args2,'future_one_double_nine_step')]:audit+=h.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.OneEightOneFutureFrames.'+name+' '+args+'\n#print axioms audit_'+name+'\n\n'
audit+='end P196.Research.OneEightOneFutureFramesAudit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_headers':[h1,h2],'complete_literal_audit_headers':[h1.replace('theorem future_one_eight_one_double_nine','theorem audit_future_one_eight_one_double_nine'),h2.replace('theorem future_one_double_nine_step','theorem audit_future_one_double_nine_step')]},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Pure actual q/B/C/D history. The 1,8,1 sequence from q=B=1 and zero low carries reaches a double-nine B/C frame. From that frame at q=1, the next q is8 or17 and the B/C double-nine frame is retained. The q=1 antecedent is not automatically retained, so no unconditional invariant is asserted.'},indent=2)+'\n')
runner=(oldp/'verify_three_stages.py').read_text().replace("module = 'OneZeroLowFutureExclusions'","module = '"+m+"'")
assert runner.count('len(groups)==2')==1
runner=runner.replace('len(groups)==2','len(groups)==4')
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'public_theorems':2,'required_axiom_groups':4}))
