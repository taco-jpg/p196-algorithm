"""Emit Lean from the saved eighteen query records; never rerun pred2/W3."""
from pathlib import Path
import json,hashlib

ROOT=Path(__file__).resolve().parent
data=json.loads((ROOT/'queries.json').read_text())['queries']
assert len(data)==18
targets=[q['target'] for q in data]
sources=list(dict.fromkeys(tuple(s) for q in data for s in q['pred2']))
assert len(sources)==28
assert all(g['lookup']==0 for q in data for g in q['old_guards'])
ng=[list(x) for x in sources if x[0]==5]
gr=[list(x) for x in sources if x[0]==9]
assert (len(ng),len(gr))==(17,11)
def word(xs):return '['+','.join(map(str,xs))+']'
def words(xs):return '['+','.join(word(x) for x in xs)+']'
def projection(i):return '.2'*i+('.1' if i<len(data)-1 else '')

s='''import P196Research13.BDeltaOneTenthProfiles

/-! Eighteen new inverses before the growing thirteenth prefix family.
The complete image/source relation is retained along with the actual carry.
All old guards survive. No additional late-history hypothesis is needed.
Pending native compilation, official replay and imported audits. -/
namespace P196Research13.BDeltaOneFourteenthGrowthProfiles
open Direct196Overflow Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection Agent124.FastPred
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

'''
for name,rows in [('thirteenthGrowthTargets',targets),('nongrowthSources',ng),('growthSources',gr)]:
 s+=f'def {name} : List (List Nat) :=\n  {words(rows)}\n\n'
pairs=[(q['target'],w) for q in data for w in q['pred2']]
s+='def sourceImagePairs : List (List Nat × List Nat) :=\n  ['+',\n   '.join('('+word(a)+','+word(b)+')' for a,b in pairs)+']\n\n'
s+='theorem fourteenth_growth_pred_lookups :\n    '+' ∧\n    '.join('pred2 '+word(q['target'])+' = '+words(q['pred2']) for q in data)+' := by\n  decide +kernel\n\n'
s+='theorem fourteenth_growth_old_guard_lookups :\n    '+' ∧\n    '.join('Agent124.CodeCert.lookupC Agent124.FwdW3.fset\n      (SevenColumn.Certificate.wordCode '+word(w)+') = some 0' for w in sources)+' := by\n  decide +kernel\n\n'
s+='''/-- The SAME physical source and its SAME image retain their table pair.
Head9 is classified using image head10, never from the source head alone. -/
theorem original_fourteen_growth_prefix_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : wordPrefix (nextColumns q L) 3 ∈ thirteenthGrowthTargets) :
    ((DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 ∈ nongrowthSources) ∨
     (DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 ∈ growthSources)) ∧
    (wordPrefix (nextColumns q L) 3,wordPrefix q 3) ∈ sourceImagePairs := by
  have hmem := longCompatible_mem_pred2
    (actual_longCompatible q L 3 ha (by decide) hL)
  have hpair : (wordPrefix (nextColumns q L) 3,wordPrefix q 3) ∈ sourceImagePairs := by
    simp only [thirteenthGrowthTargets,List.mem_cons,List.not_mem_nil,or_false] at hp
'''
s+='    rcases hp with '+' | '.join('hp'+str(i) for i in range(18))+'\n'
for i,q in enumerate(data):
 s+=f'    · rw [hp{i},fourteenth_growth_pred_lookups{projection(i)}] at hmem\n'
 if len(q['pred2'])==1:
  s+='      have hs := List.mem_singleton.mp hmem\n'
  s+=f'      simp [sourceImagePairs,hp{i},hs]\n'
 else:
  s+='      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem\n'
  s+='      rcases hmem with '+' | '.join('hs'+str(j) for j in range(len(q['pred2'])))+'\n'
  for j in range(len(q['pred2'])):s+=f'      · simp [sourceImagePairs,hp{i},hs{j}]\n'
s+='''  have hheads : thirteenthGrowthTargets.all (fun w => decide (w.getD 0 0 = 10)) = true := by
    decide +kernel
  have hout : nextColumns q L 0 = 10 := by
    have hh : (wordPrefix (nextColumns q L) 3).getD 0 0 = 10 :=
      of_decide_eq_true (List.all_eq_true.mp hheads _ hp)
    exact (ZeroGapBWhole.prefix_value (nextColumns q L) 3
      (wordPrefix (nextColumns q L) 3) rfl 0 (by decide)).trans hh
  have hsplit : wordPrefix q 3 ∈ nongrowthSources ∨ wordPrefix q 3 ∈ growthSources := by
    have hall : sourceImagePairs.all (fun p =>
        decide (p.2 ∈ nongrowthSources ∨ p.2 ∈ growthSources)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hpair)
  refine ⟨?_,hpair⟩
  rcases hsplit with hs | hs
  · have hall : nongrowthSources.all (fun w => decide (w.getD 0 0 = 5)) = true := by
      decide +kernel
    have hh : (wordPrefix q 3).getD 0 0 = 5 :=
      of_decide_eq_true (List.all_eq_true.mp hall _ hs)
    have h0 : q 0 = 5 :=
      (ZeroGapBWhole.prefix_value q 3 (wordPrefix q 3) rfl 0 (by decide)).trans hh
    exact Or.inl ⟨NormalizationBridge.outer_small_no_overflow q L ha (by omega),hs⟩
  · have hall : growthSources.all (fun w => decide (w.getD 0 0 = 9)) = true := by
      decide +kernel
    have hh : (wordPrefix q 3).getD 0 0 = 9 :=
      of_decide_eq_true (List.all_eq_true.mp hall _ hs)
    have h0 : q 0 = 9 :=
      (ZeroGapBWhole.prefix_value q 3 (wordPrefix q 3) rfl 0 (by decide)).trans hh
    -- Reuse the public original carry/emission argument underlying the
    -- already accepted private TenthProfiles helper, preserving hout.
    have hc1 : DecimalDigits.carry q L = 1 := by
      have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
      have hfull := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
      by_cases hc : DecimalDigits.carry q L = 0
      · have he := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
        have hz : DecimalDigits.carry q 0 = 0 := rfl
        simp only [h0,hz,hout,Nat.add_zero,Nat.sub_zero] at he
        omega
      · omega
    exact Or.inr ⟨hc1,hs⟩

#print axioms fourteenth_growth_pred_lookups
#print axioms fourteenth_growth_old_guard_lookups
#print axioms original_fourteen_growth_prefix_source
end P196Research13.BDeltaOneFourteenthGrowthProfiles
'''
out=ROOT/'BDeltaOneFourteenthGrowthProfiles.lean.txt';out.write_text(s)
print(json.dumps({'path':str(out),'bytes':out.stat().st_size,'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'pair_count':len(pairs),'nongrowth_sources':ng,'growth_sources':gr,'native_processes':0,'queries_rerun':0}))
