"""Generate Lean from recorded fixed queries; no inverse or guard execution."""
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent;q=json.loads((p/'queries.json').read_text())['queries'];fmt=lambda a:'['+','.join(fmt(x) if isinstance(x,list) else str(x) for x in a)+']'
raw=[r for x in q for r in x['old_guards']];good=[r['word'] for r in raw if r['lookup']==0];bad=[r['word'] for r in raw if r['lookup'] is None];assert len(q)==5 and len(raw)==19 and len(good)==18 and bad==[[10,5,18]]
s='''import P196Research13.BDeltaOneTenthProfiles

/-! Complementary thirteenth classification from five recorded queries.
The accepted original inverse and old W3 tree are reused. Exactly one
candidate is removed by that guard; the same surviving source has carry1.
All statements remain pending native verification. -/
namespace P196Research13.BDeltaOneThirteenthNongrowthProfiles
open Direct196Overflow Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection Agent124.FastPred
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

'''
s+='def twelfthNongrowthTargets : List (List Nat) :=\n  '+fmt([x['target'] for x in q])+'\n\n'
s+='def growthSources : List (List Nat) :=\n  '+fmt(good)+'\n\n'
s+='theorem thirteenth_pred_lookups :\n'+' ∧\n'.join('    pred2 '+fmt(x['target'])+' = '+fmt(x['pred2']) for x in q)+' := by\n  decide +kernel\n\n'
gs=[{'word':bad[0],'lookup':None}]+[r for r in raw if r['lookup']==0]
s+='theorem thirteenth_old_guard_lookups :\n'+' ∧\n'.join('    Agent124.CodeCert.lookupC Agent124.FwdW3.fset\n      (SevenColumn.Certificate.wordCode '+fmt(x['word'])+') = '+('none' if x['lookup'] is None else 'some 0') for x in gs)+' := by\n  decide +kernel\n\n'
s+='''theorem original_thirteen_prefix_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hguard : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3))
    (hp : wordPrefix (nextColumns q L) 3 ∈ twelfthNongrowthTargets) :
    DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 ∈ growthSources := by
  have hmem := longCompatible_mem_pred2
    (actual_longCompatible q L 3 ha (by decide) hL)
  have hsplit : wordPrefix q 3 ∈ growthSources ∨ wordPrefix q 3 = [10,5,18] := by
    simp only [twelfthNongrowthTargets,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp0 | hp1 | hp2 | hp3 | hp4
'''
for i,x in enumerate(q):
 proj='.2'*i+('.1' if i<4 else '')
 s+=f'    · rw [hp{i},thirteenth_pred_lookups{proj}] at hmem\n      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem\n      rcases hmem with '+' | '.join('h'+str(j) for j in range(len(x['pred2'])))+'\n'
 for j,a in enumerate(x['pred2']):s+=(f'      · exact Or.inr h{j}\n' if a==bad[0] else f'      · exact Or.inl (by simp [growthSources,h{j}])\n')
s+='''  have hsource : wordPrefix q 3 ∈ growthSources := by
    rcases hsplit with hs | hb
    · exact hs
    · unfold Agent124.Forward.Mem at hguard
      rw [hb,thirteenth_old_guard_lookups.1] at hguard
      exact False.elim (Bool.false_ne_true hguard)
  have hheads : ∀ p ∈ growthSources, p.getD 0 0 = 10 := by
    intro p hp
    simp only [growthSources,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with '''+' | '.join(['rfl']*18)+''' <;> rfl
  have hhead : q 0 = 10 :=
    (ZeroGapBWhole.prefix_value q 3 (wordPrefix q 3) rfl 0 (by decide)).trans
      (hheads _ hsource)
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have he := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,hhead] at he
  exact ⟨by omega,hsource⟩

theorem actual_thirteen_prefix_source (s L : Nat) (d : Nat → Nat)
    (hs : 100 ≤ s) (hcan : Canonical (orbit 196 s) d L)
    (hp : wordPrefix (nextColumns (columnSum d L) L) 3 ∈ twelfthNongrowthTargets) :
    DecimalDigits.carry (columnSum d L) L = 1 ∧
      wordPrefix (columnSum d L) 3 ∈ growthSources := by
  obtain ⟨hL,hguard⟩ := ForwardPrefix.late_prefix_mem s L d hcan hs
  exact original_thirteen_prefix_source (columnSum d L) L
    (NormalizationBridge.canonical_admissible _ _ _ hcan) hL hguard hp

#print axioms thirteenth_pred_lookups
#print axioms thirteenth_old_guard_lookups
#print axioms original_thirteen_prefix_source
#print axioms actual_thirteen_prefix_source
end P196Research13.BDeltaOneThirteenthNongrowthProfiles
'''
f=p/'BDeltaOneThirteenthNongrowthProfiles.lean.txt';f.write_text(s);print(json.dumps({'source':str(f),'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest(),'queries_rerun':0,'native_processes':0}))
