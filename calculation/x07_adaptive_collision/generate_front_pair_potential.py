#!/usr/bin/env python3
"""Export the exact integer candidate as ordinary kernel-reduced Lean data."""
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'
data = json.loads((ROOT/'front_pair_minimal_potential.json').read_text())
assert data['w'] == 7 and data['A'] == 17
table = data['potential_outer_near_far']
lines = [
'import P196.X07AdaptiveZeros.FrontPairJoint',
'',
'/-! The full integer potential for the outer/two-cell frontier model.',
'The search only proposed these integers. All 25,992 inequalities are',
'reduced by the Lean kernel below; no external computation is an axiom. -/',
'namespace X07AdaptiveZeros',
'set_option maxRecDepth 100000',
'set_option maxHeartbeats 20000000',
'',
'private def frontPairWidthTable : List (List (List Nat)) := [']
for i, plane in enumerate(table):
    lines.append('  [')
    for j, row in enumerate(plane):
        lines.append('    ['+','.join(map(str,row))+']'+(',' if j+1<len(plane) else ''))
    lines.append('  ]'+(',' if i+1<len(table) else ''))
lines += [
']',
'',
'def frontPairWidthPotential (a p f : Nat) : Nat :=',
'  (((frontPairWidthTable.getD (a-1) []).getD p []).getD f 0)',
'',
'private def FrontPairBudgetAt (a : Nat) : Prop :=',
'  ∀ p ∈ List.range 19, ∀ f ∈ List.range 19, ∀ d ∈ [0,1], ∀ e ∈ [0,1],',
'    let g := frontPairOuterCarry a d',
'    let t := frontPairStep g p f e',
'    7*frontPairErosion g p f e+',
'        frontPairWidthPotential (frontPairOuterNext a d) t.1 t.2≤',
'      frontPairWidthPotential a p f+17*g',
'']
for a in range(1,19):
    lines.append(f'private theorem budget_{a} : FrontPairBudgetAt {a} := by unfold FrontPairBudgetAt; decide')
lines += [
'',
'private theorem front_pair_budget_finite :',
'    ∀ a ∈ List.range 19, 0<a → FrontPairBudgetAt a := by',
'  intro a ha hpos',
'  simp only [List.range_succ, List.range_zero, List.mem_append,',
'    List.mem_singleton, List.not_mem_nil, false_or, or_assoc] at ha',
'  rcases ha with '+ ' | '.join(['rfl']*19),
'  · omega']
for a in range(1,19):
    lines.append(f'  · exact budget_{a}')
lines += [
'',
'theorem front_pair_width_potential_step (a p f d e : Nat)',
'    (ha : 0<a) (ha18 : a≤18) (hp : p≤18) (hf : f≤18)',
'    (hd : d≤1) (he : e≤1) :',
'    let g := frontPairOuterCarry a d',
'    let t := frontPairStep g p f e',
'    7*frontPairErosion g p f e+',
'        frontPairWidthPotential (frontPairOuterNext a d) t.1 t.2≤',
'      frontPairWidthPotential a p f+17*g := by',
'  exact front_pair_budget_finite a (by simp; omega) ha',
'    p (by simp; omega) f (by simp; omega)',
'    d (by simp; omega) e (by simp; omega)',
'',
'private theorem front_pair_potential_bound_finite :',
'    ∀ a ∈ List.range 19, ∀ p ∈ List.range 19, ∀ f ∈ List.range 19,',
'      frontPairWidthPotential a p f≤28 := by decide',
'',
'theorem front_pair_width_potential_bounded (a p f : Nat)',
'    (ha : a≤18) (hp : p≤18) (hf : f≤18) :',
'    frontPairWidthPotential a p f≤28 := by',
'  exact front_pair_potential_bound_finite a (by simp; omega)',
'    p (by simp; omega) f (by simp; omega)',
'',
'theorem front_pair_width_initial_values :',
'    frontPairWidthPotential 8 3 8=0 ∧',
'      frontPairWidthPotential 8 5 13=0 := by decide',
'',
'private theorem front_pair_consuming_finite :',
'    ∀ a ∈ List.range 10, ∀ p ∈ List.range 19, ∀ f ∈ List.range 19,',
'      ∀ e ∈ [0,1], (p+(f+e)/10)/10=1 →',
'        14≤frontPairWidthPotential a p f := by decide',
'',
'/-- If a nongrowth singleton is consumed at this boundary, the old',
'potential already pays its entire fourteen-unit gap cost. -/',
'theorem front_pair_width_consuming_potential (a p f e : Nat)',
'    (ha : a≤9) (hp : p≤18) (hf : f≤18) (he : e≤1)',
'    (hc : (p+(f+e)/10)/10=1) :',
'    14≤frontPairWidthPotential a p f := by',
'  exact front_pair_consuming_finite a (by simp; omega)',
'    p (by simp; omega) f (by simp; omega) e (by simp; omega) hc',
'',
'#print axioms front_pair_width_potential_step',
'#print axioms front_pair_width_potential_bounded',
'#print axioms front_pair_width_initial_values',
'#print axioms front_pair_width_consuming_potential',
'end X07AdaptiveZeros',
'']
out = LEAN_ROOT/'P196/X07AdaptiveZeros/FrontPairPotential.lean'
out.write_text('\n'.join(lines))
print(json.dumps({'path':str(out),'bytes':out.stat().st_size,'rows':18*19}))
