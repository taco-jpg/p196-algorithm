import P196.NeutralNineBoundaryClock.Data

/-! Actual last-defect carry transport across an odd neutral LEFT edge.
The shifted even normalization and neutral inverse grammar are existing
results.  This adapter retains the full physical crop and both actual
prefix carries, including a saturated all-nine target. -/
namespace NeutralNineBoundaryClock

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem aligned_one (A : List Nat) (x l h : Nat) :
    NeutralRunInverse.aligned (A++[x]) l h =
      NeutralRunInverse.aligned A l ((x+h)/10)++
        [(x+exitCarry A l)%10+(x+h)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

/-- The two carries are genuine normalization outputs.  The second scans
the actual preceding output block with the next original low inlet; it is
not an independently chosen boundary bit. -/
theorem odd_boundary_equations (P P' A : List Nat) (x r t : Nat)
    (hp : P=A++[x]++List.replicate r 9) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hc' : leftCarry P' (t+1)≤1) :
    let c := leftCarry P t
    let a := exitCarry A (tableFrame (t%76)).lowIn
    let B := NeutralRunInverse.aligned A (tableFrame (t%76)).lowIn
      ((x+(1-c))/10)
    let b := exitCarry B (nextLow t)
    x≤18 ∧ a≤1 ∧ b≤1 ∧
      (x+a)/10=c ∧
      (((x+a)%10+(x+(1-c))%10)+b)/10=leftCarry P' (t+1) := by
  let f := tableFrame (t%76)
  let c := leftCarry P t
  let j := exitCarry (P++[9,9]).reverse (1-c)
  let a := exitCarry A f.lowIn
  let B := NeutralRunInverse.aligned A f.lowIn ((x+(1-c))/10)
  let b := exitCarry B (nextLow t)
  change x≤18 ∧ a≤1 ∧ b≤1 ∧ (x+a)/10=c ∧
    (((x+a)%10+(x+(1-c))%10)+b)/10=leftCarry P' (t+1)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hQ : P++[9,9]=(A++[x])++List.replicate (r+2) 9 := by
    rw [hp]
    have hn : List.replicate r 9++[9,9]=List.replicate (r+2) 9 := by
      change List.replicate r 9++List.replicate 2 9=List.replicate (r+2) 9
      exact List.replicate_append_replicate
    simp only [List.append_assoc,hn]
  have hA : bounded A := by
    intro y hy
    exact h.1 y (by rw [hQ]; exact List.mem_append_left _ (List.mem_append_left _ hy))
  have hx : x≤18 := h.1 x (by rw [hQ]; simp)
  have ha : a≤1 := exit_bound A f.lowIn hf.lowIn hA
  have hc : c≤1 := exit_bound (P++[9,9]) f.lowIn hf.lowIn h.1
  have hxa : (x+a)/10≤1 := by omega
  have hlow : (x+a)/10=c := by
    change (x+a)/10=exitCarry (P++[9,9]) f.lowIn
    rw [hQ,exit_append,exit_append]
    change (x+a)/10=exitCarry (List.replicate (r+2) 9) ((x+a)/10)
    exact (nine_exit _ _ hxa).symm
  have hpre : exitCarry (A++[x]) f.lowIn=c := by
    rw [exit_append]
    exact hlow
  have hHlen : (highPrefix f j).length=0 := by
    have hn : ¬t%2=0 := by omega
    simpa only [if_neg hn] using high_prefix_length t j
  have hH : highPrefix f j=[] := List.length_eq_zero_iff.mp hHlen
  have hHL : f.highLeft0.length=0 := by
    have hn : ¬(t%76)%2=0 := by rw [parity76]; omega
    simpa only [if_neg hn] using (table_facts t).2.1
  have hR : f.highRight0.length=1 := by
    have hs : f.highLeft0.length+f.highRight0.length=1 := hf.highSum
    omega
  have hwin : window (P++[9,9]) f.lowIn (1-c) [9*(1-c)]
      (highPrefix f j) (List.replicate f.highRight0.length (9*c))=
        targetWord t P' := by
    simpa only [f,c,j,frameWindow,leftFrameAt,PeriodicCapGluing.leftFrame,
      highPrefix,ite_self,targetWord] using h.2.2.1
  rw [hH,hR] at hwin
  change window (P++[9,9]) f.lowIn (1-c) [9*(1-c)] [] [9*c]=targetWord t P' at hwin
  rw [hQ,odd_suffix_window (A++[x]) f.lowIn c (r+2) hc hpre,aligned_one] at hwin
  let y := (x+a)%10+(x+(1-c))%10
  change B++[y]++List.replicate (r+3) 9=targetWord t P' at hwin
  have hb : b≤1 := exit_bound B (nextLow t) (nextLow_bound t) (aligned_bounded _ _ _)
  have hy : y≤18 := by dsimp only [y]; omega
  have hlast : (y+b)/10≤1 := by omega
  have htarget := target_carry t P' hc'
  rw [← hwin,exit_append,exit_append] at htarget
  change exitCarry (List.replicate (r+3) 9) ((y+b)/10)=leftCarry P' (t+1) at htarget
  rw [nine_exit _ _ hlast] at htarget
  exact ⟨hx,ha,hb,hlow,htarget⟩

/-- If an actual odd edge keeps its neutral carry, its rightmost non-nine
lies at or beyond4 or14 in the corresponding carry band.  This covers the
odd steps of both fixed1001 and fixed0110 construction domains. -/
theorem odd_same_carry_defect (P P' A : List Nat) (x r t : Nat)
    (hp : P=A++[x]++List.replicate r 9) (hn : x≠9) (ho : t%2=1)
    (h : Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]))
    (hsame : leftCarry P' (t+1)=leftCarry P t) :
    (leftCarry P t=0 ∧ x≤4) ∨ (leftCarry P t=1 ∧ 14≤x) := by
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : leftCarry P t≤1 := exit_bound (P++[9,9]) _ hf.lowIn h.1
  have hc' : leftCarry P' (t+1)≤1 := by omega
  have heq := odd_boundary_equations P P' A x r t hp ho h hc'
  dsimp only at heq
  rw [hsame] at heq
  rcases heq with ⟨hx,ha,hb,hl,hr⟩
  have hcases : leftCarry P t=0 ∨ leftCarry P t=1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at hl hr hb
    exact Or.inl ⟨h0,by omega⟩
  · rw [h1] at hl hr hb
    exact Or.inr ⟨h1,by omega⟩

/-- An actual228-cap consequence.  The carry condition is required only
on the actual odd edges, with independent words at every phase and the
literal final227-to0 edge.  No fixed cap-width assumption is needed. -/
theorem left_caps_odd_same_carry_defect (P : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t x r : Nat) (A : List Nat) (ht : t<228) (ho : t%2=1)
    (hp : P t=A++[x]++List.replicate r 9) (hn : x≠9) :
    (leftCarry (P t) t=0 ∧ x≤4) ∨
      (leftCarry (P t) t=1 ∧ 14≤x) := by
  have hmod : ((t+1)%228)%76=(t+1)%76 :=
    Nat.mod_mod_of_dvd (t+1) (by decide : 76∣228)
  have hsame : leftCarry (P ((t+1)%228)) (t+1)=leftCarry (P t) t := by
    simpa only [leftCarry,hmod] using hC t ht ho
  exact odd_same_carry_defect (P t) (P ((t+1)%228)) A x r t hp hn ho
    (hL t ht) hsame

#print axioms odd_boundary_equations
#print axioms odd_same_carry_defect
#print axioms left_caps_odd_same_carry_defect
end NeutralNineBoundaryClock
