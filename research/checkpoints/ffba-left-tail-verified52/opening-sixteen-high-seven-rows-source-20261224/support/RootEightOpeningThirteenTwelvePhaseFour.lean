import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront
import Lean.PrivateName

/-! A same-word phase4/3/2 peel in the phase7 thirteen/twelve arm.
The full residuals retain terminal10 and terminal16. No carry is chosen
independently of its actual tail, and every earlier opening field remains. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningThirteenTwelvePhaseFour
open PhaseFourFiveComplete PhaseTwoThreeComplete

macro "ffba_opening_phase4_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

macro "ffba_opening_phase3_aligned_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront
    `UniformCapLeftTailDynamics.OpeningThirteenTwelve.aligned_head_with_ports))

abbrev PhaseFourCellRows (v t w : Nat) : Prop :=
  (v=2 ∧ t=3 ∧ (w=1 ∨ w=10)) ∨
  (v=2 ∧ t=7 ∧ (w=5 ∨ w=14)) ∨
  (v=6 ∧ t=13 ∧ (w=7 ∨ w=16))

abbrev PhaseThreeCellRows (v t w r c : Nat) : Prop :=
  (v=2 ∧ t=3 ∧ w=1 ∧ r=10 ∧ c=0) ∨
  (v=2 ∧ t=3 ∧ w=10 ∧ r=14 ∧ c=1) ∨
  (v=2 ∧ t=7 ∧ w=5 ∧ r=12 ∧ c=0) ∨
  (v=2 ∧ t=7 ∧ w=14 ∧ r=16 ∧ c=1) ∨
  (v=6 ∧ t=13 ∧ w=7 ∧ r=13 ∧ c=0) ∨
  (v=6 ∧ t=13 ∧ w=16 ∧ r=17 ∧ c=1)

abbrev PhaseTwoCellRows (x r s c : Nat) : Prop :=
  (x=6 ∧ r=10 ∧ (s=4 ∨ s=13)) ∨
  (x=6 ∧ r=14 ∧ (s=8 ∨ s=17)) ∨
  (x=6 ∧ r=12 ∧ (s=6 ∨ s=15)) ∨
  (x=6 ∧ r=16 ∧ s=9 ∧ c=1) ∨
  (x=8 ∧ r=13 ∧ (s=5 ∨ s=14)) ∨
  (x=8 ∧ r=17 ∧ ((s=9 ∧ c=0) ∨ s=18))

abbrev FourOpeningRows (a b m n t p c : Nat) : Prop :=
  (a=7 ∧ b=3 ∧ m=6 ∧ n=6 ∧ t=3 ∧ p=3 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ m=6 ∧ n=15 ∧ t=3 ∧ p=7 ∧ c=1) ∨
  (a=7 ∧ b=3 ∧ m=15 ∧ n=6 ∧ t=7 ∧ p=13 ∧ c=0) ∨
  (a=16 ∧ b=7 ∧ m=6 ∧ n=15 ∧ t=13 ∧ p=7 ∧ c=0)

private theorem phase4_residual_cons
    (C : List Nat) (w v : Nat) (hv : v/10=0) :
    phase4Residual (w::C) v=
      (w%10+(v+(w+exitCarry C.reverse 1)/10)%10)::
        phase4Residual C w := by
  have hrev : exitCarry (w::C).reverse 1=
      (w+exitCarry C.reverse 1)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hhi : (digits (w::C).reverse 1).reverse=
      (w+exitCarry C.reverse 1)%10::(digits C.reverse 1).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase4Residual,hrev,hhi,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,hv,Nat.add_zero]

private theorem phase4_following_head_bounds
    (C : List Nat) (w : Nat) (hC : bounded C) :
    ((w=5 ∨ w=14) → (phase4Residual C w).headD 0≤15) ∧
      ((w=7 ∨ w=16) → 6≤(phase4Residual C w).headD 0) := by
  cases C with
  | nil =>
    constructor
    · intro hw
      rcases hw with rfl|rfl <;> simp [phase4Residual,digits,exitCarry]
    · intro hw
      rcases hw with rfl|rfl <;> simp [phase4Residual,digits,exitCarry]
  | cons z L =>
    have hc : exitCarry (z::L).reverse 1≤1 :=
      exit_bound (z::L).reverse 1 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    have hdigit : (z+w/10)%10<10 := Nat.mod_lt _ (by decide)
    constructor
    · intro hw
      have hpad : (w+exitCarry (z::L).reverse 1)%10≤6 := by
        rcases hw with rfl|rfl <;> omega
      change (z+w/10)%10+(w+exitCarry (z::L).reverse 1)%10≤15
      omega
    · intro hw
      have hpad : 6≤(w+exitCarry (z::L).reverse 1)%10 := by
        rcases hw with rfl|rfl <;> omega
      change 6≤(z+w/10)%10+(w+exitCarry (z::L).reverse 1)%10
      omega

/-- The complete phase4 word fixes its next source cell and retains the
actual terminal10 after peeling it. Its following head removes two
previous opening alternatives without a separate carry choice. -/
theorem phase4_opening_next_cell
    (C J : List Nat) (v t p : Nat) (hC : bounded C)
    (hfront : (v=2 ∧ (t=3 ∨ t=7)) ∨ (v=6 ∧ t=13))
    (hfull : phase4Residual C v=(t::p::J)++[10]) :
    ∃ w C1, bounded C1 ∧ C1≠[] ∧ C=w::C1 ∧
      PhaseFourCellRows v t w ∧
      phase4Residual C1 w=(p::J)++[10] ∧
      exitCarry C 0=exitCarry C1 (w/10) ∧
      exitCarry C.reverse 1=(w+exitCarry C1.reverse 1)/10 ∧
      (t=7 → p≤15) ∧ (t=13 → 6≤p) := by
  have hv : v/10=0 := by
    rcases hfront with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  cases C with
  | nil =>
    have hlen := congrArg List.length hfull
    simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons w C1 =>
    have hw18 : w≤18 := hC w List.mem_cons_self
    have hC1 : bounded C1 := by
      intro y hy
      exact hC y (List.mem_cons_of_mem w hy)
    let c := exitCarry C1.reverse 1
    have hc : c≤1 := exit_bound C1.reverse 1 (by decide)
      (fun y hy => hC1 y (List.mem_reverse.mp hy))
    have hq : (w+c)/10≤1 := by omega
    have hraw := phase4_residual_cons C1 w v hv
    have hcell : w%10+(v+(w+c)/10)%10=t := by
      have he := congrArg (fun W : List Nat => W.headD 0) hfull
      simpa only [hraw,List.cons_append,List.headD_cons,c] using he
    have hrow : PhaseFourCellRows v t w := by
      rcases hfront with ⟨rfl,ht⟩|⟨rfl,rfl⟩
      · have hmod : (2+(w+c)/10)%10=2+(w+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hcell
        rcases ht with rfl|rfl
        · have hw := ffba_opening_phase4_preimage w c 1 hw18 hc (by decide)
            (Or.inl (by omega))
          exact Or.inl ⟨rfl,rfl,hw⟩
        · have hw := ffba_opening_phase4_preimage w c 5 hw18 hc (by decide)
            (Or.inl (by omega))
          exact Or.inr (Or.inl ⟨rfl,rfl,hw⟩)
      · have hmod : (6+(w+c)/10)%10=6+(w+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hcell
        have hw := ffba_opening_phase4_preimage w c 7 hw18 hc (by decide)
          (Or.inl (by omega))
        exact Or.inr (Or.inr ⟨rfl,rfl,hw⟩)
    have hrest : phase4Residual C1 w=(p::J)++[10] := by
      have he := congrArg List.tail hfull
      simpa only [hraw,List.cons_append,List.tail_cons] using he
    have hC1ne : C1≠[] := by
      intro hn
      have hlen := congrArg List.length hrest
      rw [hn] at hlen
      simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    have hb := phase4_following_head_bounds C1 w hC1
    have h7 : t=7 → p≤15 := by
      intro ht
      have hw : w=5 ∨ w=14 := by
        rcases hrow with h|h|h
        · omega
        · exact h.2.2
        · omega
      have he := hb.1 hw
      simpa only [hrest,List.cons_append,List.headD_cons] using he
    have h13 : t=13 → 6≤p := by
      intro ht
      have hw : w=7 ∨ w=16 := by
        rcases hrow with h|h|h
        · omega
        · omega
        · exact h.2.2
      have he := hb.2 hw
      simpa only [hrest,List.cons_append,List.headD_cons] using he
    exact ⟨w,C1,hC1,hC1ne,rfl,hrow,hrest,
      by simp only [exitCarry,Nat.add_zero],
      by simp only [List.reverse_cons,exit_append,exitCarry],h7,h13⟩

private theorem phase3_fixed_cell_with_tail
    (D C1 : List Nat) (w r c : Nat) (hD : bounded D) (hC1ne : C1≠[])
    (hDf : exitCarry D 1=1) (hDr : exitCarry D.reverse 1=1)
    (hr18 : r≤18) (hc : c≤1) (hq : (r+c)/10=1)
    (hcell : (r+1)%10+(r+c)%10=w) (hne : w≠9)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned D 1 1=w::C1) :
    ∃ D1, bounded D1 ∧ D1≠[] ∧ D=r::D1 ∧
      exitCarry D1.reverse 1=c ∧ exitCarry D1 1=1 ∧
      C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 := by
  obtain ⟨D1,hD1,hword,hD1r,hD1f,hrest⟩ :=
    ffba_opening_phase3_aligned_head D C1 1 1 w r c hD (by decide)
      hDf hDr hr18 hc hq hcell hne hmap
  have hlow : (r+1)/10=1 := by omega
  have hf : exitCarry D1 1=1 := by simpa only [hlow] using hD1f
  have hrest' : C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 := by
    simpa only [hlow] using hrest
  have hD1ne : D1≠[] := by
    intro hn
    apply hC1ne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left] using hrest'
  exact ⟨D1,hD1,hD1ne,hword,hD1r,hf,hrest'⟩

/-- The same aligned phase3 tail fixes a correlated source cell and its
actual reverse inlet1 carry. Its entire remaining aligned word is kept. -/
theorem phase3_opening_next_cell
    (D C1 : List Nat) (v t w : Nat) (hD : bounded D) (hC1ne : C1≠[])
    (hDf : exitCarry D 1=1) (hDr : exitCarry D.reverse 1=1)
    (hfront : PhaseFourCellRows v t w)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned D 1 1=w::C1) :
    ∃ r D1, bounded D1 ∧ D1≠[] ∧ D=r::D1 ∧
      PhaseThreeCellRows v t w r (exitCarry D1.reverse 1) ∧
      exitCarry D1 1=1 ∧
      C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 := by
  rcases hfront with ⟨rfl,rfl,hw⟩|⟨rfl,rfl,hw⟩|⟨rfl,rfl,hw⟩
  · rcases hw with rfl|rfl
    · obtain ⟨D1,hD1,hD1ne,hword,hcarry,hf,hrest⟩ :=
        phase3_fixed_cell_with_tail D C1 1 10 0 hD hC1ne hDf hDr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      exact ⟨10,D1,hD1,hD1ne,hword,
        Or.inl ⟨rfl,rfl,rfl,rfl,hcarry⟩,hf,hrest⟩
    · obtain ⟨D1,hD1,hD1ne,hword,hcarry,hf,hrest⟩ :=
        phase3_fixed_cell_with_tail D C1 10 14 1 hD hC1ne hDf hDr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      exact ⟨14,D1,hD1,hD1ne,hword,
        Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hcarry⟩),hf,hrest⟩
  · rcases hw with rfl|rfl
    · obtain ⟨D1,hD1,hD1ne,hword,hcarry,hf,hrest⟩ :=
        phase3_fixed_cell_with_tail D C1 5 12 0 hD hC1ne hDf hDr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      exact ⟨12,D1,hD1,hD1ne,hword,
        Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hcarry⟩)),hf,hrest⟩
    · obtain ⟨D1,hD1,hD1ne,hword,hcarry,hf,hrest⟩ :=
        phase3_fixed_cell_with_tail D C1 14 16 1 hD hC1ne hDf hDr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      exact ⟨16,D1,hD1,hD1ne,hword,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hcarry⟩))),hf,hrest⟩
  · rcases hw with rfl|rfl
    · obtain ⟨D1,hD1,hD1ne,hword,hcarry,hf,hrest⟩ :=
        phase3_fixed_cell_with_tail D C1 7 13 0 hD hC1ne hDf hDr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      exact ⟨13,D1,hD1,hD1ne,hword,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hcarry⟩)))),hf,hrest⟩
    · obtain ⟨D1,hD1,hD1ne,hword,hcarry,hf,hrest⟩ :=
        phase3_fixed_cell_with_tail D C1 16 17 1 hD hC1ne hDf hDr
          (by decide) (by decide) (by decide) (by decide) (by decide) hmap
      exact ⟨17,D1,hD1,hD1ne,hword,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hcarry⟩)))),hf,hrest⟩

private theorem phase2_residual_cons
    (E : List Nat) (s x : Nat) (hx : x/10=0) :
    phase2Residual (s::E) x=
      (s%10+(x+(s+exitCarry E.reverse 0)/10)%10)::
        phase2Residual E s := by
  have hrev : exitCarry (s::E).reverse 0=
      (s+exitCarry E.reverse 0)/10 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hhi : (digits (s::E).reverse 0).reverse=
      (s+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase2Residual,hrev,hhi,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,hx,Nat.add_zero]

/-- Pull the same phase3 second cell back through the complete phase2
residual. The exceptional9 cases keep their true reverse inlet0 carry. -/
theorem phase2_opening_next_cell
    (E D1 : List Nat) (x r : Nat) (hE : bounded E) (hD1ne : D1≠[])
    (hfront : (x=6 ∧ (r=10 ∨ r=14 ∨ r=12 ∨ r=16)) ∨
      (x=8 ∧ (r=13 ∨ r=17)))
    (hfull : phase2Residual E x=(r::D1)++[16]) :
    ∃ s E1, bounded E1 ∧ E1≠[] ∧ E=s::E1 ∧
      PhaseTwoCellRows x r s (exitCarry E1.reverse 0) ∧
      phase2Residual E1 s=D1++[16] ∧
      exitCarry E 0=exitCarry E1 (s/10) ∧
      exitCarry E.reverse 0=(s+exitCarry E1.reverse 0)/10 := by
  have hx : x/10=0 := by
    rcases hfront with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  cases E with
  | nil =>
    have hlen := congrArg List.length hfull
    simp only [phase2Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons s E1 =>
    have hs18 : s≤18 := hE s List.mem_cons_self
    have hE1 : bounded E1 := by
      intro y hy
      exact hE y (List.mem_cons_of_mem s hy)
    let c := exitCarry E1.reverse 0
    have hc : c≤1 := exit_bound E1.reverse 0 (by decide)
      (fun y hy => hE1 y (List.mem_reverse.mp hy))
    have hq : (s+c)/10≤1 := by omega
    have hraw := phase2_residual_cons E1 s x hx
    have hcell : s%10+(x+(s+c)/10)%10=r := by
      have he := congrArg (fun W : List Nat => W.headD 0) hfull
      simpa only [hraw,List.cons_append,List.headD_cons,c] using he
    have hrow : PhaseTwoCellRows x r s c := by
      rcases hfront with ⟨rfl,hr⟩|⟨rfl,hr⟩
      · have hmod : (6+(s+c)/10)%10=6+(s+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hcell
        rcases hr with rfl|rfl|rfl|rfl
        · have hs := ffba_opening_phase4_preimage s c 4 hs18 hc (by decide)
            (Or.inl (by omega))
          exact Or.inl ⟨rfl,rfl,hs⟩
        · have hs := ffba_opening_phase4_preimage s c 8 hs18 hc (by decide)
            (Or.inl (by omega))
          exact Or.inr (Or.inl ⟨rfl,rfl,hs⟩)
        · have hs := ffba_opening_phase4_preimage s c 6 hs18 hc (by decide)
            (Or.inl (by omega))
          exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hs⟩))
        · have hs9 : s=9 := by
            by_cases hsmall : s<10
            · rw [Nat.mod_eq_of_lt hsmall] at hcell
              omega
            · have hsge : 10≤s := by omega
              have hrem : s%10=s-10 :=
                (Nat.mod_eq_sub_mod hsge).trans (Nat.mod_eq_of_lt (by omega))
              rw [hrem] at hcell
              omega
          have hc1 : c=1 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hs9,hc1⟩)))
      · have hmod : (8+(s+c)/10)%10=8+(s+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hcell
        rcases hr with rfl|rfl
        · have hs := ffba_opening_phase4_preimage s c 5 hs18 hc (by decide)
            (Or.inl (by omega))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hs⟩))))
        · have hs : (s=9 ∧ c=0) ∨ s=18 := by
            by_cases hsmall : s<10
            · rw [Nat.mod_eq_of_lt hsmall] at hcell
              have hs9 : s=9 := by omega
              have hc0 : c=0 := by omega
              exact Or.inl ⟨hs9,hc0⟩
            · have hsge : 10≤s := by omega
              have hrem : s%10=s-10 :=
                (Nat.mod_eq_sub_mod hsge).trans (Nat.mod_eq_of_lt (by omega))
              rw [hrem] at hcell
              exact Or.inr (by omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hs⟩))))
    have hrest : phase2Residual E1 s=D1++[16] := by
      have he := congrArg List.tail hfull
      simpa only [hraw,List.cons_append,List.tail_cons] using he
    have hE1ne : E1≠[] := by
      intro hn
      have hlen := congrArg List.length hrest
      rw [hn] at hlen
      cases D1 with
      | nil => exact hD1ne rfl
      | cons d L =>
        simp only [phase2Residual,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.length_cons,List.length_nil,List.length_append] at hlen
        omega
    exact ⟨s,E1,hE1,hE1ne,rfl,hrow,hrest,
      by simp only [exitCarry,Nat.add_zero],
      by simp only [List.reverse_cons,exit_append,exitCarry]⟩

private theorem four_rows_of_following_bounds
    (a b m n t p c : Nat)
    (h : OpeningThirteenTwelve.SixFronts a b m n t p c)
    (h7 : t=7 → p≤15) (h13 : t=13 → 6≤p) :
    FourOpeningRows a b m n t p c := by
  rcases h with h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have ht : t=7 := h.2.2.2.2.1
    have hp : p=17 := h.2.2.2.2.2.1
    have hb := h7 ht
    omega
  · have ht : t=13 := h.2.2.2.2.1
    have hp : p=2 := h.2.2.2.2.2.1
    have hb := h13 ht
    omega
  · exact Or.inr (Or.inr (Or.inr h))

private theorem opening_phase4_front
    (a b v m n t p c : Nat)
    (hopen : (v=2 ∧ b=3 ∧ a=7) ∨ (v=6 ∧ b=7 ∧ a=16))
    (h : OpeningThirteenTwelve.SixFronts a b m n t p c) :
    (v=2 ∧ (t=3 ∨ t=7)) ∨ (v=6 ∧ t=13) := by
  rcases hopen with ⟨hv,hb,ha⟩|⟨hv,hb,ha⟩
  · have ht : t=3 ∨ t=7 := by
      rcases h with h|h|h|h|h|h <;> omega
    exact Or.inl ⟨hv,ht⟩
  · have ht : t=13 := by
      rcases h with h|h|h|h|h|h <;> omega
    exact Or.inr ⟨hv,ht⟩

private theorem phase2_front_of_phase3_rows
    (v t w r c x : Nat) (h : PhaseThreeCellRows v t w r c)
    (hxv : (v=2 ∧ x=6) ∨ (v=6 ∧ x=8)) :
    (x=6 ∧ (r=10 ∨ r=14 ∨ r=12 ∨ r=16)) ∨
      (x=8 ∧ (r=13 ∨ r=17)) := by
  rcases hxv with ⟨hv,hx⟩|⟨hv,hx⟩
  · have hr : r=10 ∨ r=14 ∨ r=12 ∨ r=16 := by
      rcases h with h|h|h|h|h|h <;> omega
    exact Or.inl ⟨hx,hr⟩
  · have hr : r=13 ∨ r=17 := by
      rcases h with h|h|h|h|h|h <;> omega
    exact Or.inr ⟨hx,hr⟩

end OpeningThirteenTwelvePhaseFour

/-- The complete previous opening conclusion is retained literally. The
same Q4/Q3/Q2 words now carry their next correlated cells and all three
full residual or aligned-tail equations, including terminal10/16. -/
theorem returning_phase0_seven_thirteen_twelve_phase4_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7) :
    ∃ U a A b B v C u D x E q G y F, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      bounded E ∧ E≠[] ∧ Q 2=x::E ∧
      ((u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
       (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17))) ∧
      exitCarry D.reverse 1=1 ∧
      PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16] ∧
      PhaseTwoThreeComplete.phase2Residual E x=D++[16] ∧
      exitCarry (Q 2) 0=exitCarry E (x/10) ∧
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 ∧
      bounded G ∧ G≠[] ∧ Q 0=q::G ∧ (q=8 ∨ q=17 ∨ q=18) ∧
      bounded F ∧ F≠[] ∧ Q 1=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
       (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) ∧
      PhaseZeroOneTwoComplete.phase0Prefix (Q 0)=Q 1++[4] ∧
      PhaseZeroOneTwoComplete.phase0Residual G q=F++[4] ∧
      Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0 ∧
      exitCarry (Q 1) 1=0 ∧ exitCarry (Q 1).reverse 0=1 ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (Q 0) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 ∧
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0 ∧
      U=13::12::F7 ∧ bounded F7 ∧
      ∃ m G0 t H n K p J,
        bounded G0 ∧ bounded H ∧ bounded K ∧ bounded J ∧
        K≠[] ∧ J≠[] ∧ F7≠[] ∧
        A=m::G0 ∧ B=t::H ∧ G0=n::K ∧ H=p::J ∧
        (m=6 ∨ m=15) ∧ (n=6 ∨ n=15) ∧
        PhaseFiveSevenNonneutralFront.EightFronts
          a b 6 m t (exitCarry H.reverse 1) ∧
        OpeningThirteenTwelve.SixFronts a b m n t p (exitCarry J.reverse 1) ∧
        exitCarry H (t/10)=1 ∧ exitCarry J ((p+t/10)/10)=1 ∧
        G0=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G0 m=(12::F7)++[4] ∧
        PhaseSixSevenComplete.phase6Residual K n=F7++[4] ∧
        (n+m/10)/10=n/10 ∧
        exitCarry G0.reverse 0=(n+exitCarry K.reverse 0)/10 ∧
        Q 6=a::m::n::K ∧ Q 5=b::t::p::J ∧
        exitCarry F7 1=0 ∧ F7.headD 0≤16 ∧ (n=15 → F7.headD 0≤15) ∧
        OpeningThirteenTwelvePhaseFour.FourOpeningRows
          a b m n t p (exitCarry J.reverse 1) ∧
        ∃ w C1 r D1 s E1,
          bounded C1 ∧ C1≠[] ∧ bounded D1 ∧ D1≠[] ∧
          bounded E1 ∧ E1≠[] ∧
          C=w::C1 ∧ D=r::D1 ∧ E=s::E1 ∧
          OpeningThirteenTwelvePhaseFour.PhaseFourCellRows v t w ∧
          OpeningThirteenTwelvePhaseFour.PhaseThreeCellRows
            v t w r (exitCarry D1.reverse 1) ∧
          OpeningThirteenTwelvePhaseFour.PhaseTwoCellRows
            x r s (exitCarry E1.reverse 0) ∧
          PhaseFourFiveComplete.phase4Residual C1 w=(p::J)++[10] ∧
          C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 ∧
          PhaseTwoThreeComplete.phase2Residual E1 s=D1++[16] ∧
          exitCarry D1 1=1 ∧
          exitCarry C 0=exitCarry C1 (w/10) ∧
          exitCarry C.reverse 1=(w+exitCarry C1.reverse 1)/10 ∧
          exitCarry E 0=exitCarry E1 (s/10) ∧
          exitCarry E.reverse 0=(s+exitCarry E1.reverse 0)/10 ∧
          Q 4=v::w::C1 ∧ Q 3=u::r::D1 ∧ Q 2=x::s::E1 := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
    hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
    hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,
    hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,hJ,hKne,hJne,hF7ne,
    hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,hGimage,
    hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15⟩ :=
    returning_phase0_seven_thirteen_twelve_complete_front Q h F7 hrow7
  have hopen : (v=2 ∧ b=3 ∧ a=7) ∨ (v=6 ∧ b=7 ∧ a=16) := by
    rcases hjoined0 with ⟨_,_,_,_,hv,hb,ha⟩|⟨_,_,_,_,hv,hb,ha⟩
    · exact Or.inl ⟨hv,hb,ha⟩
    · exact Or.inr ⟨hv,hb,ha⟩
  have h4front := OpeningThirteenTwelvePhaseFour.opening_phase4_front
    a b v m n t p (exitCarry J.reverse 1) hopen hsix
  have h4full : PhaseFourFiveComplete.phase4Residual C v=(t::p::J)++[10] := by
    simpa only [hBword,hHword] using hfull4
  obtain ⟨w,C1,hC1,hC1ne,hCword,hfour,h4rest,hCf,hCr,h7bound,h13bound⟩ :=
    OpeningThirteenTwelvePhaseFour.phase4_opening_next_cell C J v t p
      hC h4front h4full
  have hfourOpen := OpeningThirteenTwelvePhaseFour.four_rows_of_following_bounds
    a b m n t p (exitCarry J.reverse 1) hsix h7bound h13bound
  have h3map : N152CarrySeparation.NeutralRunInverse.aligned D 1 1=w::C1 :=
    hrest3.symm.trans hCword
  obtain ⟨r,D1,hD1,hD1ne,hDword,hthree,hD1f,hC1map⟩ :=
    OpeningThirteenTwelvePhaseFour.phase3_opening_next_cell
      D C1 v t w hD hC1ne hDf hDr hfour h3map
  have hxv : (v=2 ∧ x=6) ∨ (v=6 ∧ x=8) := by
    rcases hjoined0 with ⟨_,_,hx,_,hv,_,_⟩|⟨_,_,hx,_,hv,_,_⟩
    · exact Or.inl ⟨hv,hx⟩
    · exact Or.inr ⟨hv,hx⟩
  have h2front := OpeningThirteenTwelvePhaseFour.phase2_front_of_phase3_rows
    v t w r (exitCarry D1.reverse 1) x hthree hxv
  have h2full : PhaseTwoThreeComplete.phase2Residual E x=(r::D1)++[16] := by
    simpa only [hDword] using hfull2
  obtain ⟨s,E1,hE1,hE1ne,hEword,htwo,h2rest,hEf,hEr⟩ :=
    OpeningThirteenTwelvePhaseFour.phase2_opening_next_cell
      E D1 x r hE hD1ne h2front h2full
  have hQ4 : Q 4=v::w::C1 := by rw [h4word,hCword]
  have hQ3 : Q 3=u::r::D1 := by rw [h3word,hDword]
  have hQ2 : Q 2=x::s::E1 := by rw [h2word,hEword]
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
    hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,
    hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,
    hG,hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,
    hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,
    hUword,hF7,m,G0,t,H,n,K,p,J,hG0,hH,hK,hJ,hKne,hJne,hF7ne,
    hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,hHf,hJf,hGimage,
    hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,
    hC1,hC1ne,hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,
    hfour,hthree,htwo,h4rest,hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2⟩

#print axioms OpeningThirteenTwelvePhaseFour.phase4_opening_next_cell
#print axioms OpeningThirteenTwelvePhaseFour.phase3_opening_next_cell
#print axioms OpeningThirteenTwelvePhaseFour.phase2_opening_next_cell
#print axioms returning_phase0_seven_thirteen_twelve_phase4_front
end UniformCapLeftTailDynamics
