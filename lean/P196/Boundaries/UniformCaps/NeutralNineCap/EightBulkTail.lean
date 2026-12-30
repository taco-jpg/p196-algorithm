import P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkCuts
import P196.Boundaries.Seam228.RootSuffixCarry.RootTwoGate
import P196.Boundaries.Seam228.RootSuffixCarry.RootTenGate
import P196.Boundaries.Seam76.LiteralBridge.TerminalRightEnd
import Lean.PrivateName

/-! The existing physical tail certificates applied to the actual eight-cell
right cap. The finite RootTwo/RootTen tables are imported unchanged. This
file supplies only the original physical windows with the eight-band ports,
and the complete closing edge when terminal4 is required.

These arbitrary-width tail restrictions complement the separate small-cap
enumeration. They do not construct a cap or assert a full P196 witness.
-/
namespace NeutralNineCap.EightBulkTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76RootSuffixObstruction N76RootSuffixCarry
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingEightTailFrameCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_frame_congr))

macro "existingEightTailWordNext" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_word_next))

private def evenFrame (hi base border : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨1,hi,0,[base],[9],[],true,true,[base+1],[9],[],true,true,[],[border]⟩

private def oddFrame (base : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨0,0,0,[base],[],[base],true,true,[base+1],[],[base],true,true,[],[2*base]⟩

private def closingFrame : PeriodicCapGluing.CapFrame :=
  ⟨0,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[9],[]⟩

private theorem even_window_of_accept (hi base border : Nat) (X Z : List Nat)
    (ha : Accept (evenFrame hi base border) X Z) :
    window X 1 hi [base+exitCarry X 1] [9] []=Z++[border] := by
  have hb := exit_bound X 1 (by decide) ha.1
  have he : exitCarry X 1=0 ∨ exitCarry X 1=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,evenFrame,he] using ha.2.2.1

private theorem odd_window_of_accept (base : Nat) (X Z : List Nat)
    (ha : Accept (oddFrame base) X Z) :
    window X 0 0 [base+exitCarry X 0] [] [base]=Z++[2*base] := by
  have hb := exit_bound X 0 (by decide) ha.1
  have he : exitCarry X 0=0 ∨ exitCarry X 0=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,oddFrame,he] using ha.2.2.1

/- The following changes use definitional equality of the five actual
frames, not a copied normalization table or a neutral-nine cap premise. -/
private theorem opening_even_window (t : Nat) (X Z : List Nat)
    (ht : t=0 ∨ t=2 ∨ t=4) (ha : Accept (rightFrameAt t) X Z) :
    window X 1 (if t=4 then 0 else 1)
      [(if t=4 then 4 else 0)+exitCarry X 1] [9] [] =
      Z++[if t=2 then 2 else 5] := by
  rcases ht with rfl|rfl|rfl
  · change Accept (evenFrame 1 0 5) X Z at ha
    exact even_window_of_accept 1 0 5 X Z ha
  · change Accept (evenFrame 1 0 2) X Z at ha
    exact even_window_of_accept 1 0 2 X Z ha
  · change Accept (evenFrame 0 4 5) X Z at ha
    exact even_window_of_accept 0 4 5 X Z ha

private theorem opening_odd_window (t : Nat) (X Z : List Nat)
    (ht : t=1 ∨ t=3) (ha : Accept (rightFrameAt t) X Z) :
    window X 0 0 [(if t=1 then 5 else 2)+exitCarry X 0]
      [] [if t=1 then 5 else 2]=Z++[2*(if t=1 then 5 else 2)] := by
  rcases ht with rfl|rfl
  · change Accept (oddFrame 5) X Z at ha
    exact odd_window_of_accept 5 X Z ha
  · change Accept (oddFrame 2) X Z at ha
    exact odd_window_of_accept 2 X Z ha

private theorem opening_edge (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<5) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hs := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hm,existingEightTailWordNext] using hs

private theorem root_terminal_options (R0 R1 P : List Nat) (a : Nat)
    (hroot : R0=P++[a])
    (ha : Accept (rightFrameAt 0) (word 0++R0) (word 1++R1)) : a=4 ∨ a=13 := by
  have hf : TerminalRightEnd.Fields (rightFrameAt 0) 9 9 := by
    exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  apply TerminalRightEnd.last_coefficient (rightFrameAt 0) 9 9 hf
    (word 0++P) (word 1++R1) a
  simpa only [hroot,List.append_assoc] using ha

/-- The phase-zero physical terminal theorem and the genuine last-to-zero
edge force root terminal4 and the actual full closing low exit0. The cap
width is unrestricted, and no cap rows are identified before closure. -/
theorem returning_right_cap_root_terminal_four (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a]) :
    a=4 ∧ exitCarry (word (304*k-1)++R (304*k-1)) (lowIn (304*k-1))=0 := by
  let z := 304*k-1
  let X := word z++R z
  have hz : z<304*k := by dsimp only [z]; omega
  have hmod : z%304=303 := by dsimp only [z]; omega
  have hnext : EightBulkRotation.next z=0 := by
    unfold EightBulkRotation.next
    omega
  have hzsucc : z+1=304*k := by dsimp only [z]; omega
  have hreturn : (z+1)%(304*k)=0 := by rw [hzsucc,Nat.mod_self]
  have hf : rightFrameAt z=closingFrame :=
    (existingEightTailFrameCongr z 303 (by omega)).trans rfl
  have hli : lowIn z=0 := by
    simp only [lowIn,shift,EightBulkRotation.phase,hmod]
    decide
  have hs := h z hz
  have ha : Accept closingFrame X (word 0++R 0) := by
    simpa only [hf,hnext,hreturn] using hs
  have hb := exit_bound X 0 (by decide) ha.1
  have he : exitCarry X 0=0 ∨ exitCarry X 0=1 := by omega
  have hw : window X 0 0 [2+exitCarry X 0] [] [2] =
      ([9]++word 0++P)++[a] := by
    have hw := ha.2.2.1
    rw [hroot] at hw
    rcases he with he|he
    all_goals simpa [frameWindow,closingFrame,he,List.append_assoc] using hw
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp only [List.getLastD_concat] at hlast
  have ht := root_terminal_options (R 0) (R 1) P a hroot
    (opening_edge k R hk h 0 (by decide))
  constructor
  · rcases ht with ht|ht <;> omega
  · change exitCarry X (lowIn z)=0
    rw [hli]
    rcases ht with ht|ht <;> omega

/-- Reuse the existing three-edge RootTwoGate certificates at the actual
eight-band inlets. Only the adapter and the closing terminal4 argument are
new; the penultimate alphabet is the previously proved physical one. -/
theorem returning_right_cap_root_penultimate_options (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x a : Nat) (hroot : R 0=P++[x,a]) : x=1 ∨ x=10 := by
  by_cases hgood : x=1 ∨ x=10
  · exact hgood
  apply False.elim
  have h0 := opening_edge k R hk h 0 (by decide)
  have h1 := opening_edge k R hk h 1 (by decide)
  have h2 := opening_edge k R hk h 2 (by decide)
  have hxb : x≤18 := h0.1 x (by simp [hroot])
  let xf : Fin 19 := ⟨x,by omega⟩
  have ha4 := (returning_right_cap_root_terminal_four k R hk h (P++[x]) a
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)).1
  subst a
  have hw0 := opening_even_window 0 (word 0++R 0) (word 1++R 1)
    (Or.inl rfl) h0
  have hp0 : word 0++R 0=(word 0++P)++[x,4] := by
    rw [hroot,List.append_assoc]
  rw [hp0] at hw0
  have hb0 : bounded ((word 0++P)++[x,4]) := by rw [←hp0]; exact h0.1
  have ht1 := even_step (word 0++P) [x,4] (word 1++R 1) 1 1 0 9 5
    (by decide) hb0 (by simp) (by simpa using hw0)
    RootTwoGate.bad1 (fun c => RootTwoGate.check0 xf c hgood)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTwoGate.check1 S hS
  have hw1 := opening_odd_window 1 (word 1++R 1) (word 2++R 2) (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2++R 2) 0 5 (by decide) hb1
    (by simpa using hw1) RootTwoGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTwoGate.check2 S hS
  have hw2 := opening_even_window 2 (word 2++R 2) (word 3++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3++R 3) 1 1 0 9 2
    (by decide) hb2 hc2.1 (by simpa using hw2) RootTwoGate.bad3 hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact List.not_mem_nil hS

/-- The existing five-edge RootTenGate certificates apply unchanged to
the complete eight-band windows. Every carried suffix comes from the same
accepted rows; no prefix carry or physical right coefficient is guessed. -/
theorem returning_right_cap_root_ten_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,10,4]) :
    a∈[1,3,5,10,12,14] := by
  by_cases hgood : a∈[1,3,5,10,12,14]
  · exact hgood
  apply False.elim
  have h0 := opening_edge k R hk h 0 (by decide)
  have h1 := opening_edge k R hk h 1 (by decide)
  have h2 := opening_edge k R hk h 2 (by decide)
  have h3 := opening_edge k R hk h 3 (by decide)
  have h4 := opening_edge k R hk h 4 (by decide)
  have hab : a≤18 := h0.1 a (by simp [hroot])
  let af : Fin 19 := ⟨a,by omega⟩
  have hw0 := opening_even_window 0 (word 0++R 0) (word 1++R 1)
    (Or.inl rfl) h0
  have hp0 : word 0++R 0=(word 0++P)++[a,10,4] := by rw [hroot,List.append_assoc]
  rw [hp0] at hw0
  have hb0 : bounded ((word 0++P)++[a,10,4]) := by rw [←hp0]; exact h0.1
  have ht1 := even_step (word 0++P) [a,10,4] (word 1++R 1) 1 1 0 9 5
    (by decide) hb0 (by simp) (by simpa using hw0)
    RootTenGate.bad1 (fun c => RootTenGate.check0 af c hgood)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTenGate.check1 S hS
  have hw1 := opening_odd_window 1 (word 1++R 1) (word 2++R 2) (Or.inl rfl) h1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.1
  have ht2 := odd_step P1 S (word 2++R 2) 0 5 (by decide) hb1
    (by simpa using hw1) RootTenGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTenGate.check2 S hS
  have hw2 := opening_even_window 2 (word 2++R 2) (word 3++R 3)
    (Or.inr (Or.inl rfl)) h2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.1
  have ht3 := even_step P2 S (word 3++R 3) 1 1 0 9 2
    (by decide) hb2 hc2.1 (by simpa using hw2) RootTenGate.bad3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := RootTenGate.check3 S hS
  have hw3 := opening_odd_window 3 (word 3++R 3) (word 4++R 4) (Or.inr rfl) h3
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by rw [←hX3]; exact h3.1
  have ht4 := odd_step P3 S (word 4++R 4) 0 2 (by decide) hb3
    (by simpa using hw3) RootTenGate.bad4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := RootTenGate.check4 S hS
  have hw4 := opening_even_window 4 (word 4++R 4) (word 5++R 5)
    (Or.inr (Or.inr rfl)) h4
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by rw [←hX4]; exact h4.1
  have ht5 := even_step P4 S (word 5++R 5) 1 0 4 9 5
    (by decide) hb4 hc4.1 (by simpa using hw4) RootTenGate.bad5 hc4.2
  obtain ⟨S,hS,_,_⟩ := ht5
  exact List.not_mem_nil hS

#print axioms returning_right_cap_root_terminal_four
#print axioms returning_right_cap_root_penultimate_options
#print axioms returning_right_cap_root_ten_options

end NeutralNineCap.EightBulkTail
