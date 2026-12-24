import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorPredecessors
import P196.NeutralNineCap.EightBulkDoubleNineTail
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! Restrict the predecessor of the actual surviving root five-tail.
The phase5 alternatives use the corrected reverse-carry formula in
CorridorRefinement. Every intermediate row and carry remains actual. -/
namespace NeutralNineCap.EightBulkRootPredecessorAlphabet
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveTailCorridor

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingRootAlphabetFirstSingle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_single_prefix))
macro "existingRootAlphabetOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd1_single))
macro "existingRootAlphabetEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even2_single))
macro "existingRootAlphabetOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd3_quad))
macro "existingRootAlphabetEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even4_quad))

private theorem phase_three_options (d c e : Nat)
    (hc : c≤1) (he : e≤1) (hsmall : d+c≤9)
    (hL : (2*d+c)%10+6+(2*d+c+e)/10=11 ∨
          (2*d+c)%10+6+(2*d+c+e)/10=16) :
    d=2 ∨ d=4 ∨ d=7 := by
  let w := 2*d+c
  have hw : w≤18 := by dsimp only [w]; omega
  change w%10+6+(w+e)/10=11 ∨ w%10+6+(w+e)/10=16 at hL
  by_cases hw10 : w<10
  · by_cases hw9 : w=9
    · dsimp only [w] at hw9
      omega
    · have hm : w%10=w := Nat.mod_eq_of_lt hw10
      have hq : (w+e)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at hL
      dsimp only [w] at hL
      rcases hL with hL|hL <;> omega
  · have hm : w%10=w-10 := by omega
    have hq : (w+e)/10=1 := by omega
    rw [hm,hq] at hL
    dsimp only [w] at hL
    rcases hL with hL|hL <;> omega

private theorem root_options (u c e d : Nat)
    (hu : u≤8) (hc : c≤1) (he : e≤1)
    (hd : d=(2*u+c+1)%10+(2*u+c+1+e)/10)
    (hopts : d=2 ∨ d=4 ∨ d=7) :
    u=0 ∨ u=1 ∨ u=3 ∨ u=5 ∨ u=6 ∨ u=7 := by
  let v := 2*u+c+1
  have hv : v≤18 := by dsimp only [v]; omega
  change d=v%10+(v+e)/10 at hd
  by_cases hv10 : v<10
  · by_cases hv9 : v=9
    · have hm : v%10=9 := by omega
      rw [hm] at hd
      rcases hopts with h|h|h <;> omega
    · have hm : v%10=v := Nat.mod_eq_of_lt hv10
      have hq : (v+e)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at hd
      dsimp only [v] at hd
      rcases hopts with h|h|h <;> omega
  · have hm : v%10=v-10 := by omega
    have hq : (v+e)/10=1 := by omega
    rw [hm,hq] at hd
    dsimp only [v] at hd
    rcases hopts with h|h|h <;> omega

/-- Every genuine positive whole-clock return in the five-tail branch
has one of these six preceding root coefficients, at arbitrary width. -/
theorem returning_full_root_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat)
    (hroot : word 0++R 0=P++[b,9,0,1,1,4]) :
    b∈[10,11,13,15,16,17] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[b,9,0,1,1,4] at hroot
  have hfive : word 0++R 0=(P++[b])++[9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hcorr : Corridor X C (P++[b]) 9 :=
    returning_full_five_tail_corridor k R hk h (P++[b]) 9 hfive
  have hb : b≤18 := by
    apply hW.source_bounded 0 (by decide) b
    rw [hroot]
    simp
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [b,9,0,1,1,4] hx)
  have hgate : (b+c0)/10=1 := by
    simpa only [exit_append,exitCarry,c0] using hcorr.root_gate.2
  have hb9 : b≠9 := by
    intro heq
    apply EightBulkDoubleNineTail.returning_full_not_double_nine_tail k R hk h P
    simpa only [heq] using hroot
  have hb10 : 10≤b := by omega
  let u := b-10
  have hu : u≤8 := by dsimp only [u]; omega
  have hbu : b=10+u := by dsimp only [u]; omega
  have hrootu : word 0++R 0=P++[10+u,9,0,1,1,4] := by
    simpa only [hbu] using hroot
  obtain ⟨V1,h1⟩ := existingRootAlphabetFirstSingle k R hk h P u hu hrootu
  change X 1=V1++[u,10,1,2,5] at h1
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [u,10,1,2,5] hx)
  let v := 2*u+c1+1
  have hv : v≤18 := by dsimp only [v]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [u,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[v,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [u,10,1,2,5] c1 5=X 2++[10] at he
    rw [existingRootAlphabetOddOne u c1 hu hc1] at he
    have hh : (V2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] hx)
  let d := v%10+(v+c2)/10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=V3++[d,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [v,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingRootAlphabetEvenTwo v c2 hv hc2] at he
    have hh : (V3++[d,3,7,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [d,3,7,5] hx)
  obtain ⟨_,_,Q3,_,_,_,_,_,_,hQ3,_,_,_,_,_,hcQ3,_,_⟩ := hcorr.route
  have hprefix3 : Q3=V3++[d] := by
    have hh := hQ3.symm.trans h3
    have he : Q3++[3,7,5]=(V3++[d])++[3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hh
    exact List.append_cancel_right he
  have hq3 : (d+c3)/10=0 := by
    rw [hprefix3] at hcQ3
    simpa only [exit_append,exitCarry,c3] using hcQ3
  have hsmall : d+c3≤9 := by omega
  have hd : d≤18 := by omega
  let w := 2*d+c3
  have hw : w≤18 := by dsimp only [w]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨V4,hV4⟩ := odd_window_split V3 [d,3,7,5] (C 3) 2
  have h4 : X 4=V4++[w,6,14,10] := by
    have he := hV4.symm.trans hw3
    change V4++oddTail [d,3,7,5] c3 2=X 4++[4] at he
    have hm : (d+c3)%10=d+c3 := Nat.mod_eq_of_lt (by omega)
    have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
    have hs : (d+c3)+d=w := by dsimp only [w]; omega
    have hf : oddTail [d,3,7,5] c3 2=[w,6,14,10,4] := by
      have hh := existingRootAlphabetOddThree d c3 hd hc3
      simpa only [hq3,hm,hm',Nat.add_zero,hs] using hh
    rw [hf] at he
    have hh : (V4++[w,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := exit_bound V4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [w,6,14,10] hx)
  let L := w%10+6+(w+c4)/10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨V5,hV5⟩ := even_window_split V4 [6,14,10] w (C 4) 0 4 9
  have h5 : X 5=V5++[L,11,6] := by
    have he := hV5.symm.trans hw4
    change V5++evenTail [w,6,14,10] c4 0 4=X 5++[5] at he
    have hf := existingRootAlphabetEvenFour w 0 c4 hw (by decide) hc4
    simp only [Nat.add_zero] at hf
    rw [hf] at he
    have hh : (V5++[L,11,6])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  have hs5 : wordAt 0 5++R 5=(V5++[L])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  obtain ⟨W5,a5,_,_,_,_,_,hW5,ha5,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (V5++[L]) hs5 e5 e6 e7 e8 e9 e10 e11 e12
  have hLa : L=a5 := by
    have he : (V5++[L])++[11,6]=(W5++[a5])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hW5
    have hh := congrArg List.reverse (List.append_cancel_right he)
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append] at hh
    exact (List.cons.inj hh).1
  have hLopts : L=11 ∨ L=16 := by
    rcases ha5 with ⟨ha11,_,_⟩|⟨ha16,_,_⟩
    · exact Or.inl (hLa.trans ha11)
    · exact Or.inr (hLa.trans ha16)
  have hdopts : d=2 ∨ d=4 ∨ d=7 :=
    phase_three_options d c3 c4 hc3 hc4 hsmall
      (by simpa only [L,w] using hLopts)
  have huopts := root_options u c1 c2 d hu hc1 hc2 rfl hdopts
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases huopts with hu0|hu1|hu3|hu5|hu6|hu7 <;> omega

/-- The same necessary alphabet for a suffix specified inside the free cap. -/
theorem returning_cap_root_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hroot : R 0=P++[b,9,0,1,1,4]) :
    b∈[10,11,13,15,16,17] := by
  apply returning_full_root_predecessor_options k R hk h (word 0++P) b
  rw [hroot,List.append_assoc]

#print axioms returning_full_root_predecessor_options
#print axioms returning_cap_root_predecessor_options
end NeutralNineCap.EightBulkRootPredecessorAlphabet
