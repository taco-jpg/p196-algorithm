import Lean.PrivateName
import P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors

/-! The same two closing windows of an original positive 304*k return
restrict the suffix [1,18,12,1,4]. Both source alternatives and both
preceding coefficients are retained; no correlation is discarded. -/
namespace NeutralNineCap.EightBulkOneEighteenClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingOneEighteenClosingEvenImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
    `NeutralNineCap.EightBulkEighteenTwelvePredecessors.extended_even_image))

macro "existingOneEighteenClosingMiddleBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
    `NeutralNineCap.EightBulkEighteenTwelvePredecessors.extended_middle_bound))

macro "existingOneEighteenClosingOddImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEighteenTwelvePredecessors
    `NeutralNineCap.EightBulkEighteenTwelvePredecessors.extended_odd_image))

private theorem middle_one_selection (D n : Nat)
    (hD : D≤12) (hn : n≤1) (hcarry : (D+n)/10=1)
    (hs : 1=(D+n)%10+D%10) : D=10 ∧ n=1 := by
  have hlo : 9≤D := by omega
  by_cases h9 : D=9
  · have hn1 : n=1 := by omega
    have he : (D+n)%10+D%10=9 := by
      rw [h9,hn1]
      rfl
    omega
  · have hm : D%10=D-10 := by omega
    have hm' : (D+n)%10=D+n-10 := by omega
    omega

private theorem source_ten_options (a z l : Nat)
    (ha : a=2 ∨ a=11) (hz : z≤18) (hl : l≤1)
    (he : 10=(a+(z+l)/10)%10+(z+a/10)%10) :
    z=8 ∨ z=17 := by
  have hq : (z+l)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hm : (2+(z+l)/10)%10=2+(z+l)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hm] at he
    by_cases hlo : z≤8
    · have hd : (z+l)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : z%10=z := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : z=9
      · have hd : (z+l)/10=l := by omega
        have hr : z%10=9 := by omega
        omega
      · have hd : (z+l)/10=1 := by omega
        have hr : z%10=z-10 := by omega
        exact Or.inr (by omega)
  · have hm : (11+(z+l)/10)%10=1+(z+l)/10 := by omega
    simp only [Nat.reduceDiv,hm] at he
    by_cases hlo : z≤8
    · have hd : (z+l)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : z=9
      · have hd : (z+l)/10=l := by omega
        have hr : (z+1)%10=0 := by omega
        omega
      · have hd : (z+l)/10=1 := by omega
        have hr : (z+1)%10=z-9 := by omega
        exact Or.inr (by omega)

private theorem closing_phase (k : Nat) (hk : 0<k) :
    (304*k-2)%304=302 := by omega

private theorem short_suffix_prefix_nonempty
    (X P S : List Nat) (hX : 8≤X.length)
    (hrow : X=P++S) (hS : S.length<8) : P≠[] := by
  intro hnil
  have hh := congrArg List.length hrow
  simp only [hnil,List.nil_append] at hh
  omega

/-- The middle prefix has actual exit1 before [10,8,16,0].
The original even source retains all four a/z combinations. -/
theorem returning_full_one_eighteen_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[1,18,12,1,4]) :
    ∃ Q V a z,
      word (304*k-2)++R (304*k-2)=Q++[z,a,6,9,10] ∧
      word (304*k-1)++R (304*k-1)=V++[10,8,16,0] ∧
      (a=2 ∨ a=11) ∧ (z=8 ∨ z=17) ∧ exitCarry V 0=1 := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW1⟩ :=
    EightBulkEighteenTwelveClosing.returning_full_eighteen_twelve_closing_profile
      k R hk h (P0++[1]) (by
        simpa only [List.append_assoc,List.singleton_append] using hroot)
  change X=P++[a,6,9,10] at hX
  change Y=W++[8,16,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm := closing_phase k hk
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX]
    exact List.mem_append_left _ ht
  have hPn : P≠[] := short_suffix_prefix_nonempty X P [a,6,9,10]
    hlen8 hX (by decide)
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hP⟩
    · exact False.elim (hPn hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hP⟩
  have hQb : bounded Q := by
    intro t ht
    apply hPb t
    rw [hP]
    exact List.mem_append_left _ ht
  have hz : z≤18 := hPb z (by rw [hP]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,6,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX
  let D := (a+(z+l)/10)%10+(z+a/10)%10
  have hD : D≤12 := existingOneEighteenClosingMiddleBound a z l D haopts hz hl rfl
  obtain ⟨V,hwE⟩ := even_window_split Q [a,6,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,8,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [existingOneEighteenClosingEvenImage z a l hz hl haopts] at hh
    have hh' : (V++[D,8,16,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[8,16,0]=(V++[D])++[8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hcarry : (D+n)/10=1 := by
    rw [hWV,exit_append] at hW1
    exact hW1
  obtain ⟨U,hwO⟩ := odd_window_split V [D,8,16,0] 0 2
  have hraw : U++[(D+n)%10+D%10,18,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,8,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [existingOneEighteenClosingOddImage D n hcarry] at hh
    exact hh
  have hs : 1=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[18,12,1,4]=
        (([9]++P0)++[1])++[18,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨hD10,hn1⟩ := middle_one_selection D n hD hn hcarry hs
  have hzopts : z=8 ∨ z=17 := source_ten_options a z l haopts hz hl (by
    change 10=D
    exact hD10.symm)
  refine ⟨Q,V,a,z,hX5,?_,haopts,hzopts,hn1⟩
  simpa only [hD10] using hY4


#print axioms returning_full_one_eighteen_closing_profile
end NeutralNineCap.EightBulkOneEighteenClosing
