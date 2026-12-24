import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! A second actual source row removes the small branch of the first-crop
extension. The complete physical collar supplies each predecessor; all
prefix carries are exits of the displayed actual prefixes.
No finite table, transition census, or cap return is postulated. -/
namespace NeutralNineCap.EightBulkCorridorRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkCorridorAdvance
open NeutralNineCap.EightBulkCorridorMiddle

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingCorridorRefinementWindow5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPreCropCarry
    `NeutralNineCap.EightBulkPreCropCarry.window5))

macro "existingCorridorRefinementWindow6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPreCropCarry
    `NeutralNineCap.EightBulkPreCropCarry.window6))

macro "existingCorridorRefinementOddPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPreCropCarry
    `NeutralNineCap.EightBulkPreCropCarry.odd_pair))

private theorem even_six_three (b c : Nat) (hb : b≤18) (hc : c≤1) :
    evenTail [b,3,13] c 1 0=[3+(b+c)/10+b%10,7,5] := by
  have hq : (b+c)/10≤1 := by omega
  have hm : (3+(b+c)/10)%10=3+(b+c)/10 := by omega
  have hd : (3+(b+c)/10)/10=0 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem before_seven_options (b c : Nat) (hb : b≤18) (hc : c≤1)
    (h : 3+(b+c)/10+b%10=7) : b=4 ∨ b=13 := by
  by_cases hb10 : b<10
  · have hm : b%10=b := Nat.mod_eq_of_lt hb10
    have hb4 : b≤4 := by omega
    have hd : (b+c)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hm : b%10=b-10 := by omega
    have hd : (b+c)/10=1 := by omega
    exact Or.inr (by omega)

private theorem phase6_refinement (r : Nat)
    (R6 R7 R8 R9 R10 R11 R12 R13 Q6 Q7 : List Nat)
    (hroot6 : wordAt r 6++R6=Q6++[3,13])
    (hroot7 : wordAt r 7++R7=Q7++[7])
    (h6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R6) (wordAt r 7++R7))
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    ∃ P6 b P7 P8 P9,
      wordAt r 6++R6=P6++[b,3,13] ∧ (b=4 ∨ b=13) ∧
      wordAt r 7++R7=P7++[7,7] ∧ exitCarry P7 (lowInAt r 7)=0 ∧
      wordAt r 8++R8=P8++[14,14,10] ∧
      wordAt r 9++R9=P9++[10,6] ∧ exitCarry P9 (lowInAt r 9)=1 := by
  obtain ⟨P7,a,P8,P9,_,hs7,hopts,hs8,hs9,hc9,_⟩ :=
    first_crop_seven_extension r R7 R8 R9 R10 R11 R12 R13 Q7
      hroot7 h7 h8 h9 h10 h11 h12
  have hQne : Q6≠[] := by
    intro hz
    have hl := congrArg List.length hroot6
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q6 with hz|⟨P6,b,hP6⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP6
    have hsource6 : wordAt r 6++R6=P6++[b,3,13] := by
      simpa only [hP6,List.append_assoc,List.singleton_append] using hroot6
    have hb : b≤18 := h6.1 b (by rw [hsource6]; simp)
    let c := exitCarry P6 (lowInAt r 6)
    have hc : c≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6)
      (fun x hx => h6.1 x (by rw [hsource6]; exact List.mem_append_left [b,3,13] hx))
    let u := 3+(b+c)/10+b%10
    have hu3 : 3≤u := by dsimp only [u]; omega
    have hw6 := existingCorridorRefinementWindow6 r
      (wordAt r 6++R6) (wordAt r 7++R7) h6
    rw [hsource6] at hw6
    obtain ⟨U,hU⟩ := even_window_split P6 [3,13] b (lowInAt r 6) 1 0 (highAAt r 6)
    have hX7 : wordAt r 7++R7=U++[u,7] := by
      have he := hU.symm.trans (by simpa only [Nat.zero_add] using hw6)
      change U++evenTail [b,3,13] c 1 0=(wordAt r 7++R7)++[5] at he
      rw [even_six_three b c hb hc] at he
      have hh : (U++[u,7])++[5]=(wordAt r 7++R7)++[5] := by
        simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hua : u=a := by
      have he : (U++[u])++[7]=(P7++[a])++[7] := by
        simpa only [List.append_assoc,List.singleton_append] using hX7.symm.trans hs7
      have hh := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right he)
      simpa only [List.getLastD_concat] using hh
    have ha7 : a=7 ∧ exitCarry P7 (lowInAt r 7)=0 := by
      rcases hopts with h2|h7
      · omega
      · exact h7
    have hu7 : 3+(b+c)/10+b%10=7 := by
      change u=7
      omega
    have hbopts := before_seven_options b c hb hc hu7
    refine ⟨P6,b,P7,P8,P9,hsource6,hbopts,?_,ha7.2,?_,hs9,hc9⟩
    · simpa only [ha7.1] using hs7
    · simpa only [ha7.1,ha7.2,Nat.reduceMul,Nat.add_zero] using hs8

private theorem odd_five_three (d c : Nat) (hq : (d+c)/10=1) :
    oddTail [d,11,6] c 5=[(d+c)%10+(d+1)%10,3,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem before_thirteen_options (d c b : Nat)
    (hd : d≤18) (hc : c≤1) (hq : (d+c)/10=1)
    (hy : (d+c)%10+(d+1)%10=b) (hb : b=4 ∨ b=13) :
    (d=11 ∧ c=1 ∧ b=4) ∨ (d=16 ∧ c=0 ∧ b=13) := by
  by_cases hd10 : 10≤d
  · have hm : (d+1)%10=d-9 := by omega
    have hm' : (d+c)%10=d+c-10 := by omega
    rw [hm,hm'] at hy
    rcases hb with hb|hb <;> omega
  · have hd9 : d=9 := by omega
    have hc1 : c=1 := by omega
    rw [hd9,hc1] at hy
    rcases hb with hb|hb <;> omega

/-- Eight actual physical edges refine the [11,6] corridor. In particular
the phase7 penultimate is7, not the formally possible2 from a shorter
crop-only projection. -/
theorem first_crop_corridor_refined (r : Nat)
    (R5 R6 R7 R8 R9 R10 R11 R12 R13 Q5 : List Nat)
    (hroot : wordAt r 5++R5=Q5++[11,6])
    (h5 : Accept (rightFrameAtCut r 5) (wordAt r 5++R5) (wordAt r 6++R6))
    (h6 : Accept (rightFrameAtCut r 6) (wordAt r 6++R6) (wordAt r 7++R7))
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    ∃ P5 d P6 b P7 P8 P9,
      wordAt r 5++R5=P5++[d,11,6] ∧
      ((d=11 ∧ exitCarry P5 (lowInAt r 5)=1 ∧ b=4) ∨
       (d=16 ∧ exitCarry P5 (lowInAt r 5)=0 ∧ b=13)) ∧
      wordAt r 6++R6=P6++[b,3,13] ∧
      wordAt r 7++R7=P7++[7,7] ∧ exitCarry P7 (lowInAt r 7)=0 ∧
      wordAt r 8++R8=P8++[14,14,10] ∧
      wordAt r 9++R9=P9++[10,6] ∧ exitCarry P9 (lowInAt r 9)=1 := by
  obtain ⟨_,hc5,Q7,hroot7,_⟩ :=
    EightBulkPreCropCarry.first_crop_precrop_carry r R5 R6 R7 R8 R9 R10 R11
      Q5 11 (by simp) hroot h5 h6 h7 h8 h9 h10
  have hw5 := existingCorridorRefinementWindow5 r
    (wordAt r 5++R5) (wordAt r 6++R6) h5
  rw [hroot] at hw5
  obtain ⟨Q6,hQ6⟩ := odd_window_split Q5 [11,6] (lowInAt r 5) 5
  have hroot6 : wordAt r 6++R6=Q6++[3,13] := by
    have he := hQ6.symm.trans hw5
    change Q6++oddTail [11,6] (exitCarry Q5 (lowInAt r 5)) 5=
      (wordAt r 6++R6)++[10] at he
    rw [hc5,existingCorridorRefinementOddPair 11 1 (by decide) (by decide)] at he
    change Q6++[3,13,10]=(wordAt r 6++R6)++[10] at he
    have hh : (Q6++[3,13])++[10]=(wordAt r 6++R6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨P6,b,P7,P8,P9,hs6,hb,hs7,hc7,hs8,hs9,hc9⟩ :=
    phase6_refinement r R6 R7 R8 R9 R10 R11 R12 R13 Q6 Q7 hroot6 hroot7
      h6 h7 h8 h9 h10 h11 h12
  have hQne : Q5≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q5 with hz|⟨P5,d,hP5⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP5
    have hs5 : wordAt r 5++R5=P5++[d,11,6] := by
      simpa only [hP5,List.append_assoc,List.singleton_append] using hroot
    have hd : d≤18 := h5.1 d (by rw [hs5]; simp)
    let c := exitCarry P5 (lowInAt r 5)
    have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5)
      (fun x hx => h5.1 x (by rw [hs5]; exact List.mem_append_left [d,11,6] hx))
    have hq : (d+c)/10=1 := by
      rw [hP5,exit_append] at hc5
      simpa only [exitCarry,c] using hc5
    let y := (d+c)%10+(d+1)%10
    have hw := existingCorridorRefinementWindow5 r
      (wordAt r 5++R5) (wordAt r 6++R6) h5
    rw [hs5] at hw
    obtain ⟨V,hV⟩ := odd_window_split P5 [d,11,6] (lowInAt r 5) 5
    have hX6 : wordAt r 6++R6=V++[y,3,13] := by
      have he := hV.symm.trans hw
      change V++oddTail [d,11,6] c 5=(wordAt r 6++R6)++[10] at he
      rw [odd_five_three d c hq] at he
      have hh : (V++[y,3,13])++[10]=(wordAt r 6++R6)++[10] := by
        simpa only [y,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hyb : y=b := by
      have he : (V++[y])++[3,13]=(P6++[b])++[3,13] := by
        simpa only [List.append_assoc,List.singleton_append] using hX6.symm.trans hs6
      have hh := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right he)
      simpa only [List.getLastD_concat] using hh
    have hopts := before_thirteen_options d c b hd hc hq hyb hb
    exact ⟨P5,d,P6,b,P7,P8,P9,hs5,hopts,hs6,hs7,hc7,hs8,hs9,hc9⟩

macro "existingCorridorRefinementPhase8Chain" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.phase8_fourteen_chain))

private theorem even_eight_four (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,14,14,10] c 0 4=
      [4+(a+c)/10+(a+1)%10,10,6,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hm : (14+(a+c)/10)%10=4+(a+c)/10 := by omega
  have hd : (14+(a+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem phase8_predecessor_options (a c x e : Nat)
    (ha : a≤18) (hc : c≤1)
    (hx : 4+(a+c)/10+(a+1)%10=x)
    (he :
      (x=10 ∧ e=0) ∨ (x=11 ∧ e=0) ∨ (x=12 ∧ e=0) ∨
      (x=14 ∧ e=1) ∨ (x=15 ∧ e=1) ∨ (x=16 ∧ e=1)) :
    ((a=5 ∨ a=14) ∧ x=10 ∧ e=0) ∨
    ((a=6 ∨ a=15) ∧ x=11 ∧ e=0) ∨
    ((a=7 ∨ a=16) ∧ x=12 ∧ e=0) ∨
    (a=18 ∧ x=14 ∧ e=1) := by
  by_cases ha9 : a=9
  · have hm : (a+1)%10=0 := by omega
    have hd : (a+c)/10≤1 := by omega
    rcases he with he|he|he|he|he|he <;> omega
  · by_cases hal : a<9
    · have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      rcases he with he|he|he|he|he|he <;> omega
    · have hm : (a+1)%10=a-9 := by omega
      have hd : (a+c)/10=1 := by omega
      rcases he with he|he|he|he|he|he <;> omega

/-- Compose the fixed double14 suffix with the actual correlated phase9
predecessors. The remaining branches retain the same target-prefix carry;
they do not assert that any complete return realizes one of them. -/
theorem phase8_double_fourteen_predecessor (r : Nat)
    (R8 R9 R10 R11 R12 R13 R14 R15 Q8 : List Nat)
    (hroot : wordAt r 8++R8=Q8++[14,14,10])
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13))
    (h13 : Accept (rightFrameAtCut r 13) (wordAt r 13++R13) (wordAt r 14++R14))
    (h14 : Accept (rightFrameAtCut r 14) (wordAt r 14++R14) (wordAt r 15++R15)) :
    ∃ P8 a P9 x,
      wordAt r 8++R8=P8++[a,14,14,10] ∧
      wordAt r 9++R9=P9++[x,10,6] ∧
      (((a=5 ∨ a=14) ∧ x=10 ∧ exitCarry P9 (lowInAt r 9)=0) ∨
       ((a=6 ∨ a=15) ∧ x=11 ∧ exitCarry P9 (lowInAt r 9)=0) ∨
       ((a=7 ∨ a=16) ∧ x=12 ∧ exitCarry P9 (lowInAt r 9)=0) ∨
       (a=18 ∧ x=14 ∧ exitCarry P9 (lowInAt r 9)=1)) := by
  obtain ⟨_,Q9,_,hroot9,hcarry9,_⟩ :=
    existingCorridorRefinementPhase8Chain r Q8 14
      (wordAt r 9++R9) (wordAt r 10++R10) (wordAt r 11++R11)
      (wordAt r 12++R12) (wordAt r 13++R13)
      (by rw [←hroot]; exact h8) h9 h10 h11 h12
  obtain ⟨P9,x,hs9,hpairs⟩ :=
    phase9_ten_six_predecessor r R9 R10 R11 R12 R13 R14 R15 Q9
      hroot9 hcarry9 h9 h10 h11 h12 h13 h14
  have hQne : Q8≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q8 with hz|⟨P8,a,hP8⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP8
    have hs8 : wordAt r 8++R8=P8++[a,14,14,10] := by
      simpa only [hP8,List.append_assoc,List.singleton_append] using hroot
    have ha : a≤18 := h8.1 a (by rw [hs8]; simp)
    let c := exitCarry P8 (lowInAt r 8)
    have hc : c≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8)
      (fun y hy => h8.1 y (by rw [hs8]; exact List.mem_append_left [a,14,14,10] hy))
    let z := 4+(a+c)/10+(a+1)%10
    have hw8 := existingCorridorAdvanceWindow8 r
      (wordAt r 8++R8) (wordAt r 9++R9) h8
    rw [hs8] at hw8
    obtain ⟨V9,hV9⟩ := even_window_split P8 [14,14,10] a
      (lowInAt r 8) 0 4 (highAAt r 8)
    have hX9 : wordAt r 9++R9=V9++[z,10,6] := by
      have he := hV9.symm.trans hw8
      change V9++evenTail [a,14,14,10] c 0 4=(wordAt r 9++R9)++[5] at he
      rw [even_eight_four a c ha hc] at he
      have hh : (V9++[z,10,6])++[5]=(wordAt r 9++R9)++[5] := by
        simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hzx : z=x := by
      have he : (V9++[z])++[10,6]=(P9++[x])++[10,6] := by
        simpa only [List.append_assoc,List.singleton_append] using hX9.symm.trans hs9
      have hh := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right he)
      simpa only [List.getLastD_concat] using hh
    exact ⟨P8,a,P9,x,hs8,hs9,
      phase8_predecessor_options a c x (exitCarry P9 (lowInAt r 9)) ha hc hzx hpairs⟩

/-- A genuine positive whole-clock return in the root five-tail branch
inherits the fixed double14 suffix and its correlated predecessor law. -/
theorem returning_five_tail_phase8_predecessor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q : List Nat) (a0 : Nat) (hroot : word 0++R 0=Q++[a0,0,1,1,4]) :
    ∃ P8 a P9 x,
      word 8++R 8=P8++[a,14,14,10] ∧
      word 9++R 9=P9++[x,10,6] ∧
      (((a=5 ∨ a=14) ∧ x=10 ∧ exitCarry P9 (lowInAt 0 9)=0) ∨
       ((a=6 ∨ a=15) ∧ x=11 ∧ exitCarry P9 (lowInAt 0 9)=0) ∨
       ((a=7 ∨ a=16) ∧ x=12 ∧ exitCarry P9 (lowInAt 0 9)=0) ∨
       (a=18 ∧ x=14 ∧ exitCarry P9 (lowInAt 0 9)=1)) := by
  have hcorr := EightBulkFiveTailCorridor.returning_full_five_tail_corridor
    k R hk h Q a0 hroot
  obtain ⟨_,_,_,_,Q5,_,_,_,_,_,_,hs5,_,_,_,_,_,_⟩ := hcorr.route
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  have e13 := existingCorridorMiddleEdge k R hk h 13 (by decide)
  have e14 := existingCorridorMiddleEdge k R hk h 14 (by decide)
  obtain ⟨_,_,_,_,_,Q8,_,_,_,_,_,_,hs8,_,_⟩ :=
    first_crop_corridor_refined 0 (R 5) (R 6) (R 7) (R 8) (R 9)
      (R 10) (R 11) (R 12) (R 13) Q5 hs5 e5 e6 e7 e8 e9 e10 e11 e12
  exact phase8_double_fourteen_predecessor 0 (R 8) (R 9) (R 10) (R 11)
    (R 12) (R 13) (R 14) (R 15) Q8 hs8 e8 e9 e10 e11 e12 e13 e14

#print axioms first_crop_corridor_refined
#print axioms phase8_double_fourteen_predecessor
#print axioms returning_five_tail_phase8_predecessor
end NeutralNineCap.EightBulkCorridorRefinement
