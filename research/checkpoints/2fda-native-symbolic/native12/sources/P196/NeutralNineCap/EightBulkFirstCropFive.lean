import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourThirteenPredecessors
import P196.NeutralNineCap.EightBulkCorridorAdvance

/-! The complementary terminal5 branch at the actual first crop.
The existing terminal7 extension is retained unchanged. Every displayed
prefix and carry belongs to the same physical row, at the stated clock. -/
namespace NeutralNineCap.EightBulkFirstCropFive
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFirstCropFiveEvenEight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image4))
macro "existingFirstCropFiveEvenTen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image6))
macro "existingFirstCropFiveWindowNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterCropTail
    `NeutralNineCap.EightBulkAfterCropTail.window9))
macro "existingFirstCropFiveFieldsTen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterCropTail
    `NeutralNineCap.EightBulkAfterCropTail.fields10))
macro "existingFirstCropFiveWindow10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.window10))
macro "existingFirstCropFiveWindow11" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.window11))
macro "existingFirstCropFiveWindow12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.window12))
macro "existingFirstCropFiveTerminalTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.terminal_two_options))

private theorem phase10_input_options (u c b d : Nat)
    (hu : u≤18) (hc : c≤1) (hd : d≤1)
    (hb : b=4+(u+c)/10+u%10)
    (ht : 2*b+d=1 ∨ 2*b+d=10) : u=1 ∨ u=10 := by
  have hb4 : 4≤b := by omega
  have hb5 : b=5 := by rcases ht with h1|h10 <;> omega
  by_cases hlo : u≤8
  · have hq : (u+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : u=9
    · have hm : u%10=9 := by omega
      omega
    · have hq : (u+c)/10=1 := by omega
      have hm : u%10=u-10 := by omega
      omega

private theorem odd_two (z d : Nat) (hz : z≤18) (hd : d≤1) :
    oddTail [z,2] d 5=
      [(z+d)%10+z%10,4+(z+d)/10,10] := by
  have hq : (z+d)/10≤1 := by omega
  have hm : (2+(z+d)/10)%10=2+(z+d)/10 := Nat.mod_eq_of_lt (by omega)
  have hdiv : (2+(z+d)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hsum : (2+(z+d)/10)+2=4+(z+d)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hdiv,hsum]

private theorem zero_input (y c : Nat) (hy : y≤18) (hc : c≤1)
    (hzero : (y+c)/10+(y+1)%10=0) : y=9 ∧ c=0 := by
  by_cases hlo : y≤8
  · have hm : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : y=9
    · have hm : (y+1)%10=0 := by omega
      omega
    · have hq : (y+c)/10=1 := by omega
      omega

private theorem five_input (y c : Nat) (hy : y≤18) (hc : c≤1)
    (hfive : (y+c)/10+(y+1)%10=5) : y=4 ∨ y=13 := by
  by_cases hlo : y≤8
  · have hq : (y+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : y=9
    · have hq : (y+c)/10≤1 := by omega
      have hm : (y+1)%10=0 := by omega
      omega
    · have hq : (y+c)/10=1 := by omega
      have hm : (y+1)%10=y-9 := by omega
      omega

/-- The complete physical edges10 through12 restrict a phase10
four-ending suffix. The full three-row interface is retained. -/
theorem phase10_four_options (r : Nat) (P : List Nat) (u : Nat) (X11 X12 X13 : List Nat)
    (h10 : Accept (rightFrameAtCut r 10) (P++[u,4]) X11)
    (h11 : Accept (rightFrameAtCut r 11) X11 X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13) : u=1 ∨ u=10 := by
  have hu : u≤18 := h10.1 u (by simp)
  let c := exitCarry P (lowInAt r 10)
  have hc : c≤1 := exit_bound P (lowInAt r 10) (lowInAt_le r 10)
    (fun a ha => h10.1 a (List.mem_append_left [u,4] ha))
  let b := 4+(u+c)/10+u%10
  have hw10 := existingFirstCropFiveWindow10 r (P++[u,4]) X11 h10
  obtain ⟨W,hW⟩ := even_window_split P [4] u (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : X11=W++[b] := by
    have he := hW.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change W++evenTail [u,4] c 1 0=X11++[5] at he
    rw [existingFirstCropFiveEvenTen u c hu hc] at he
    have hh : (W++[b])++[5]=X11++[5] := by
      simpa only [b,List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  let d := exitCarry W (lowInAt r 11)
  have hd : d≤1 := exit_bound W (lowInAt r 11) (lowInAt_le r 11) (by
    intro a ha
    apply h11.1 a
    rw [hX11]
    exact List.mem_append_left [b] ha)
  have hw11 := existingFirstCropFiveWindow11 r X11 X12 h11
  rw [hX11] at hw11
  obtain ⟨V,hV⟩ := odd_window_split W [b] (lowInAt r 11) 5
  have he11 : V++[(b+d)%10+b%10,10+(b+d)/10]=X12++[10] := by
    have he := hV.symm.trans hw11
    change V++oddTail [b] d 5=X12++[10] at he
    simpa [oddTail,NeutralRunInverse.aligned,digits,exitCarry] using he
  have hlast : 10+(b+d)/10=10 := by
    have hcat : (V++[(b+d)%10+b%10])++[10+(b+d)/10]=X12++[10] := by
      simpa only [List.append_assoc,List.singleton_append] using he11
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hcat
  have hbd : b+d<10 := by omega
  have hb : b<10 := by omega
  have hz : (b+d)%10+b%10=2*b+d := by
    rw [Nat.mod_eq_of_lt hbd,Nat.mod_eq_of_lt hb]
    omega
  have hX12 : X12=V++[2*b+d] := by
    rw [hz,hlast] at he11
    have hh : (V++[2*b+d])++[10]=X12++[10] := by
      simpa only [List.append_assoc,List.singleton_append] using he11
    exact (List.append_cancel_right hh).symm
  let e := exitCarry V (lowInAt r 12)
  have he : e≤1 := exit_bound V (lowInAt r 12) (lowInAt_le r 12) (by
    intro a ha
    apply h12.1 a
    rw [hX12]
    exact List.mem_append_left [2*b+d] ha)
  have hv : 2*b+d≤18 := h12.1 (2*b+d) (by rw [hX12]; simp)
  have hw12 := existingFirstCropFiveWindow12 r X12 X13 h12
  rw [hX12] at hw12
  have hterminal : (2*b+d+e)/10+(2*b+d+1)%10=2 := by
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hw12
    simpa only [existingEightOuterRawLast,Nat.zero_add,List.getLastD_concat,
      exit_append,exitCarry,e] using hl
  have ht : 2*b+d=1 ∨ 2*b+d=10 :=
    existingFirstCropFiveTerminalTwo (2*b+d) e hv he hterminal
  exact phase10_input_options u c b d hu hc hd rfl ht

/-- The actual phase8 ten-ten suffix retains the boundary case y9.
Every option includes the carry of the same physical phase9 prefix. -/
theorem phase8_ten_chain (r : Nat) (P : List Nat) (y : Nat)
    (X9 X10 X11 X12 X13 : List Nat)
    (h8 : Accept (rightFrameAtCut r 8) (P++[y,10,10]) X9)
    (h9 : Accept (rightFrameAtCut r 9) X9 X10)
    (h10 : Accept (rightFrameAtCut r 10) X10 X11)
    (h11 : Accept (rightFrameAtCut r 11) X11 X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13) :
    ∃ P9 P10 z u, X9=P9++[z,2] ∧ X10=P10++[u,4] ∧
      ((y=9 ∧ exitCarry P (lowInAt r 8)=0 ∧
          z=0 ∧ exitCarry P9 (lowInAt r 9)=1 ∧ u=1) ∨
       ((y=4 ∨ y=13) ∧ z=5 ∧
          exitCarry P9 (lowInAt r 9)=0 ∧ u=10)) := by
  have hy : y≤18 := h8.1 y (by simp)
  let c := exitCarry P (lowInAt r 8)
  have hc : c≤1 := exit_bound P (lowInAt r 8) (lowInAt_le r 8)
    (fun a ha => h8.1 a (List.mem_append_left [y,10,10] ha))
  let z := (y+c)/10+(y+1)%10
  have hw8 := existingEightAfterCropWindow8 r (P++[y,10,10]) X9 h8
  obtain ⟨W,hW⟩ := even_window_split P [10,10] y (lowInAt r 8) 0 4 (highAAt r 8)
  have hX9 : X9=W++[z,2] := by
    have he := hW.symm.trans hw8
    change W++evenTail [y,10,10] c 0 4=X9++[5] at he
    rw [existingFirstCropFiveEvenEight y c hy hc] at he
    have hh : (W++[z,2])++[5]=X9++[5] := by
      simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hz18 : z≤18 := h9.1 z (by rw [hX9]; simp)
  let d := exitCarry W (lowInAt r 9)
  have hd : d≤1 := exit_bound W (lowInAt r 9) (lowInAt_le r 9) (by
    intro a ha
    apply h9.1 a
    rw [hX9]
    exact List.mem_append_left [z,2] ha)
  let q := (z+d)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let u := (z+d)%10+z%10
  have hw9 := existingFirstCropFiveWindowNine r X9 X10 h9
  rw [hX9] at hw9
  obtain ⟨V,hV⟩ := odd_window_split W [z,2] (lowInAt r 9) 5
  have hX10raw : X10=V++[u,4+q] := by
    have he := hV.symm.trans hw9
    change V++oddTail [z,2] d 5=X10++[10] at he
    rw [odd_two z d hz18 hd] at he
    have hh : (V++[u,4+q])++[10]=X10++[10] := by
      simpa only [u,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have h10raw : Accept (rightFrameAtCut r 10) ((V++[u])++[4+q]) X11 := by
    simpa only [hX10raw,List.append_assoc,List.singleton_append] using h10
  have ht := TerminalRightEnd.last_coefficient (rightFrameAtCut r 10)
    (highAAt r 10) (highAAt r 10) (existingFirstCropFiveFieldsTen r)
    (V++[u]) X11 (4+q) h10raw
  have hq0 : q=0 := by rcases ht with h4|h13 <;> omega
  have hreset : (z+d)/10=0 := hq0
  have hzd : z+d<10 := by omega
  have hz : z<10 := by omega
  have hu : u=2*z+d := by
    dsimp only [u]
    rw [Nat.mod_eq_of_lt hzd,Nat.mod_eq_of_lt hz]
    omega
  have hX10 : X10=V++[u,4] := by
    simpa only [hq0,Nat.add_zero] using hX10raw
  have huopts := phase10_four_options r V u X11 X12 X13
    (by rw [←hX10]; exact h10) h11 h12
  have hzopts : (z=0 ∧ d=1 ∧ u=1) ∨ (z=5 ∧ d=0 ∧ u=10) := by
    rcases huopts with h1|h10 <;> omega
  refine ⟨W,V,z,u,hX9,hX10,?_⟩
  rcases hzopts with ⟨hz0,hd1,hu1⟩|⟨hz5,hd0,hu10⟩
  · have hyc := zero_input y c hy hc hz0
    exact Or.inl ⟨hyc.1,hyc.2,hz0,hd1,hu1⟩
  · have hyopts := five_input y c hy hc hz5
    exact Or.inr ⟨hyopts,hz5,hd0,hu10⟩

/-- The terminal5 counterpart of the existing terminal7 extension.
Six complete actual edges retain the moving crop and all prefix carries. -/
theorem first_crop_five_extension (r : Nat)
    (R7 R8 R9 R10 R11 R12 R13 Q7 : List Nat)
    (hroot : wordAt r 7++R7=Q7++[5])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11))
    (h11 : Accept (rightFrameAtCut r 11) (wordAt r 11++R11) (wordAt r 12++R12))
    (h12 : Accept (rightFrameAtCut r 12) (wordAt r 12++R12) (wordAt r 13++R13)) :
    ∃ P a P8 P9 P10 z u,
      wordAt r 7++R7=P++[a,5] ∧
      ((a=2 ∧ exitCarry P (lowInAt r 7)=0) ∨
       (a=4 ∧ exitCarry P (lowInAt r 7)=1) ∨
       (a=6 ∧ exitCarry P (lowInAt r 7)=1)) ∧
      wordAt r 8++R8=P8++[2*a+exitCarry P (lowInAt r 7),10,10] ∧
      wordAt r 9++R9=P9++[z,2] ∧ wordAt r 10++R10=P10++[u,4] ∧
      ((a=4 ∧ exitCarry P8 (lowInAt r 8)=0 ∧
          z=0 ∧ exitCarry P9 (lowInAt r 9)=1 ∧ u=1) ∨
       ((a=2 ∨ a=6) ∧ z=5 ∧ exitCarry P9 (lowInAt r 9)=0 ∧ u=10)) := by
  have hc7 := EightBulkCropPredecessor.first_crop_source_terminal r
    R7 R8 R9 R10 R11 Q7 5 hroot h7 h8 h9 h10
  have hQ7carry : exitCarry Q7 (lowInAt r 7)=0 := by
    rcases hc7 with h0|h2|h5|h7 <;> omega
  have hQne : Q7≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,wordAt_length,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat Q7 with hz|⟨P,a,hP⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP
    have hsource : wordAt r 7++R7=P++[a,5] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    let c := exitCarry P (lowInAt r 7)
    have hc : c≤1 := exit_bound P (lowInAt r 7) (lowInAt_le r 7)
      (fun x hx => h7.1 x (by rw [hsource]; exact List.mem_append_left [a,5] hx))
    have hcarry : (a+c)/10=0 := by
      rw [hP,exit_append] at hQ7carry
      simpa only [exitCarry,c] using hQ7carry
    have hac : a+c<10 := by omega
    have ha : a<10 := by omega
    have hda : a/10=0 := by omega
    have hma : a%10=a := Nat.mod_eq_of_lt ha
    have hmac : (a+c)%10=a+c := Nat.mod_eq_of_lt hac
    have ho := EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8
    have hcrop := ho.2.2.2
    rw [hsource,aligned_append] at hcrop
    change (NeutralRunInverse.aligned P (lowInAt r 7) (a/10)++
      [(a+c)%10+a%10,(5+(a+c)/10)%10+5])++[10]=
        [vPrevAt r 7]++(wordAt r 8++R8) at hcrop
    rw [hda,hcarry,hma,hmac] at hcrop
    have hsum : a+c+a=2*a+c := by omega
    simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd,hsum] at hcrop
    cases hw : NeutralRunInverse.aligned P (lowInAt r 7) 0 with
    | nil =>
        rw [hw] at hcrop
        have hl := congrArg List.length hcrop
        simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hw] at hcrop
        have hX8 : wordAt r 8++R8=P8++[2*a+c,10,10] := by
          have hh := congrArg List.tail hcrop
          simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append] using hh.symm
        have h8' : Accept (rightFrameAtCut r 8) (P8++[2*a+c,10,10])
            (wordAt r 9++R9) := by rw [←hX8]; exact h8
        obtain ⟨P9,P10,z,u,hX9,hX10,hopts⟩ := phase8_ten_chain r P8
          (2*a+c) (wordAt r 9++R9) (wordAt r 10++R10)
          (wordAt r 11++R11) (wordAt r 12++R12) (wordAt r 13++R13)
          h8' h9 h10 h11 h12
        have haopts : (a=2 ∧ c=0) ∨ (a=4 ∧ c=1) ∨ (a=6 ∧ c=1) := by
          rcases hopts with ⟨hy9,_,_,_,_⟩|⟨hy,_,_,_⟩
          · omega
          · rcases hy with h4|h13 <;> omega
        have hroute :
            (a=4 ∧ exitCarry P8 (lowInAt r 8)=0 ∧
              z=0 ∧ exitCarry P9 (lowInAt r 9)=1 ∧ u=1) ∨
            ((a=2 ∨ a=6) ∧ z=5 ∧ exitCarry P9 (lowInAt r 9)=0 ∧ u=10) := by
          rcases hopts with ⟨hy9,hc8,hz0,hc9,hu1⟩|⟨hy,hz5,hc9,hu10⟩
          · exact Or.inl ⟨by omega,hc8,hz0,hc9,hu1⟩
          · have ha26 : a=2 ∨ a=6 := by rcases hy with h4|h13 <;> omega
            exact Or.inr ⟨ha26,hz5,hc9,hu10⟩
        exact ⟨P,a,P8,P9,P10,z,u,hsource,haopts,hX8,hX9,hX10,hroute⟩

#print axioms phase10_four_options
#print axioms phase8_ten_chain
#print axioms first_crop_five_extension
end NeutralNineCap.EightBulkFirstCropFive
