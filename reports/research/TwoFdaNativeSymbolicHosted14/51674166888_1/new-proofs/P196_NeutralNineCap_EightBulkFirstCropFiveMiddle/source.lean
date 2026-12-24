import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! Actual continuation of the first-crop terminal5 branch.
The phase11 entry proof below extracts the already checked later part
of CorridorMiddle.phase10_one_thirteen. The existing phase16 classifier
and exact local12..14 frame transport supply the same alphabet.
Only the phase10 terminal-four input adapter is new; no clock is reset
and no earlier full returned row is replaced. -/
namespace NeutralNineCap.EightBulkFirstCropFiveMiddle

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingCropFiveMiddleOddFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.odd_five))
macro "existingCropFiveMiddleLocalFrame" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.local_frame))
macro "existingCropFiveMiddleLocalPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.local_ports))

/-- Four actual edges with the actual phase11 prefix, independent of
which earlier physical source supplied that prefix. The classification
is the established phase12/16 boundary law, reused unchanged. -/
theorem phase11_five_entry (r : Nat) (P11 : List Nat) (b : Nat)
    (X12 X13 X14 X15 : List Nat)
    (h11 : Accept (rightFrameAtCut r 11) (P11++[b,5]) X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13)
    (h13 : Accept (rightFrameAtCut r 13) X13 X14)
    (h14 : Accept (rightFrameAtCut r 14) X14 X15) :
    ((b=2 ∧ exitCarry P11 (lowInAt r 11)=0) ∨
     (b=4 ∧ exitCarry P11 (lowInAt r 11)=1) ∨
     (b=6 ∧ exitCarry P11 (lowInAt r 11)=1)) ∧
    ∃ P12, X12=P12++[2*b+exitCarry P11 (lowInAt r 11),10] ∧
      (b=4 → exitCarry P12 (lowInAt r 12)=0) := by
  have hb : b≤18 := h11.1 b (by simp)
  let d := exitCarry P11 (lowInAt r 11)
  have hd : d≤1 := exit_bound P11 (lowInAt r 11) (lowInAt_le r 11)
    (fun x hx => h11.1 x (List.mem_append_left [b,5] hx))
  let q := (b+d)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let u := (b+d)%10+b%10
  have hw11 := existingCorridorMiddleWindow11 r (P11++[b,5]) X12 h11
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [b,5] (lowInAt r 11) 5
  have hX12 : X12=P12++[u,10+q] := by
    have he := hP12.symm.trans hw11
    change P12++oddTail [b,5] d 5=X12++[10] at he
    rw [existingCropFiveMiddleOddFive b d hb hd] at he
    have hh : (P12++[u,10+q])++[10]=X12++[10] := by
      simpa only [u,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hX12cat : X12=(P12++[u])++[10+q] := by
    simpa only [List.append_assoc,List.singleton_append] using hX12
  let e := exitCarry (P12++[u]) (lowInAt r 12)
  have he : e≤1 := exit_bound (P12++[u]) (lowInAt r 12) (lowInAt_le r 12) (by
    intro x hx
    apply h12.1 x
    rw [hX12cat]
    exact List.mem_append_left [10+q] hx)
  have hw12 := existingCorridorMiddleWindow12 r X12 X13 h12
  rw [hX12cat] at hw12
  have hterminal : (10+q+e)/10+(10+q+1)%10=2 := by
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hw12
    simpa only [existingEightOuterRawLast,Nat.zero_add,List.getLastD_concat,
      exit_append,exitCarry,e] using hl
  have hq0 : q=0 := by
    have hv : (10+q+e)/10=1 := by omega
    have hm : (10+q+1)%10=1+q := by omega
    omega
  have hbd : b+d<10 := by dsimp only [q] at hq0; omega
  have hb10 : b<10 := by omega
  have hu : u=2*b+d := by
    dsimp only [u]
    rw [Nat.mod_eq_of_lt hbd,Nat.mod_eq_of_lt hb10]
    omega
  have hX12' : X12=P12++[2*b+d,10] := by
    simpa only [hq0,hu,Nat.add_zero] using hX12
  have h16 : Accept (rightFrameAtCut (r+7) 16) (P12++[2*b+d,10]) X13 := by
    rw [←existingCropFiveMiddleLocalFrame r 12 (Or.inl rfl),←hX12']
    exact h12
  have h17 : Accept (rightFrameAtCut (r+7) 17) X13 X14 := by
    rw [←existingCropFiveMiddleLocalFrame r 13 (Or.inr (Or.inl rfl))]
    exact h13
  have h18 : Accept (rightFrameAtCut (r+7) 18) X14 X15 := by
    rw [←existingCropFiveMiddleLocalFrame r 14 (Or.inr (Or.inr rfl))]
    exact h14
  have hout := EightBulkAfterSecondCrop.phase16_penultimate (r+7) P12 (2*b+d)
    X13 X14 X15 h16 h17 h18
  have hopt : (b=2 ∧ d=0) ∨ (b=4 ∧ d=1) ∨ (b=6 ∧ d=1) := by
    have hvals := hout.1
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hvals
    rcases hvals with hv|hv|hv <;> omega
  refine ⟨hopt,P12,hX12',?_⟩
  intro hb4
  have hd1 : d=1 := by omega
  have hz : 2*b+d=9 := by omega
  rw [(existingCropFiveMiddleLocalPorts r 12 (by omega)).1]
  exact hout.2 hz

private def firstImage (a c x : Nat) : Nat :=
  if x=1 then 1+(a+c)/10+a%10 else (a+c)/10+(a+1)%10

private theorem even_one_or_ten_four (a c x : Nat)
    (ha : a≤18) (hc : c≤1) (hx : x=1 ∨ x=10) :
    evenTail [a,x,4] c 1 0=[firstImage a c x,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  rcases hx with rfl|rfl
  · have hm : (1+(a+c)/10)%10=1+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
    have hd : (1+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,firstImage,hm,hd]
  · have hm : (10+(a+c)/10)%10=(a+c)/10 := by omega
    have hd : (10+(a+c)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,firstImage,hm,hd]

private theorem first_image_options (a c x b : Nat)
    (ha : a≤18) (hc : c≤1) (hx : x=1 ∨ x=10)
    (hb : b=firstImage a c x) (hB : b=2 ∨ b=4 ∨ b=6) :
    a=1 ∨ a=3 ∨ a=5 ∨ a=10 ∨ a=12 ∨ a=14 := by
  have hten : ¬ ((10 : Nat)=1) := by decide
  by_cases ha9 : a=9
  · have hm : a%10=9 := by omega
    have hm1 : (a+1)%10=0 := by omega
    have hq : (a+c)/10≤1 := by omega
    rcases hx with rfl|rfl
    all_goals simp only [firstImage,hten,ite_true,ite_false] at hb
    all_goals rcases hB with h2|h4|h6 <;> omega
  · by_cases hal : a<9
    · have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
      have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
      rcases hx with rfl|rfl
      all_goals simp only [firstImage,hten,ite_true,ite_false] at hb
      all_goals rcases hB with h2|h4|h6 <;> omega
    · have hm : a%10=a-10 := by omega
      have hm1 : (a+1)%10=a-9 := by omega
      have hq : (a+c)/10=1 := by omega
      rcases hx with rfl|rfl
      all_goals simp only [firstImage,hten,ite_true,ite_false] at hb
      all_goals rcases hB with h2|h4|h6 <;> omega

/-- Five actual edges apply the established alphabet to the two terminal4
suffixes supplied by the first-crop terminal5 continuation. All intermediate
rows and both phase11/phase12 carries belong to this unchanged chain. -/
theorem phase10_one_or_ten_four (r : Nat) (P : List Nat) (a x : Nat)
    (hx : x=1 ∨ x=10) (X11 X12 X13 X14 X15 : List Nat)
    (h10 : Accept (rightFrameAtCut r 10) (P++[a,x,4]) X11)
    (h11 : Accept (rightFrameAtCut r 11) X11 X12)
    (h12 : Accept (rightFrameAtCut r 12) X12 X13)
    (h13 : Accept (rightFrameAtCut r 13) X13 X14)
    (h14 : Accept (rightFrameAtCut r 14) X14 X15) :
    a∈[1,3,5,10,12,14] ∧
    ∃ P11 b P12, X11=P11++[b,5] ∧
      ((b=2 ∧ exitCarry P11 (lowInAt r 11)=0) ∨
       (b=4 ∧ exitCarry P11 (lowInAt r 11)=1) ∨
       (b=6 ∧ exitCarry P11 (lowInAt r 11)=1)) ∧
      X12=P12++[2*b+exitCarry P11 (lowInAt r 11),10] ∧
      (b=4 → exitCarry P12 (lowInAt r 12)=0) := by
  have ha : a≤18 := h10.1 a (by simp)
  let c := exitCarry P (lowInAt r 10)
  have hc : c≤1 := exit_bound P (lowInAt r 10) (lowInAt_le r 10)
    (fun y hy => h10.1 y (List.mem_append_left [a,x,4] hy))
  let b := firstImage a c x
  have hw10 := existingCorridorMiddleWindow10 r (P++[a,x,4]) X11 h10
  obtain ⟨P11,hP11⟩ := even_window_split P [x,4] a
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : X11=P11++[b,5] := by
    have he := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [a,x,4] c 1 0=X11++[5] at he
    rw [even_one_or_ten_four a c x ha hc hx] at he
    have hh : (P11++[b,5])++[5]=X11++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨hopts,P12,hX12,hreset⟩ := phase11_five_entry r P11 b X12 X13 X14 X15
    (by rw [←hX11]; exact h11) h12 h13 h14
  have hb246 : b=2 ∨ b=4 ∨ b=6 := by omega
  have haopts := first_image_options a c x b ha hc hx rfl hb246
  refine ⟨?_,P11,b,P12,hX11,hopts,hX12,hreset⟩
  simpa only [List.mem_cons,List.mem_nil_iff,or_false] using haopts

#print axioms phase11_five_entry
#print axioms phase10_one_or_ten_four
end NeutralNineCap.EightBulkFirstCropFiveMiddle
