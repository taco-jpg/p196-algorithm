import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkPhaseThirteenSixSevenPrefix
import P196.NeutralNineCap.EightBulkSecondCropFourPrefix

/-! Follow the actual phase9 [18,9,10,0,2] route through the second
moving crop. The original same-row prefixes are retained throughout;
the longer endpoint also retains the actual phase19 and20 edges. -/
namespace NeutralNineCap.EightBulkPhaseNineEighteenNineProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LaterProfile (r : Nat) (R : Nat → List Nat) : Prop :=
  ∃ P11 P13 P15,
    wordAt r 11++R 11=P11++[8,1,2,5] ∧
    exitCarry P11 (lowInAt r 11)=0 ∧
    wordAt r 13++R 13=P13++[9,6,5] ∧
    exitCarry P13 (lowInAt r 13)=0 ∧
    wordAt r 15++R 15=P15++[12,4]

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private theorem image9 (c : Nat) (hc : c≤1) :
    oddTail [18,9,10,0,2] c 5=[17+c,0,1,1,4,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image10 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [17+c,0,1,1,4] d 1 0=[8+c,1,2,5,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem image11 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [8+c,1,2,5] d 5=
      [(8+c+d)%10+(8+c)%10,2+(8+c+d)/10,4,10,10] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem middle_quotient_bound (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (8+c+d)/10≤1 := by omega

private theorem middle_options (q : Nat) (hq : q≤1) : 6+q=6 ∨ 6+q=7 := by
  rcases bit_options q hq with h0|h1
  · exact Or.inl (by rw [h0])
  · exact Or.inr (by rw [h1])

private theorem image12 (a c q : Nat) (ha : a≤18) (hc : c≤1) (hq : q≤1) :
    evenTail [a,2+q,4,10] c 1 0=
      [2+q+(a+c)/10+a%10,6+q,5,2] := by
  have hd : (a+c)/10≤1 := quotient_bound a c ha hc
  have hlow : (2+q+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hlowmod : (2+q+(a+c)/10)%10=2+q+(a+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hhigh : (2+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hhighmod : (2+q)%10=2+q := Nat.mod_eq_of_lt (by omega)
  have hsum : 4+(2+q)=6+q := by omega
  simp [evenTail,digits,exitCarry,hlow,hlowmod,hhigh,hhighmod,hsum]


private theorem thirteenth_lower (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1) :
    9≤2+(8+c+d)/10+
      (((8+c+d)%10+(8+c)%10)+e)/10+
      ((8+c+d)%10+(8+c)%10)%10 := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;> decide

private theorem thirteenth_select (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h : 2+(8+c+d)/10+
      (((8+c+d)%10+(8+c)%10)+e)/10+
      ((8+c+d)%10+(8+c)%10)%10=9) :
    c=0 ∧ d=0 := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    rcases bit_options e he with rfl|rfl <;>
    constructor <;> omega

private theorem twelve_carry (c : Nat)
    (h : EightBulkSecondCropFourPrefix.FourPrefixOptions 12 c) : c=1 := by
  rcases h with h10|h11|h12|h13
  · exact False.elim ((by decide : (12 : Nat)≠10) h10.1)
  · exact False.elim ((by decide : (12 : Nat)≠11) h11.1)
  · exact h12.2
  · exact False.elim ((by decide : (12 : Nat)≠13) h13.1)


/-- The actual phase9 prefix resets and its following rows share the
phase11 and phase13 zero-carry prefixes selected by the second crop. -/
theorem phase9_eighteen_nine_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 9++R 9=P++[18,9,10,0,2])
    (hsteps : ∀ t, 9≤t → t<19 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    exitCarry P (lowInAt r 9)=0 ∧ LaterProfile r R := by
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (P++[18,9,10,0,2])
      (wordAt r 10++R 10) := by
    rw [←hroot]
    exact h9
  let c9 := exitCarry P (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound r 9 P [18,9,10,0,2] (wordAt r 10++R 10) h9'
  have hw9 := existingCorridorAdvanceWindow9 r (P++[18,9,10,0,2])
    (wordAt r 10++R 10) h9'
  obtain ⟨P10,hP10⟩ := odd_window_split P [18,9,10,0,2] (lowInAt r 9) 5
  have hX10 : wordAt r 10++R 10=P10++[17+c9,0,1,1,4] := by
    have hh := hP10.symm.trans hw9
    change P10++oddTail [18,9,10,0,2] c9 5=(wordAt r 10++R 10)++[10] at hh
    rw [image9 c9 hc9] at hh
    have he : (P10++[17+c9,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10' : Accept (rightFrameAtCut r 10) (P10++[17+c9,0,1,1,4])
      (wordAt r 11++R 11) := by
    rw [←hX10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10 [17+c9,0,1,1,4]
    (wordAt r 11++R 11) h10'
  have hw10 := existingCorridorMiddleWindow10 r (P10++[17+c9,0,1,1,4])
    (wordAt r 11++R 11) h10'
  obtain ⟨P11,hP11⟩ := even_window_split P10 [0,1,1,4] (17+c9)
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hX11 : wordAt r 11++R 11=P11++[8+c9,1,2,5] := by
    have hh := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [17+c9,0,1,1,4] c10 1 0=(wordAt r 11++R 11)++[5] at hh
    rw [image10 c9 c10 hc9 hc10] at hh
    have he : (P11++[8+c9,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h11' : Accept (rightFrameAtCut r 11) (P11++[8+c9,1,2,5])
      (wordAt r 12++R 12) := by
    rw [←hX11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11 [8+c9,1,2,5]
    (wordAt r 12++R 12) h11'
  let q := (8+c9+c11)/10
  let E := (8+c9+c11)%10+(8+c9)%10
  have hq : q≤1 := middle_quotient_bound c9 c11 hc9 hc11
  have hw11 := existingCorridorMiddleWindow11 r (P11++[8+c9,1,2,5])
    (wordAt r 12++R 12) h11'
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [8+c9,1,2,5] (lowInAt r 11) 5
  have hX12 : wordAt r 12++R 12=P12++[E,2+q,4,10] := by
    have hh := hP12.symm.trans hw11
    change P12++oddTail [8+c9,1,2,5] c11 5=(wordAt r 12++R 12)++[10] at hh
    rw [image11 c9 c11 hc9 hc11] at hh
    have he : (P12++[E,2+q,4,10])++[10]=(wordAt r 12++R 12)++[10] := by
      simpa only [E,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm


  have h12' : Accept (rightFrameAtCut r 12) (P12++[E,2+q,4,10])
      (wordAt r 13++R 13) := by
    rw [←hX12]
    exact h12
  have hE : E≤18 := h12'.1 E (by simp)
  let c12 := exitCarry P12 (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound r 12 P12 [E,2+q,4,10]
    (wordAt r 13++R 13) h12'
  let D := 2+q+(E+c12)/10+E%10
  have hD9 : 9≤D := thirteenth_lower c9 c11 c12 hc9 hc11 hc12
  have hw12 := existingCorridorMiddleWindow12 r (P12++[E,2+q,4,10])
    (wordAt r 13++R 13) h12'
  obtain ⟨P13,hP13⟩ := even_window_split P12 [2+q,4,10] E
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hX13 : wordAt r 13++R 13=P13++[D,6+q,5] := by
    have hh := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [E,2+q,4,10] c12 1 0=(wordAt r 13++R 13)++[2] at hh
    rw [image12 E c12 q hE hc12 hq] at hh
    have he : (P13++[D,6+q,5])++[2]=(wordAt r 13++R 13)++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hlate := EightBulkPhaseThirteenSixSevenPrefix.phase13_six_or_seven_prefix
    r R P13 D (6+q) hD9 (middle_options q hq) hX13
    (fun t htlo hthi => hsteps t (Nat.le_trans (by decide : 9≤13) htlo) hthi)
  have hselect := thirteenth_select c9 c11 c12 hc9 hc11 hc12 hlate.1
  have hc9zero : c9=0 := hselect.1
  have hc11zero : c11=0 := hselect.2
  have hqzero : q=0 := by
    dsimp only [q]
    rw [hc9zero,hc11zero]
  obtain ⟨P15,hX15⟩ := hlate.2.2
  have hX11final : wordAt r 11++R 11=P11++[8,1,2,5] := by
    simpa only [hc9zero,Nat.add_zero] using hX11
  have hX13final : wordAt r 13++R 13=P13++[9,6,5] := by
    simpa only [hlate.1,hqzero,Nat.add_zero] using hX13
  have hX15final : wordAt r 15++R 15=P15++[12,4] := by
    simpa only [hqzero,Nat.add_zero,Nat.reduceMul,Nat.reduceSub] using hX15
  exact ⟨hc9zero,P11,P13,P15,hX11final,hc11zero,hX13final,hlate.2.1,hX15final⟩

/-- With the actual two following edges, the same phase15 prefix must
carry one. No phase19 or20 edge is inferred from a shorter corridor. -/
theorem phase9_eighteen_nine_second_crop_profile
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hroot : wordAt r 9++R 9=P++[18,9,10,0,2])
    (hsteps : ∀ t, 9≤t → t<21 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    exitCarry P (lowInAt r 9)=0 ∧
    ∃ P11 P13 P15,
      wordAt r 11++R 11=P11++[8,1,2,5] ∧
      exitCarry P11 (lowInAt r 11)=0 ∧
      wordAt r 13++R 13=P13++[9,6,5] ∧
      exitCarry P13 (lowInAt r 13)=0 ∧
      wordAt r 15++R 15=P15++[12,4] ∧
      exitCarry P15 (lowInAt r 15)=1 := by
  obtain ⟨hc9,hprofile⟩ := phase9_eighteen_nine_profile r R P hroot
    (fun t htlo hthi => hsteps t htlo (Nat.lt_trans hthi (by decide : 19<21)))
  obtain ⟨P11,P13,P15,h11,hc11,h13,hc13,h15⟩ := hprofile
  have hoptions := EightBulkSecondCropFourPrefix.phase15_four_prefix_options
    r (R 15) (R 16) (R 17) (R 18) (R 19) (R 20) (R 21) P15 12 h15
    (hsteps 15 (by decide) (by decide))
    (hsteps 16 (by decide) (by decide))
    (hsteps 17 (by decide) (by decide))
    (hsteps 18 (by decide) (by decide))
    (hsteps 19 (by decide) (by decide))
    (hsteps 20 (by decide) (by decide))
  exact ⟨hc9,P11,P13,P15,h11,hc11,h13,hc13,h15,
    twelve_carry (exitCarry P15 (lowInAt r 15)) hoptions.1⟩

#print axioms phase9_eighteen_nine_profile
#print axioms phase9_eighteen_nine_second_crop_profile
end NeutralNineCap.EightBulkPhaseNineEighteenNineProfile
