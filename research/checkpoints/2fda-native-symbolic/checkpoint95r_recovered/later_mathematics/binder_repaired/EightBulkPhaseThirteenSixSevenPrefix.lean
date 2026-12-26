import P196.NeutralNineCap.EightBulkSecondCropPredecessor
import P196.N228RootSuffixObstruction.Bridge

/-! The actual phase13 [d,b,5] suffix with b=6 or7 cannot carry through
d into b. The real phase15 source alphabet forces the reset, and the
same physical windows identify the following two-cell suffix. -/
namespace NeutralNineCap.EightBulkPhaseThirteenSixSevenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private def frame13 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩

private def frame14 (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[4],[j],[],true,true,[5],[j],[],true,true,[],[5]⟩

private theorem window13 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 13) X Z) :
    window X (lowInAt r 13) 0 [2+exitCarry X (lowInAt r 13)] [] [2]=Z++[4] := by
  change Accept (frame13 (lowInAt r 13)) X Z at h
  have hb := exit_bound X (lowInAt r 13) (lowInAt_le r 13) h.1
  rcases bit_options (exitCarry X (lowInAt r 13)) hb with he|he
  all_goals simpa [frameWindow,frame13,he] using h.2.2.1

private theorem window14 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 14) X Z) :
    window X (lowInAt r 14) 0 [4+exitCarry X (lowInAt r 14)]
      [highAAt r 14] []=Z++[5] := by
  change Accept (frame14 (lowInAt r 14) (highAAt r 14)) X Z at h
  have hb := exit_bound X (lowInAt r 14) (lowInAt_le r 14) h.1
  rcases bit_options (exitCarry X (lowInAt r 14)) hb with he|he
  all_goals simpa [frameWindow,frame14,he] using h.2.2.1

private theorem quotient_bound (d c : Nat) (hd : d≤18) (hc : c≤1) :
    (d+c)/10≤1 := by omega

private theorem middle_bounds (b q : Nat) (hb : b=6 ∨ b=7) (hq : q≤1) :
    12≤2*b+q ∧ 2*b+q≤15 := by
  rcases hb with h6|h7 <;> omega

private theorem middle_small (b : Nat) (hb : b=6 ∨ b=7) : b≤7 := by
  rcases hb with h6|h7 <;> omega

private theorem image13 (d c b : Nat) (hd : d≤18) (hc : c≤1) (hb : b≤7) :
    oddTail [d,b,5] c 2=
      [(d+c)%10+d%10,2*b+(d+c)/10,10,4] := by
  have hq : (d+c)/10≤1 := quotient_bound d c hd hc
  have hbd : b/10=0 := Nat.div_eq_of_lt (by omega)
  have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hreset : (b+(d+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmod : (b+(d+c)/10)%10=b+(d+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hsum : b+(d+c)/10+b=2*b+(d+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hbd,hbm,hreset,hmod,hsum]

private theorem image14 (a c b : Nat) (ha : a≤18) (hc : c≤1)
    (hl : 12≤b) (hh : b≤15) :
    evenTail [a,b,10] c 0 4=
      [(b+(a+c)/10)%10+(a+1)%10,1+(b+1)%10,5] := by
  have hq : (a+c)/10≤1 := quotient_bound a c ha hc
  have hlow : (b+(a+c)/10)/10=1 := by omega
  have hhigh : (b+1)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hlow,hhigh]

private theorem terminal_selection (d c b : Nat)
    (hlo : 9≤d) (hd : d≤18) (hc : c≤1) (hb : b=6 ∨ b=7)
    (ht : 1+(2*b+(d+c)/10+1)%10=2 ∨
      1+(2*b+(d+c)/10+1)%10=4 ∨ 1+(2*b+(d+c)/10+1)%10=6) :
    d=9 ∧ c=0 := by
  rcases bit_options ((d+c)/10) (quotient_bound d c hd hc) with hzero|hone
  · constructor <;> omega
  · rcases hb with h6|h7
    · have hbad : (5 : Nat)=2 ∨ 5=4 ∨ 5=6 := by
        simpa only [h6,hone] using ht
      exact False.elim ((by decide : ¬((5 : Nat)=2 ∨ 5=4 ∨ 5=6)) hbad)
    · have hbad : (7 : Nat)=2 ∨ 7=4 ∨ 7=6 := by
        simpa only [h7,hone] using ht
      exact False.elim ((by decide : ¬((7 : Nat)=2 ∨ 7=4 ∨ 7=6)) hbad)

private theorem fifteenth_image (b c : Nat) (hb : b=6 ∨ b=7) (hc : c≤1) :
    evenTail [18,2*b,10] c 0 4=[2*b,2*b-8,5] := by
  rcases hb with rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

/-- The actual second-crop alphabet resets the carry before b=6 or7.
For d>=9 this identifies d and its genuine prefix carry, and retains
the exact two-cell phase15 row produced by those same windows. -/
theorem phase13_six_or_seven_prefix
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (d b : Nat)
    (hd9 : 9≤d) (hb : b=6 ∨ b=7)
    (hroot : wordAt r 13++R 13=P++[d,b,5])
    (hsteps : ∀ t, 13≤t → t<19 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    d=9 ∧ exitCarry P (lowInAt r 13)=0 ∧
      ∃ P15, wordAt r 15++R 15=P15++[2*b,2*b-8] := by
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have h13' : Accept (rightFrameAtCut r 13) (P++[d,b,5])
      (wordAt r 14++R 14) := by
    rw [←hroot]
    exact h13
  have hd : d≤18 := h13'.1 d (by simp)
  let c13 := exitCarry P (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound r 13 P [d,b,5] (wordAt r 14++R 14) h13'
  let q := (d+c13)/10
  have hq : q≤1 := quotient_bound d c13 hd hc13
  let E := (d+c13)%10+d%10
  let F := 2*b+q
  have hFbounds : 12≤F ∧ F≤15 := middle_bounds b q hb hq
  have hw13 := window13 r (P++[d,b,5]) (wordAt r 14++R 14) h13'
  obtain ⟨P14,hP14⟩ := odd_window_split P [d,b,5] (lowInAt r 13) 2
  have hX14 : wordAt r 14++R 14=P14++[E,F,10] := by
    have hh := hP14.symm.trans hw13
    change P14++oddTail [d,b,5] c13 2=(wordAt r 14++R 14)++[4] at hh
    rw [image13 d c13 b hd hc13 (middle_small b hb)] at hh
    have he : (P14++[E,F,10])++[4]=(wordAt r 14++R 14)++[4] := by
      simpa only [E,F,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h14' : Accept (rightFrameAtCut r 14) (P14++[E,F,10])
      (wordAt r 15++R 15) := by
    rw [←hX14]
    exact h14
  have hE : E≤18 := h14'.1 E (by simp)
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound r 14 P14 [E,F,10] (wordAt r 15++R 15) h14'
  let G := (F+(E+c14)/10)%10+(E+1)%10
  let V := 1+(F+1)%10
  have hw14 := window14 r (P14++[E,F,10]) (wordAt r 15++R 15) h14'
  obtain ⟨P15,hP15⟩ := even_window_split P14 [F,10] E
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hX15 : wordAt r 15++R 15=P15++[G,V] := by
    have hh := hP15.symm.trans hw14
    change P15++evenTail [E,F,10] c14 0 4=(wordAt r 15++R 15)++[5] at hh
    rw [image14 E c14 F hE hc14 hFbounds.1 hFbounds.2] at hh
    have he : (P15++[G,V])++[5]=(wordAt r 15++R 15)++[5] := by
      simpa only [G,V,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hshort15 : wordAt r 15++R 15=(P15++[G])++[V] := by
    simpa only [List.append_assoc,List.singleton_append] using hX15
  have hterminal := EightBulkSecondCropPredecessor.second_crop_source_terminal r
    (R 15) (R 16) (R 17) (R 18) (R 19) (P15++[G]) V hshort15
    (hsteps 15 (by decide) (by decide))
    (hsteps 16 (by decide) (by decide))
    (hsteps 17 (by decide) (by decide))
    (hsteps 18 (by decide) (by decide))
  have hchoices : V=2 ∨ V=4 ∨ V=6 := by
    rcases hterminal with h2|h4|h6
    · exact Or.inl h2.1
    · exact Or.inr (Or.inl h4.1)
    · exact Or.inr (Or.inr h6.1)
  have hselect := terminal_selection d c13 b hd9 hd hc13 hb hchoices
  have hE18 : E=18 := by
    change (d+c13)%10+d%10=18
    rw [hselect.1,hselect.2]
  have hq0 : q=0 := by
    change (d+c13)/10=0
    rw [hselect.1,hselect.2]
  have hF : F=2*b := by
    dsimp only [F]
    rw [hq0,Nat.add_zero]
  have hfinal : wordAt r 15++R 15=P15++[2*b,2*b-8] := by
    have hh := hP15.symm.trans hw14
    change P15++evenTail [E,F,10] c14 0 4=(wordAt r 15++R 15)++[5] at hh
    rw [hE18,hF,fifteenth_image b c14 hb hc14] at hh
    have he : (P15++[2*b,2*b-8])++[5]=(wordAt r 15++R 15)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  exact ⟨hselect.1,hselect.2,P15,hfinal⟩

#print axioms phase13_six_or_seven_prefix
end NeutralNineCap.EightBulkPhaseThirteenSixSevenPrefix
