import P196.Boundaries.Seam76.LiteralBridge.PeriodicAdapter
import P196.Boundaries.Seam152.CarrySeparation.RepairedUniform

namespace N76UniformCapGluing

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform

abbrev CapFrame := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The original literal frames have one extra output cell on each side. -/
structure Shape (f : CapFrame) : Prop where
  lowIn : f.lowIn ≤ 1
  highIn : f.highIn ≤ 1
  lowHead0 : f.lowHead0.length = 1
  lowHead1 : f.lowHead1.length = 1
  highLeft : f.highLeft1.length = f.highLeft0.length
  highRight : f.highRight1.length = f.highRight0.length
  highSum : f.highLeft0.length + f.highRight0.length = 1
  targetSum : f.targetLeft.length + f.targetRight.length = 1

/-- Keep the physical left port and replace the right port by uniform data. -/
def leftFrame (f : CapFrame) (c d v : Nat) : CapFrame :=
  { f with
    highIn := c
    lowHead0 := [d]
    lowHead1 := [d]
    highRight0 := List.replicate f.highRight0.length d
    highRight1 := List.replicate f.highRight0.length d
    suffix0 := true
    suffix1 := true
    targetRight := List.replicate f.targetRight.length v }

/-- Keep the physical right port and replace the left port by uniform data. -/
def rightFrame (f : CapFrame) (c d v : Nat) : CapFrame :=
  { f with
    lowIn := c
    highLeft0 := List.replicate f.highLeft0.length d
    highLeft1 := List.replicate f.highLeft0.length d
    prefix0 := true
    prefix1 := true
    targetLeft := List.replicate f.targetLeft.length v }

def loPad (f : CapFrame) (Q : List Nat) : List Nat :=
  if exitCarry Q f.lowIn = 0 then f.lowHead0 else f.lowHead1

def hiPad (f : CapFrame) (Q : List Nat) : List Nat :=
  if exitCarry Q.reverse f.highIn = 0 then f.highLeft0 else f.highLeft1

def endPad (f : CapFrame) (Q : List Nat) : List Nat :=
  if exitCarry Q f.lowIn = 0 then f.highRight0 else f.highRight1

def lowOperand (f : CapFrame) (Q : List Nat) : List Nat :=
  digits Q f.lowIn ++ loPad f Q

def highOperand (f : CapFrame) (Q : List Nat) : List Nat :=
  hiPad f Q ++ (digits Q.reverse f.highIn).reverse ++ endPad f Q

theorem frameWindow_operands (f : CapFrame) (Q : List Nat) :
    frameWindow f Q = List.zipWith (·+·) (lowOperand f Q) (highOperand f Q) := by
  simp only [frameWindow,window,lowOperand,highOperand,loPad,hiPad,endPad,List.append_assoc]

theorem selected_hi_length (f : CapFrame) (Q : List Nat) (hf : Shape f) :
    (hiPad f Q).length = f.highLeft0.length := by
  unfold hiPad
  split
  · rfl
  · exact hf.highLeft

theorem selected_end_length (f : CapFrame) (Q : List Nat) (hf : Shape f) :
    (endPad f Q).length = f.highRight0.length := by
  unfold endPad
  split
  · rfl
  · exact hf.highRight

theorem selected_lo_length (f : CapFrame) (Q : List Nat) (hf : Shape f) :
    (loPad f Q).length = 1 := by
  unfold loPad
  split
  · exact hf.lowHead0
  · exact hf.lowHead1

/-- Joining equal-length operand prefixes also joins their exact raw sums. -/
theorem zip_uniform_join (A B C D : List Nat) (d n : Nat)
    (h : A.length = B.length) :
    List.zipWith (·+·) (A ++ List.replicate n d ++ C)
      (B ++ List.replicate n d ++ D) =
      List.zipWith (·+·) A B ++ List.replicate n (d+d) ++ List.zipWith (·+·) C D := by
  simpa only [pad,List.append_assoc] using zip_pad A B C D d d n h

/-- Delete the shared artificial uniform leading cell after zipping. -/
theorem zip_tail_of_heads (A B : List Nat) (d : Nat)
    (ha : ∃ A', A = d::A') (hb : ∃ B', B = d::B') :
    List.zipWith (·+·) A.tail B.tail = (List.zipWith (·+·) A B).tail := by
  obtain ⟨A',rfl⟩ := ha
  obtain ⟨B',rfl⟩ := hb
  rfl

/-- Pure list algebra for the two physical alignments.  The two cap sums
share exactly one artificial uniform output cell. -/
theorem raw_join (DL HL DR HR L H R : List Nat) (d n : Nat)
    (hlen : DL.length = HL.length) (hsum : H.length + R.length = 1)
    (hDR : ∃ D, DR = d::D) (hHR : ∃ E, HR = d::E) :
    List.zipWith (·+·) (DL ++ List.replicate n d ++ DR ++ L)
      (H ++ HL ++ List.replicate n d ++ HR ++ R) =
    List.zipWith (·+·) (DL ++ [d]) (H ++ HL ++ List.replicate R.length d) ++
      List.replicate n (d+d) ++
      (List.zipWith (·+·) (DR ++ L) (List.replicate H.length d ++ HR ++ R)).tail := by
  obtain ⟨Dr,rfl⟩ := hDR
  obtain ⟨Hr,rfl⟩ := hHR
  cases H with
  | nil =>
    cases R with
    | nil => simp at hsum
    | cons r R =>
      have hz : R.length = 0 := by simpa using hsum
      have hr : R = [] := List.length_eq_zero_iff.mp hz
      subst R
      have hj := zip_uniform_join (DL++[d]) (HL++[d]) (Dr++L) (Hr++[r]) d n
        (by simp only [List.length_append,List.length_cons,List.length_nil,hlen])
      simpa only [List.length_nil,List.length_cons,List.replicate_zero,
        List.replicate_succ,List.nil_append,List.append_nil,List.cons_append,
        List.zipWith_cons_cons,List.tail_cons,List.append_assoc,rep_slide] using hj
  | cons h H =>
    have hzH : H.length = 0 := by simp only [List.length_cons] at hsum; omega
    have hzR : R.length = 0 := by simp only [List.length_cons] at hsum; omega
    have hH : H = [] := List.length_eq_zero_iff.mp hzH
    have hR : R = [] := List.length_eq_zero_iff.mp hzR
    subst H
    subst R
    have hj := zip_uniform_join (DL++[d]) (h::HL) (Dr++L) (d::Hr) d n
      (by simp only [List.length_append,List.length_cons,List.length_nil,hlen])
    simpa only [List.length_nil,List.length_cons,List.replicate_zero,
      List.replicate_succ,List.nil_append,List.append_nil,List.cons_append,
      List.zipWith_cons_cons,List.tail_cons,List.append_assoc,rep_slide] using hj

/-- Two reset exits isolate an arbitrary uniform middle in both directions. -/
theorem normalizations_join (A B : List Nat) (u c li hi n : Nat)
    (hA : exitCarry A li = c) (hB : exitCarry B.reverse hi = c)
    (hc : (u+c)/10 = c) :
    digits (A ++ List.replicate n u ++ B) li =
      digits A li ++ List.replicate n ((u+c)%10) ++ digits B c ∧
    (digits (A ++ List.replicate n u ++ B).reverse hi).reverse =
      (digits A.reverse c).reverse ++ List.replicate n ((u+c)%10) ++
        (digits B.reverse hi).reverse ∧
    exitCarry (A ++ List.replicate n u ++ B) li = exitCarry B c ∧
    exitCarry (A ++ List.replicate n u ++ B).reverse hi = exitCarry A.reverse c := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [digits_append,exit_append,hA,digits_rep u c n hc,exit_rep u c n hc,
      List.append_assoc]
  · simp only [List.reverse_append,List.reverse_replicate,digits_append,exit_append,
      hB,digits_rep u c n hc,exit_rep u c n hc,List.append_assoc]
  · simp only [exit_append,hA,exit_rep u c n hc]
  · simp only [List.reverse_append,List.reverse_replicate,exit_append,hB,exit_rep u c n hc]

/-- Exact raw window gluing, with physical exit-dependent pads unchanged. -/
theorem frameWindow_join (f : CapFrame) (A B : List Nat) (u c d n : Nat)
    (hf : Shape f) (hA : exitCarry A f.lowIn = c)
    (hB : exitCarry B.reverse f.highIn = c) (hc : (u+c)/10 = c)
    (hd : (u+c)%10 = d)
    (hDR : ∃ D, digits B c = d::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse = d::E) :
    frameWindow f (A ++ List.replicate n u ++ B) =
      frameWindow (leftFrame f c d (d+d)) A ++ List.replicate n (d+d) ++
      (frameWindow (rightFrame f c d (d+d)) B).tail := by
  obtain ⟨hlo,hhi,hexlo,hexhi⟩ := normalizations_join A B u c f.lowIn f.highIn n hA hB hc
  rw [hd] at hlo hhi
  simp only [List.append_assoc] at hlo hhi hexlo hexhi
  let L := if exitCarry B c = 0 then f.lowHead0 else f.lowHead1
  let H := if exitCarry A.reverse c = 0 then f.highLeft0 else f.highLeft1
  let R := if exitCarry B c = 0 then f.highRight0 else f.highRight1
  have hHlen : H.length = f.highLeft0.length := by
    dsimp [H]
    split
    · rfl
    · exact hf.highLeft
  have hRlen : R.length = f.highRight0.length := by
    dsimp [R]
    split
    · rfl
    · exact hf.highRight
  have hs : H.length + R.length = 1 := by rw [hHlen,hRlen]; exact hf.highSum
  have hr := raw_join (digits A f.lowIn) (digits A.reverse c).reverse
    (digits B c) (digits B.reverse f.highIn).reverse L H R d n
    (by simp only [digits_length,List.length_reverse]) hs hDR hHR
  rw [hHlen,hRlen] at hr
  simpa only [frameWindow,window,leftFrame,rightFrame,hexlo,hexhi,hlo,hhi,
    ite_self,L,H,R,List.append_assoc] using hr

/-- The same artificial output cell cancels for either border location. -/
theorem target_join (TL TR ZA ZB : List Nat) (v n : Nat)
    (hsum : TL.length + TR.length = 1) (hZB : ∃ Z, ZB = v::Z) :
    (TL ++ ZA ++ List.replicate TR.length v) ++ List.replicate n v ++
      (List.replicate TL.length v ++ ZB ++ TR).tail =
      TL ++ (ZA ++ List.replicate n v ++ ZB) ++ TR := by
  obtain ⟨Z,rfl⟩ := hZB
  cases TL with
  | nil =>
    have hr : TR.length = 1 := by simpa using hsum
    simp only [hr,List.length_nil,List.replicate_zero,List.replicate_succ,
      List.nil_append,List.append_nil,List.cons_append,List.tail_cons,List.append_assoc,rep_slide]
  | cons a TL =>
    have hzT : TL.length = 0 := by simp only [List.length_cons] at hsum; omega
    have hzR : TR.length = 0 := by simp only [List.length_cons] at hsum; omega
    have hT : TL = [] := List.length_eq_zero_iff.mp hzT
    have hR : TR = [] := List.length_eq_zero_iff.mp hzR
    subst TL
    subst TR
    simp only [List.length_nil,List.length_cons,List.replicate_zero,List.replicate_succ,
      List.nil_append,List.append_nil,List.cons_append,List.tail_cons,List.append_assoc]

/-- Two accepted synthetic cap edges yield one complete original-frame edge.
The uniform middle length n is arbitrary; all physical guards are retained. -/
theorem accept_join (f : CapFrame) (A B ZA ZB : List Nat) (u c d n : Nat)
    (hf : Shape f) (hu : u ≤ 18) (hA : exitCarry A f.lowIn = c)
    (hB : exitCarry B.reverse f.highIn = c) (hc : (u+c)/10 = c)
    (hd : (u+c)%10 = d)
    (hDR : ∃ D, digits B c = d::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse = d::E)
    (hZB : ∃ Z, ZB = (d+d)::Z)
    (ha : Accept (leftFrame f c d (d+d)) A ZA)
    (hb : Accept (rightFrame f c d (d+d)) B ZB) :
    Accept f (A ++ List.replicate n u ++ B) (ZA ++ List.replicate n (d+d) ++ ZB) := by
  obtain ⟨hlo,hhi,hexlo,hexhi⟩ := normalizations_join A B u c f.lowIn f.highIn n hA hB hc
  rcases ha with ⟨hAB,hAP,hAW,_⟩
  rcases hb with ⟨hBB,_,hBW,hBS⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    simp only [List.mem_append,List.mem_replicate] at hx
    rcases hx with (hx | ⟨_,rfl⟩) | hx
    · exact hAB x hx
    · exact hu
    · exact hBB x hx
  · simpa only [leftFrame,hexhi] using hAP
  · rw [frameWindow_join f A B u c d n hf hA hB hc hd hDR hHR,hAW,hBW]
    exact target_join f.targetLeft f.targetRight ZA ZB (d+d) n hf.targetSum hZB
  · simpa only [rightFrame,hexlo] using hBS

#print axioms normalizations_join
#print axioms raw_join
#print axioms frameWindow_join
#print axioms accept_join
end N76UniformCapGluing
