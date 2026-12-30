import P196.Boundaries.Seam152.CarrySeparation.SevenFrameLiteralBridge

/-! Exact finite-cap separation across a nonconstant periodic interface.
The left and right normalization carries and the three boundary digits are
independent data. Every physical exterior guard remains in the joined frame. -/
namespace PeriodicCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
abbrev CapFrame := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def leftFrame (f : CapFrame) (cR lowB highB vFirst : Nat) : CapFrame :=
  { f with
    highIn := cR
    lowHead0 := [lowB]
    lowHead1 := [lowB]
    highRight0 := List.replicate f.highRight0.length highB
    highRight1 := List.replicate f.highRight0.length highB
    suffix0 := true
    suffix1 := true
    targetRight := List.replicate f.targetRight.length vFirst }

def rightFrame (f : CapFrame) (cL highA vPrev : Nat) : CapFrame :=
  { f with
    lowIn := cL
    highLeft0 := List.replicate f.highLeft0.length highA
    highLeft1 := List.replicate f.highLeft0.length highA
    prefix0 := true
    prefix1 := true
    targetLeft := List.replicate f.targetLeft.length vPrev }

theorem normalizations_join (A B : List Nat) (li hi cL cR : Nat)
    (hA : exitCarry A li = cL) (hB : exitCarry B.reverse hi = cR) :
    digits (A++B) li = digits A li ++ digits B cL ∧
    (digits (A++B).reverse hi).reverse =
      (digits A.reverse cR).reverse ++ (digits B.reverse hi).reverse ∧
    exitCarry (A++B) li = exitCarry B cL ∧
    exitCarry (A++B).reverse hi = exitCarry A.reverse cR := by
  simp [digits_append,exit_append,List.reverse_append,hA,hB]

/-- The two synthetic windows overlap in one actual output coefficient. -/
theorem raw_join (DL HL DR HR L H R : List Nat) (lowB highB highA : Nat)
    (hlen : DL.length = HL.length) (hsum : H.length + R.length = 1)
    (hDR : ∃ D, DR = lowB::D) (hHR : ∃ E, HR = highB::E)
    (hHL : ∃ F, HL = F++[highA]) :
    List.zipWith (·+·) (DL++DR++L) (H++HL++HR++R) =
    List.zipWith (·+·) (DL++[lowB])
      (H++HL++List.replicate R.length highB) ++
    (List.zipWith (·+·) (DR++L)
      (List.replicate H.length highA++HR++R)).tail := by
  obtain ⟨Dr,rfl⟩ := hDR
  obtain ⟨Hr,rfl⟩ := hHR
  cases H with
  | nil =>
    cases R with
    | nil => simp at hsum
    | cons r R =>
      have hz : R.length=0 := by simpa using hsum
      have hr : R=[] := List.length_eq_zero_iff.mp hz
      subst R
      have hl : (DL++[lowB]).length=(HL++[highB]).length := by
        simp only [List.length_append,List.length_cons,List.length_nil,hlen]
      have hj := @List.zipWith_append Nat Nat Nat (·+·)
        (DL++[lowB]) (Dr++L) (HL++[highB]) (Hr++[r]) hl
      simpa only [List.length_nil,List.length_cons,List.replicate_zero,
        List.replicate_succ,List.nil_append,List.append_nil,List.cons_append,
        List.zipWith_cons_cons,List.tail_cons,List.append_assoc] using hj
  | cons h H =>
    have hzH : H.length=0 := by simp only [List.length_cons] at hsum; omega
    have hzR : R.length=0 := by simp only [List.length_cons] at hsum; omega
    have hH : H=[] := List.length_eq_zero_iff.mp hzH
    have hR : R=[] := List.length_eq_zero_iff.mp hzR
    subst H
    subst R
    obtain ⟨F,rfl⟩ := hHL
    have hl : (DL++[lowB]).length=(h::(F++[highA])).length := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hlen ⊢
      omega
    have hj := @List.zipWith_append Nat Nat Nat (·+·)
      (DL++[lowB]) (Dr++L) (h::(F++[highA])) (highB::Hr) hl
    simpa only [List.length_nil,List.length_cons,List.replicate_zero,
      List.replicate_succ,List.nil_append,List.append_nil,List.cons_append,
      List.zipWith_cons_cons,List.tail_cons,List.append_assoc] using hj

theorem frameWindow_join (f : CapFrame) (A B : List Nat)
    (cL cR lowB highB highA vFirst vPrev : Nat)
    (hleft : f.highLeft1.length=f.highLeft0.length)
    (hright : f.highRight1.length=f.highRight0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1) (hA : exitCarry A f.lowIn=cL)
    (hB : exitCarry B.reverse f.highIn=cR)
    (hDR : ∃ D, digits B cL=lowB::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse=highB::E)
    (hHL : ∃ F, (digits A.reverse cR).reverse=F++[highA]) :
    frameWindow f (A++B) =
      frameWindow (leftFrame f cR lowB highB vFirst) A ++
      (frameWindow (rightFrame f cL highA vPrev) B).tail := by
  obtain ⟨hlo,hhi,hexlo,hexhi⟩ :=
    normalizations_join A B f.lowIn f.highIn cL cR hA hB
  let L := if exitCarry B cL=0 then f.lowHead0 else f.lowHead1
  let H := if exitCarry A.reverse cR=0 then f.highLeft0 else f.highLeft1
  let R := if exitCarry B cL=0 then f.highRight0 else f.highRight1
  have hHlen : H.length=f.highLeft0.length := by
    dsimp [H]
    split
    · rfl
    · exact hleft
  have hRlen : R.length=f.highRight0.length := by
    dsimp [R]
    split
    · rfl
    · exact hright
  have hs : H.length+R.length=1 := by rw [hHlen,hRlen]; exact hsum
  have hr := raw_join (digits A f.lowIn) (digits A.reverse cR).reverse
    (digits B cL) (digits B.reverse f.highIn).reverse L H R lowB highB highA
    (by simp only [digits_length,List.length_reverse]) hs hDR hHR hHL
  rw [hHlen,hRlen] at hr
  simpa only [frameWindow,window,leftFrame,rightFrame,hexlo,hexhi,hlo,hhi,
    ite_self,L,H,R,List.append_assoc] using hr

theorem target_join (TL TR ZA ZB : List Nat) (vFirst vPrev : Nat)
    (hsum : TL.length+TR.length=1) (hZB : ∃ Z, ZB=vFirst::Z) :
    (TL++ZA++List.replicate TR.length vFirst) ++
      (List.replicate TL.length vPrev++ZB++TR).tail =
      TL++(ZA++ZB)++TR := by
  obtain ⟨Z,rfl⟩ := hZB
  cases TL with
  | nil =>
    have hr : TR.length=1 := by simpa using hsum
    simp only [hr,List.length_nil,List.replicate_zero,List.replicate_succ,
      List.nil_append,List.append_nil,List.cons_append,List.tail_cons,List.append_assoc]
  | cons a TL =>
    have hzT : TL.length=0 := by simp only [List.length_cons] at hsum; omega
    have hzR : TR.length=0 := by simp only [List.length_cons] at hsum; omega
    have hT : TL=[] := List.length_eq_zero_iff.mp hzT
    have hR : TR=[] := List.length_eq_zero_iff.mp hzR
    subst TL
    subst TR
    simp only [List.length_nil,List.length_cons,List.replicate_zero,List.replicate_succ,
      List.nil_append,List.append_nil,List.cons_append,List.tail_cons,List.append_assoc]

/-- Compatible complete synthetic edges glue to one complete original edge.
The two boundary carries need not coincide. -/
theorem accept_join (f : CapFrame) (A B ZA ZB : List Nat)
    (cL cR lowB highB highA vFirst vPrev : Nat)
    (hleft : f.highLeft1.length=f.highLeft0.length)
    (hright : f.highRight1.length=f.highRight0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1) (hA : exitCarry A f.lowIn=cL)
    (hB : exitCarry B.reverse f.highIn=cR)
    (hDR : ∃ D, digits B cL=lowB::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse=highB::E)
    (hHL : ∃ F, (digits A.reverse cR).reverse=F++[highA])
    (hZB : ∃ Z, ZB=vFirst::Z)
    (ha : Accept (leftFrame f cR lowB highB vFirst) A ZA)
    (hb : Accept (rightFrame f cL highA vPrev) B ZB) :
    Accept f (A++B) (ZA++ZB) := by
  obtain ⟨hlo,hhi,hexlo,hexhi⟩ :=
    normalizations_join A B f.lowIn f.highIn cL cR hA hB
  rcases ha with ⟨hAB,hAP,hAW,_⟩
  rcases hb with ⟨hBB,_,hBW,hBS⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hAB x hx
    · exact hBB x hx
  · simpa only [leftFrame,hexhi] using hAP
  · rw [frameWindow_join f A B cL cR lowB highB highA vFirst vPrev
      hleft hright hsum htarget hA hB hDR hHR hHL,hAW,hBW]
    exact target_join f.targetLeft f.targetRight ZA ZB vFirst vPrev htarget hZB
  · simpa only [rightFrame,hexlo] using hBS

private theorem left_window_length (f : CapFrame) (A : List Nat)
    (cR lowB highB vFirst : Nat) (hleft : f.highLeft1.length=f.highLeft0.length)
    (hright : f.highRight1.length=f.highRight0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1) :
    (frameWindow (leftFrame f cR lowB highB vFirst) A).length=A.length+1 := by
  simp only [frameWindow,window,leftFrame,ite_self,List.length_zipWith,
    List.length_append,List.length_reverse,digits_length,List.length_cons,
    List.length_nil,List.length_replicate]
  split
  · have hs := hsum
    omega
  · have hs := hsum
    have hh := hleft
    omega

private theorem left_target_length (f : CapFrame) (ZA : List Nat)
    (cR lowB highB vFirst : Nat) (hleft : f.highLeft1.length=f.highLeft0.length)
    (hright : f.highRight1.length=f.highRight0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1) :
    ((leftFrame f cR lowB highB vFirst).targetLeft++ZA++
      (leftFrame f cR lowB highB vFirst).targetRight).length=ZA.length+1 := by
  simp only [leftFrame,List.length_append,List.length_replicate]
  have hs := htarget
  omega

private theorem right_window_head (f : CapFrame) (B : List Nat)
    (cL highA vPrev lowB highB : Nat)
    (hDR : ∃ D, digits B cL=lowB::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse=highB::E) :
    frameWindow (rightFrame f cL highA vPrev) B =
      (lowB+(if f.highLeft0.length=0 then highB else highA)) ::
      (frameWindow (rightFrame f cL highA vPrev) B).tail := by
  obtain ⟨D,hD⟩ := hDR
  obtain ⟨E,hE⟩ := hHR
  simp only [frameWindow,window,rightFrame,ite_self,hD,hE,List.cons_append]
  cases f.highLeft0.length <;>
    simp only [List.replicate_zero,List.replicate_succ,List.nil_append,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,Nat.add_eq_zero_iff,
      Nat.succ_ne_zero,ite_true,ite_false]

private theorem right_target_head (f : CapFrame) (ZB : List Nat)
    (cL highA vFirst vPrev : Nat) (hZB : ∃ Z, ZB=vFirst::Z) :
    ((rightFrame f cL highA vPrev).targetLeft++ZB++
      (rightFrame f cL highA vPrev).targetRight) =
    (if f.targetLeft.length=0 then vFirst else vPrev) ::
      ((rightFrame f cL highA vPrev).targetLeft++ZB++
        (rightFrame f cL highA vPrev).targetRight).tail := by
  obtain ⟨Z,rfl⟩ := hZB
  simp only [rightFrame]
  cases f.targetLeft.length <;>
    simp only [List.replicate_zero,List.replicate_succ,List.nil_append,
      List.cons_append,List.tail_cons,Nat.add_eq_zero_iff,
      Nat.succ_ne_zero,ite_true,ite_false]

/-- Full original acceptance splits at an aligned cut when the discarded
synthetic output cell matches the actual bulk update. -/
theorem accept_split (f : CapFrame) (A B ZA ZB : List Nat)
    (cL cR lowB highB highA vFirst vPrev : Nat)
    (hleft : f.highLeft1.length=f.highLeft0.length)
    (hright : f.highRight1.length=f.highRight0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1) (hA : exitCarry A f.lowIn=cL)
    (hB : exitCarry B.reverse f.highIn=cR)
    (hDR : ∃ D, digits B cL=lowB::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse=highB::E)
    (hHL : ∃ F, (digits A.reverse cR).reverse=F++[highA])
    (hZB : ∃ Z, ZB=vFirst::Z)
    (hlen : A.length=ZA.length)
    (hboundary : lowB+(if f.highLeft0.length=0 then highB else highA) =
      (if f.targetLeft.length=0 then vFirst else vPrev))
    (h : Accept f (A++B) (ZA++ZB)) :
    Accept (leftFrame f cR lowB highB vFirst) A ZA ∧
    Accept (rightFrame f cL highA vPrev) B ZB := by
  let FL := leftFrame f cR lowB highB vFirst
  let FR := rightFrame f cL highA vPrev
  let WL := FL.targetLeft++ZA++FL.targetRight
  let WR := FR.targetLeft++ZB++FR.targetRight
  obtain ⟨hlo,hhi,hexlo,hexhi⟩ :=
    normalizations_join A B f.lowIn f.highIn cL cR hA hB
  have hj := frameWindow_join f A B cL cR lowB highB highA vFirst vPrev
    hleft hright hsum htarget hA hB hDR hHR hHL
  have ht := target_join f.targetLeft f.targetRight ZA ZB vFirst vPrev
    htarget hZB
  have he : frameWindow FL A++(frameWindow FR B).tail=WL++WR.tail :=
    hj.symm.trans (h.2.2.1.trans ht.symm)
  have hl : (frameWindow FL A).length=WL.length := by
    change (frameWindow (leftFrame f cR lowB highB vFirst) A).length =
      ((leftFrame f cR lowB highB vFirst).targetLeft++ZA++
        (leftFrame f cR lowB highB vFirst).targetRight).length
    rw [left_window_length f A cR lowB highB vFirst hleft hright hsum htarget,
      left_target_length f ZA cR lowB highB vFirst hleft hright hsum htarget,hlen]
  have hWL : frameWindow FL A=WL := List.append_inj_left he hl
  have htail : (frameWindow FR B).tail=WR.tail := List.append_inj_right he hl
  have hWR : frameWindow FR B=WR := by
    calc
      frameWindow FR B =
        (lowB+(if f.highLeft0.length=0 then highB else highA)) ::
        (frameWindow FR B).tail := right_window_head f B cL highA vPrev lowB highB hDR hHR
      _ = (if f.targetLeft.length=0 then vFirst else vPrev)::WR.tail := by
        rw [hboundary,htail]
      _ = WR := (right_target_head f ZB cL highA vFirst vPrev hZB).symm
  constructor
  · refine ⟨?_,?_,hWL,?_⟩
    · intro x hx
      exact h.1 x (List.mem_append.mpr (Or.inl hx))
    · have hp := h.2.1
      rw [hexhi] at hp
      exact hp
    · simp only [FL,leftFrame,ite_self]
  · refine ⟨?_,?_,hWR,?_⟩
    · intro x hx
      exact h.1 x (List.mem_append.mpr (Or.inr hx))
    · simp only [FR,rightFrame,ite_self]
    · have hs := h.2.2.2
      rw [hexlo] at hs
      exact hs

/-- Exact nonconstant-cap factorization, including all physical guards. -/
theorem accept_iff (f : CapFrame) (A B ZA ZB : List Nat)
    (cL cR lowB highB highA vFirst vPrev : Nat)
    (hleft : f.highLeft1.length=f.highLeft0.length)
    (hright : f.highRight1.length=f.highRight0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1) (hA : exitCarry A f.lowIn=cL)
    (hB : exitCarry B.reverse f.highIn=cR)
    (hDR : ∃ D, digits B cL=lowB::D)
    (hHR : ∃ E, (digits B.reverse f.highIn).reverse=highB::E)
    (hHL : ∃ F, (digits A.reverse cR).reverse=F++[highA])
    (hZB : ∃ Z, ZB=vFirst::Z)
    (hlen : A.length=ZA.length)
    (hboundary : lowB+(if f.highLeft0.length=0 then highB else highA) =
      (if f.targetLeft.length=0 then vFirst else vPrev)) :
    Accept f (A++B) (ZA++ZB) ↔
      Accept (leftFrame f cR lowB highB vFirst) A ZA ∧
      Accept (rightFrame f cL highA vPrev) B ZB := by
  constructor
  · exact accept_split f A B ZA ZB cL cR lowB highB highA vFirst vPrev
      hleft hright hsum htarget hA hB hDR hHR hHL hZB hlen hboundary
  · rintro ⟨ha,hb⟩
    exact accept_join f A B ZA ZB cL cR lowB highB highA vFirst vPrev
      hleft hright hsum htarget hA hB hDR hHR hHL hZB ha hb

#print axioms accept_split
#print axioms accept_iff

#print axioms normalizations_join
#print axioms raw_join
#print axioms frameWindow_join
#print axioms accept_join
end PeriodicCapGluing
