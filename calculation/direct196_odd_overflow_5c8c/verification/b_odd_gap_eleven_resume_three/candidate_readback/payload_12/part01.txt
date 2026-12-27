import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.BFiveMinimalGapParity
import P196.Direct196Overflow.ZeroGapBWhole

/-!
SOURCE_ONLY_UNCOMPILED.
Physical attachment of the existing five-row parity certificate.
Rows are D,E,F,G,U,V with widths L,L,L,L,L-1,L-2.
The product state order is E,F,G,U,V. No local choice list is rederived.
-/
namespace Direct196Overflow.BFivePhysicalGap

open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.BFiveMinimalGapParity

set_option autoImplicit false
set_option Elab.async false

def fiveWidth (L r : Nat) : Nat :=
  if r<4 then L else if r=4 then L-1 else L-2

/-- All six admissible rows and all five complete normalization maps. -/
def FivePhysical (L : Nat) (q : Nat → Nat → Nat) : Prop :=
  (∀ r, r<6 → Admissible (fiveWidth L r) (q r)) ∧
  (∀ r, 0<r → r<6 →
    DecimalDigits.carry (q r) (fiveWidth L r) =
      if r<4 then 0 else 1) ∧
  (∀ r, 0<r → r<6 → ∀ i, i<fiveWidth L (r-1) →
    nextColumns (q r) (fiveWidth L r) i = q (r-1) i)

def fiveStates (L : Nat) (q : Nat → Nat → Nat) (i : Nat) : List State :=
  [actualState L (q 1) i,actualState L (q 2) i,
   actualState L (q 3) i,actualState (L-1) (q 4) i,
   actualState (L-2) (q 5) i]

def fiveInputs (q : Nat → Nat → Nat) (i : Nat) : List Nat :=
  [q 1 i,q 2 i,q 3 i,q 4 i,q 5 i]

/-- Preserve the complete current physical column and its existing
finite-product membership, including every next-state field. -/
theorem physical_five_column
    (L : Nat) (q : Nat → Nat → Nat) (i : Nat)
    (h : FivePhysical L q) (hi : i<L-2) :
    ProductColumn (fiveStates L q i) (fiveInputs q i)
      (fiveStates L q (i+1)) (q 0 i) ∧
    (fiveInputs q i,fiveStates L q (i+1)) ∈
      productStep (fiveStates L q i) (q 0 i) := by
  have a1 : Admissible L (q 1) := h.1 1 (by decide)
  have a2 : Admissible L (q 2) := h.1 2 (by decide)
  have a3 : Admissible L (q 3) := h.1 3 (by decide)
  have a4 : Admissible (L-1) (q 4) := h.1 4 (by decide)
  have a5 : Admissible (L-2) (q 5) := h.1 5 (by decide)
  have t1 := actual_transition_full L (q 1) a1 i (by omega)
  have t2 := actual_transition_full L (q 2) a2 i (by omega)
  have t3 := actual_transition_full L (q 3) a3 i (by omega)
  have t4 := actual_transition_full (L-1) (q 4) a4 i (by omega)
  have t5 := actual_transition_full (L-2) (q 5) a5 i hi
  have e1 : emit (actualState L (q 1) i) (q 1 i)
      (actualState L (q 1) (i+1)).high = q 0 i :=
    (actual_emit_full L (q 1) a1 i (by omega)).trans
      (h.2.2 1 (by decide) (by decide) i (by change i<L; omega))
  have e2 : emit (actualState L (q 2) i) (q 2 i)
      (actualState L (q 2) (i+1)).high = q 1 i :=
    (actual_emit_full L (q 2) a2 i (by omega)).trans
      (h.2.2 2 (by decide) (by decide) i (by change i<L; omega))
  have e3 : emit (actualState L (q 3) i) (q 3 i)
      (actualState L (q 3) (i+1)).high = q 2 i :=
    (actual_emit_full L (q 3) a3 i (by omega)).trans
      (h.2.2 3 (by decide) (by decide) i (by change i<L; omega))
  have e4 : emit (actualState (L-1) (q 4) i) (q 4 i)
      (actualState (L-1) (q 4) (i+1)).high = q 3 i :=
    (actual_emit_full (L-1) (q 4) a4 i (by omega)).trans
      (h.2.2 4 (by decide) (by decide) i (by change i<L; omega))
  have e5 : emit (actualState (L-2) (q 5) i) (q 5 i)
      (actualState (L-2) (q 5) (i+1)).high = q 4 i :=
    (actual_emit_full (L-2) (q 5) a5 i hi).trans
      (h.2.2 5 (by decide) (by decide) i (by change i<L-1; omega))
  have whole : ProductColumn (fiveStates L q i) (fiveInputs q i)
      (fiveStates L q (i+1)) (q 0 i) :=
    ⟨t1,e1,t2,e2,t3,e3,t4,e4,t5,e5,True.intro⟩
  exact ⟨whole,productStep_complete _ _ _ _ whole⟩

private theorem physical_initial
    (L : Nat) (q : Nat → Nat → Nat) (h : FivePhysical L q) :
    fiveStates L q 0 = fiveInitial := by
  have a1 : Admissible L (q 1) := h.1 1 (by decide)
  have a2 : Admissible L (q 2) := h.1 2 (by decide)
  have a3 : Admissible L (q 3) := h.1 3 (by decide)
  have a4 : Admissible (L-1) (q 4) := h.1 4 (by decide)
  have a5 : Admissible (L-2) (q 5) := h.1 5 (by decide)
  have c1 : DecimalDigits.carry (q 1) L=0 := h.2.1 1 (by decide) (by decide)
  have c2 : DecimalDigits.carry (q 2) L=0 := h.2.1 2 (by decide) (by decide)
  have c3 : DecimalDigits.carry (q 3) L=0 := h.2.1 3 (by decide) (by decide)
  have c4 : DecimalDigits.carry (q 4) (L-1)=1 := h.2.1 4 (by decide) (by decide)
  have c5 : DecimalDigits.carry (q 5) (L-2)=1 := h.2.1 5 (by decide) (by decide)
  simp only [fiveStates,actual_initial L (q 1) a1,
    actual_initial L (q 2) a2,actual_initial L (q 3) a3,
    actual_initial (L-1) (q 4) a4,actual_initial (L-2) (q 5) a5,
    c1,c2,c3,c4,c5,fiveInitial]

private theorem target_values
    (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m+4)=ZeroGapB.target m 11) :
    q 0=11 ∧ q 1=11 ∧
    (∀ i, i<m → q (i+2)=0) ∧ q (m+2)=11 ∧ q (m+3)=11 := by
  have h0 := ZeroGapBWhole.prefix_value q (m+4) _ hp 0 (by omega)
  have h1 := ZeroGapBWhole.prefix_value q (m+4) _ hp 1 (by omega)
  change q 0=11 at h0
  change q 1=11 at h1
  refine ⟨h0,h1,?_,?_,?_⟩
  · intro i hi
    have hv := ZeroGapBWhole.prefix_value q (m+4) _ hp (i+2) (by omega)
    change q (i+2)=(List.replicate m 0 ++ [11,11]).getD i 0 at hv
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hi)] at hv
    simpa [List.getElem?_replicate,hi] using hv
  · have hv := ZeroGapBWhole.prefix_value q (m+4) _ hp (m+2) (by omega)
    change q (m+2)=(List.replicate m 0 ++ [11,11]).getD m 0 at hv
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)] at hv
    simpa using hv
  · have hv := ZeroGapBWhole.prefix_value q (m+4) _ hp (m+3) (by omega)
    change q (m+3)=(List.replicate m 0 ++ [11,11]).getD (m+1) 0 at hv
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)] at hv
    have hindex : m+1-m=1 := by omega
    simpa [hindex] using hv

private theorem advance_member
    (ss : List (List State)) (s ts : List State) (xs : List Nat) (y : Nat)
    (hs : s∈ss) (hz : (xs,ts)∈productStep s y) :
    ts∈advance y ss := by
  exact List.mem_flatMap.mpr
    ⟨s,hs,List.mem_map.mpr ⟨(xs,ts),hz,rfl⟩⟩

/-- The actual B zero run is transported for arbitrary m. Its endpoint
is the same original column m+2, before the first returned eleven. -/
theorem physical_zero_reach
    (L m : Nat) (q : Nat → Nat → Nat)
    (hm : 4≤m) (hw : 2*m+9≤L) (h : FivePhysical L q)
    (hp : wordPrefix (q 0) (m+4)=ZeroGapB.target m 11) :
    ZeroReach (m-4) (fiveStates L q (m+2)) := by
  obtain ⟨d0,d1,dzero,_dreturn,_dsecond⟩ := target_values (q 0) m hp
  have step : ∀ i, i<m+2 →
      (fiveInputs q i,fiveStates L q (i+1)) ∈
        productStep (fiveStates L q i) (q 0 i) := by
    intro i hi
    exact (physical_five_column L q i h (by omega)).2
  have z0 := step 0 (by omega)
  have z1 := step 1 (by omega)
  have z2 := step 2 (by omega)
  have z3 := step 3 (by omega)
  have z4 := step 4 (by omega)
  have z5 := step 5 (by omega)
  rw [d0] at z0
  rw [d1] at z1
  rw [dzero 0 (by omega)] at z2
  rw [dzero 1 (by omega)] at z3
  rw [dzero 2 (by omega)] at z4
  rw [dzero 3 (by omega)] at z5
  have s0 : fiveStates L q 0∈[fiveInitial] := by
    simp only [physical_initial L q h,List.mem_singleton]
  have s1 := advance_member _ _ _ _ _ s0 z0
  have s2 := advance_member _ _ _ _ _ s1 z1
  have s3 := advance_member _ _ _ _ _ s2 z2
  have s4 := advance_member _ _ _ _ _ s3 z3
  have s5 := advance_member _ _ _ _ _ s4 z4
  have s6 : fiveStates L q 6∈firstSix :=
    advance_member _ _ _ _ _ s5 z5
  have run : ∀ n, n≤m-4 →
      ZeroReach n (fiveStates L q (n+6)) := by
    intro n
    induction n with
    | zero =>
        intro _hn
        exact ZeroReach.start _ s6
    | succ n ih =>
        intro hn
        have old := ih (by omega)
        have hz := step (n+6) (by omega)
        have hd : q 0 (n+6)=0 := by
          simpa only [show n+4+2=n+6 by omega] using
            dzero (n+4) (by omega)
        rw [hd] at hz
        have next := ZeroReach.advance old
          (fiveInputs q (n+6),fiveStates L q (n+6+1)) hz
        simpa only [show n+6+1=n+1+6 by omega] using next
  simpa only [show m-4+6=m+2 by omega] using run (m-4) (Nat.le_refl _)

private theorem even_growing_centre
    (L k : Nat) (q r : Nat → Nat) (hL : L=2*k)
    (hc : DecimalDigits.carry q L=1)
    (hmap : ∀ i, i<L+1 → nextColumns q L i=r i) :
    r k=2*(actualState L q k).delay.toNat := by
  subst L
  rw [←hmap k (by omega)]
  simpa only [actualState,hc,Nat.one_ne_zero,if_false,Int.toNat,
    show 2*k-k=k by omega] using even_center_overflow q k hc

private theorem odd_growing_last
    (L k : Nat) (q r : Nat → Nat) (hL : L=2*k+1)
    (hc : DecimalDigits.carry q L=1)
    (hmap : ∀ i, i<L+1 → nextColumns q L i=r i) :
    r k=(q k+(actualState L q k).low)%10+
      (actualState L q k).delay.toNat := by
  subst L
  have he := odd_center_overflow q k hc
  rw [hmap k (by omega)] at he
  simpa only [actualState,hc,Nat.one_ne_zero,if_false,Int.toNat,
    show 2*k+1-k=k+1 by omega] using he

private theorem neutral_centre
    (L k : Nat) (q r : Nat → Nat) (hL : L=2*k+1)
    (ha : Admissible L q) (hc : DecimalDigits.carry q L=0)
    (hmap : ∀ i, i<L → nextColumns q L i=r i) :
    (q k≤18 ∧ q k%2=0 ∧
      (q k+(actualState L q k).low)/10=(actualState L q k).high) ∧
    r k=2*((q k+(actualState L q k).low)%10) := by
  subst L
  have ht : Terminal (actualState (2*k+1) q k) (some (q k)) := by
    simpa only [inputCenter,show (2*k+1)/2=k by omega,
      show (2*k+1)%2=1 by omega,Nat.one_ne_zero,if_false] using
      actual_terminal (2*k+1) q ha
  have he := odd_center_no_overflow q k hc
  rw [hmap k (by omega)] at he
  exact ⟨ht.2,by simpa only [actualState] using he⟩

/-- At gap nine, use the actual odd V centre, even U meeting, and all
three nongrowing centre maps. The D centre value is an explicit input. -/
theorem physical_odd_centre_test
    (c : Nat) (q : Nat → Nat → Nat)
    (h : FivePhysical (2*c+3) q)
    (hout : q 0 c=11) (hcentre : q 0 (c+1)=0) :
    oddCentreTest (fiveStates (2*c+3) q c)=true := by
  let L := 2*c+3
  have a1 : Admissible L (q 1) := h.1 1 (by decide)
  have a2 : Admissible L (q 2) := h.1 2 (by decide)
  have a3 : Admissible L (q 3) := h.1 3 (by decide)
  have a4 : Admissible (L-1) (q 4) := h.1 4 (by decide)
  have a5 : Admissible (L-2) (q 5) := h.1 5 (by decide)
  have c1 : DecimalDigits.carry (q 1) L=0 := h.2.1 1 (by decide) (by decide)
  have c2 : DecimalDigits.carry (q 2) L=0 := h.2.1 2 (by decide) (by decide)
  have c3 : DecimalDigits.carry (q 3) L=0 := h.2.1 3 (by decide) (by decide)
  have c4 : DecimalDigits.carry (q 4) (L-1)=1 := h.2.1 4 (by decide) (by decide)
  have m1 : ∀ i, i<L → nextColumns (q 1) L i=q 0 i :=
    h.2.2 1 (by decide) (by decide)
  have m2 : ∀ i, i<L → nextColumns (q 2) L i=q 1 i :=
    h.2.2 2 (by decide) (by decide)
  have m3 : ∀ i, i<L → nextColumns (q 3) L i=q 2 i :=
    h.2.2 3 (by decide) (by decide)
  have m4 : ∀ i, i<(L-1)+1 → nextColumns (q 4) (L-1) i=q 3 i := by
    intro i hi
    exact h.2.2 4 (by decide) (by decide) i (by change i<L; dsimp [L] at hi ⊢; omega)
  have vTerminal : Terminal (actualState (L-2) (q 5) c) (some (q 5 c)) := by
    simpa only [inputCenter,show (L-2)/2=c by dsimp [L]; omega,
      show (L-2)%2=1 by dsimp [L]; omega,Nat.one_ne_zero,if_false] using
      actual_terminal (L-2) (q 5) a5
  have vReflect : (actualState (L-2) (q 5) (c+1)).high =
      (actualState (L-2) (q 5) c).low := by
    change DecimalDigits.carry (q 5) ((L-2)-(c+1)) =
      DecimalDigits.carry (q 5) c
    rw [show (L-2)-(c+1)=c by dsimp [L]; omega]
  have uTerminal : Terminal (actualState (L-1) (q 4) (c+1)) none := by
    simpa only [inputCenter,show (L-1)/2=c+1 by dsimp [L]; omega,
      show (L-1)%2=0 by dsimp [L]; omega,if_true] using
      actual_terminal (L-1) (q 4) a4
  have uMeet : (actualState (L-1) (q 4) (c+1)).low =
      (actualState (L-1) (q 4) (c+1)).high := uTerminal.2
  have inputG := even_growing_centre (L-1) (c+1) (q 4) (q 3)
    (by dsimp [L]; omega) c4 m4
  have centreG := neutral_centre L (c+1) (q 3) (q 2)
    (by dsimp [L]; omega) a3 c3 m3
  have centreF := neutral_centre L (c+1) (q 2) (q 1)
    (by dsimp [L]; omega) a2 c2 m2
  have centreE := neutral_centre L (c+1) (q 1) (q 0)
    (by dsimp [L]; omega) a1 c1 m1
  have cascade : centreCascade
      [actualState L (q 3) (c+1),actualState L (q 2) (c+1),
       actualState L (q 1) (c+1)]
      (2*(actualState (L-1) (q 4) (c+1)).delay.toNat)=some 0 := by
    rw [←inputG]
    simp only [centreCascade,if_pos centreG.1,←centreG.2,
      if_pos centreF.1,←centreF.2,if_pos centreE.1,←centreE.2,hcentre]
  have member := (physical_five_column L q c h (by dsimp [L]; omega)).2
  rw [hout] at member
  have accepted : oddCentreEntry (fiveStates L q c)
      (fiveInputs q c,fiveStates L q (c+1))=true := by
    simpa [oddCentreEntry,fiveStates,fiveInputs,vTerminal,vReflect,uMeet] using cascade
  exact List.any_eq_true.mpr
    ⟨(fiveInputs q c,fiveStates L q (c+1)),member,accepted⟩

/-- At gap ten, retain V's even terminal, U's odd terminal, and the
same last G/F/E column followed by all three even meetings. -/
theorem physical_even_centre_test
    (c : Nat) (q : Nat → Nat → Nat)
    (h : FivePhysical (2*c+2) q)
    (hbinary : q 0 c=0 ∨ q 0 c=11) :
    evenCentreTest (fiveStates (2*c+2) q c)=true := by
  let L := 2*c+2
  have a4 : Admissible (L-1) (q 4) := h.1 4 (by decide)
  have a5 : Admissible (L-2) (q 5) := h.1 5 (by decide)
  have hc : 1≤c := by
    have positive := a5.1
    dsimp [L] at positive
    omega
  have c4 : DecimalDigits.carry (q 4) (L-1)=1 := h.2.1 4 (by decide) (by decide)
  have c5 : DecimalDigits.carry (q 5) (L-2)=1 := h.2.1 5 (by decide) (by decide)
  have m4 : ∀ i, i<(L-1)+1 → nextColumns (q 4) (L-1) i=q 3 i := by
    intro i hi
    exact h.2.2 4 (by decide) (by decide) i (by change i<L; dsimp [L] at hi ⊢; omega)
  have m5 : ∀ i, i<(L-2)+1 → nextColumns (q 5) (L-2) i=q 4 i := by
    intro i hi
    exact h.2.2 5 (by decide) (by decide) i (by change i<L-1; dsimp [L] at hi ⊢; omega)
  have inputU := even_growing_centre (L-2) c (q 5) (q 4)
    (by dsimp [L]; omega) c5 m5
  have inputG := odd_growing_last (L-1) c (q 4) (q 3)
    (by dsimp [L] <;> omega) c4 m4
  have vTerminal : Terminal (actualState (L-2) (q 5) c) none := by
    simpa only [inputCenter,show (L-2)/2=c by dsimp [L]; omega,
      show (L-2)%2=0 by dsimp [L]; omega,if_true] using
      actual_terminal (L-2) (q 5) a5
  have uTerminal : Terminal (actualState (L-1) (q 4) c)
      (some (2*(actualState (L-2) (q 5) c).delay.toNat)) := by
    have ht : Terminal (actualState (L-1) (q 4) c) (some (q 4 c)) := by
      simpa only [inputCenter,show (L-1)/2=c by dsimp [L]; omega,
        show (L-1)%2=1 by dsimp [L]; omega,Nat.one_ne_zero,if_false] using
        actual_terminal (L-1) (q 4) a4
    simpa only [inputU] using ht
  have meet : ∀ r, 0<r → r<4 →
      (actualState L (q r) (c+1)).low =
        (actualState L (q r) (c+1)).high := by
    intro r _hr hr4
    have ar : Admissible L (q r) := by
      have hh := h.1 r (by omega)
      simpa only [fiveWidth,if_pos hr4] using hh
    have ht : Terminal (actualState L (q r) (c+1)) none := by
      simpa only [inputCenter,show L/2=c+1 by dsimp [L]; omega,
        show L%2=0 by dsimp [L]; omega,if_true] using actual_terminal L (q r) ar
    exact ht.2
  have whole := (physical_five_column L q c h (by dsimp [L]; omega)).1
  obtain ⟨t1,e1,t2,e2,t3,e3,_upper⟩ := whole
  have three : ProductColumn
      [actualState L (q 1) c,actualState L (q 2) c,actualState L (q 3) c]
      [q 1 c,q 2 c,q 3 c]
      [actualState L (q 1) (c+1),actualState L (q 2) (c+1),
       actualState L (q 3) (c+1)] (q 0 c) :=
    ⟨t1,e1,t2,e2,t3,e3,True.intro⟩
  have member := productStep_complete _ _ _ _ three
  let z : List Nat × List State :=
    ([q 1 c,q 2 c,q 3 c],
     [actualState L (q 1) (c+1),actualState L (q 2) (c+1),
      actualState L (q 3) (c+1)])
  have accepted : evenCentreEntry (fiveStates L q c) z=true := by
    have first := meet 1 (by decide) (by decide)
    have second := meet 2 (by decide) (by decide)
    have third := meet 3 (by decide) (by decide)
    simp [evenCentreEntry,fiveStates,z,←inputU,←inputG,first,second,third]
  unfold evenCentreTest
  simp only [Bool.and_eq_true]
  constructor
  · change decide (Terminal (actualState (L-2) (q 5) c) none ∧
      Terminal (actualState (L-1) (q 4) c)
        (some (2*(actualState (L-2) (q 5) c).delay.toNat)))=true
    simpa only [decide_eq_true_eq] using And.intro vTerminal uTerminal
  · apply List.any_eq_true.mpr
    refine ⟨q 0 c,?_,?_⟩
    · rcases hbinary with h0 | h11
      · simp only [h0,List.mem_cons,List.mem_singleton,true_or]
      · simpa only [h11] using (show (11 : Nat) ∈ [0,11] by decide)
    · apply List.any_eq_true.mpr
      exact ⟨z,member,accepted⟩

/-- The complete same-column odd-centre attachment is retained alongside
the parity conclusion. No scalar terminal pattern is selected. -/
def GapNinePhysical (L m : Nat) (q : Nat → Nat → Nat) : Prop :=
  FivePhysical L q ∧
  wordPrefix (q 0) (m+4)=ZeroGapB.target m 11 ∧
  L=2*m+9 ∧ ZeroReach (m-4) (fiveStates L q (m+2)) ∧
  ProductColumn (fiveStates L q (m+2)) (fiveInputs q (m+2))
    (fiveStates L q (m+3)) 11 ∧
  (fiveInputs q (m+2),fiveStates L q (m+3)) ∈
    productStep (fiveStates L q (m+2)) 11 ∧
  oddCentreTest (fiveStates L q (m+3))=true ∧ m%2=0

theorem physical_gap_nine_even
    (L m : Nat) (q : Nat → Nat → Nat)
    (hm : 4≤m) (hL : L=2*m+9) (h : FivePhysical L q)
    (hp : wordPrefix (q 0) (m+4)=ZeroGapB.target m 11)
    (hD : ∀ i, i<L → q 0 i=0 ∨ q 0 i=11) :
    GapNinePhysical L m q := by
  subst L
  have reached := physical_zero_reach (2*m+9) m q hm (Nat.le_refl _) h hp
  obtain ⟨_d0,_d1,_dzero,dreturn,dsecond⟩ := target_values (q 0) m hp
  have column := physical_five_column (2*m+9) q (m+2) h (by omega)
  rw [dreturn] at column
  have first : ProductColumn (fiveStates (2*m+9) q (m+2))
      (fiveInputs q (m+2)) (fiveStates (2*m+9) q (m+3)) 11 := by
    simpa only [show m+2+1=m+3 by omega] using column.1
  have member : (fiveInputs q (m+2),fiveStates (2*m+9) q (m+3)) ∈
      productStep (fiveStates (2*m+9) q (m+2)) 11 := by
    simpa only [show m+2+1=m+3 by omega] using column.2
  have adD : Admissible (2*m+9) (q 0) := h.1 0 (by decide)
  have dEven := adD.2.2.2.2 (m+4) (by omega) (by omega)
  have centreZero : q 0 (m+4)=0 := by
    rcases hD (m+4) (by omega) with zero | eleven
    · exact zero
    · rw [eleven] at dEven
      contradiction
  have actualCentre : oddCentreTest (fiveStates (2*m+9) q (m+3))=true := by
    have physical : FivePhysical (2*(m+3)+3) q := by
      simpa only [show 2*(m+3)+3=2*m+9 by omega] using h
    have center : q 0 ((m+3)+1)=0 := by
      simpa only [show m+3+1=m+4 by omega] using centreZero
    simpa only [show 2*(m+3)+3=2*m+9 by omega] using
      physical_odd_centre_test (m+3) q physical dsecond center
  have parity : (m-4)%2=0 :=
    smallest_odd_centre_requires_even (m-4) (fiveStates (2*m+9) q (m+2))
      (fiveInputs q (m+2),fiveStates (2*m+9) q (m+3))
      reached member actualCentre
  exact ⟨h,hp,rfl,reached,first,member,actualCentre,by omega⟩

/-- The same physical rows cannot have the next even centre. The binary
D premise is used at its actual last folded column m+4. -/
theorem physical_gap_ten_impossible
    (L m : Nat) (q : Nat → Nat → Nat)
    (hm : 4≤m) (hL : L=2*m+10) (h : FivePhysical L q)
    (hp : wordPrefix (q 0) (m+4)=ZeroGapB.target m 11)
    (hD : ∀ i, i<L → q 0 i=0 ∨ q 0 i=11) :
    False := by
  subst L
  have reached := physical_zero_reach (2*m+10) m q hm (by omega) h hp
  obtain ⟨_d0,_d1,_dzero,dreturn,dsecond⟩ := target_values (q 0) m hp
  have first := (physical_five_column (2*m+10) q (m+2) h (by omega)).2
  have second := (physical_five_column (2*m+10) q (m+3) h (by omega)).2
  rw [dreturn] at first
  rw [dsecond] at second
  have hz : (fiveInputs q (m+2),fiveStates (2*m+10) q (m+3)) ∈
      productStep (fiveStates (2*m+10) q (m+2)) 11 := by
    simpa only [show m+2+1=m+3 by omega] using first
  have hw : (fiveInputs q (m+3),fiveStates (2*m+10) q (m+4)) ∈
      productStep (fiveStates (2*m+10) q (m+3)) 11 := by
    simpa only [show m+3+1=m+4 by omega] using second
  have actualCentre : evenCentreTest (fiveStates (2*m+10) q (m+4))=true := by
    have physical : FivePhysical (2*(m+4)+2) q := by
      simpa only [show 2*(m+4)+2=2*m+10 by omega] using h
    simpa only [show 2*(m+4)+2=2*m+10 by omega] using
      physical_even_centre_test (m+4) q physical (hD (m+4) (by omega))
  exact smallest_even_centre_impossible (m-4)
    (fiveStates (2*m+10) q (m+2))
    (fiveInputs q (m+2),fiveStates (2*m+10) q (m+3))
    (fiveInputs q (m+3),fiveStates (2*m+10) q (m+4))
    reached hz hw actualCentre

#print axioms physical_five_column
#print axioms physical_zero_reach
#print axioms physical_odd_centre_test
#print axioms physical_even_centre_test
#print axioms physical_gap_nine_even
#print axioms physical_gap_ten_impossible
end Direct196Overflow.BFivePhysicalGap
