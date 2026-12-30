import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal69SixSeventhNinthAncestry
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q := Terminal69SixSeventhColumnRefined.Q
abbrev H := Terminal69SixSeventhColumnRefined.H
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend
private abbrev actual_link := p196SeventySixOneNextLink
private abbrev actual_edge := p196SeventySixOneNextEdge

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

theorem phase66_no_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (p t r : Nat) (d b : Fin 2)
    (hp : p=1 ∨ p=10) (ht : t=1 ∨ t=10 ∨ t=6 ∨ t=15)
    (entry : (Q rows base 66).take 9=[11,15,4,5,9,18,p,t,r])
    (dcut : d.val=H rows base 66 9) (bcut : b.val=H rows base 67 9) :
    NoTrap t r d.val b.val := by
  have low : lowCarryAt (Q rows base 66)
      (leftLow (base+66) (cut (base+66))) 9=(r+t/10)/10 := by
    change (norm ((Q rows base 66).take 9)
      (leftLow (base+66) (cut (base+66)))).2=(r+t/10)/10
    rw [entry]
    exact low66_nine p t r _ hp ht (leftLow_le_one _ _)
  have value : (Q rows base 66).getD 8 0=r :=
    take_value _ _ 9 8 (by decide) entry
  have ports := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  have length : (Q rows base 66).length=width := ports.1
  have previous : highDigitAt (Q rows base 66) (scalarCarry (base+66)) (9-1)=
      (r+d.val)%10 := by
    change highDigitAt (Q rows base 66) (scalarCarry (base+66)) 8=_
    rw [highDigitAt_eq _ _ 8 (by rw [length]; omega)]
    change ((Q rows base 66).getD 8 0+H rows base 66 9)%10=_
    rw [value,←dcut]
  have before : base+66-1=base+65 := by omega
  have next65 : (base+65+1)%240=base+66 := by omega
  have next66 : (base+66+1)%240=base+67 := by omega
  have edge65 : edgeB width (base+66-1) (Q rows base 65) (Q rows base 66)=true := by
    simpa only [Q,Terminal69SixSeventhColumnRefined.Q,before,next65] using
      actual_edge width rows hc (base+65) (by omega)
  have edge66 : edgeB width (base+66) (Q rows base 66) (Q rows base 67)=true := by
    simpa only [Q,Terminal69SixSeventhColumnRefined.Q,next66] using
      actual_edge width rows hc (base+66) (by omega)
  constructor
  · rintro ⟨lo,high,target,prev⟩
    exact ShiftedColumnTrap.shifted_no_trap width (base+66)
      (Q rows base 65) (Q rows base 66) (Q rows base 67) edge65 edge66
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      9 (by decide) hw9 (low.trans lo) (dcut.symm.trans high)
      (by simpa only [H,Terminal69SixSeventhColumnRefined.H,next66]
        using bcut.symm.trans target) (previous.trans prev)
  · rintro ⟨lo,high,target,prev⟩
    exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+66)
      (Q rows base 65) (Q rows base 66) (Q rows base 67) edge65 edge66
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      9 (by decide) hw9 (low.trans lo) (dcut.symm.trans high)
      (by simpa only [H,Terminal69SixSeventhColumnRefined.H,next66]
        using bcut.symm.trans target) (previous.trans prev)

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p66 t66 r66 s67 m67 e68 n68 r69 : Nat)
    (J66 I66 J67 I67 I68 : Fin 2) : Prop where
  width_nine : 9≤width
  pvalues : p66=1 ∨ p66=10
  tvalue : t66=(Q rows base 66).getD 7 0
  rvalue : r66=(Q rows base 66).getD 8 0
  svalue : s67=(Q rows base 67).getD 7 0
  mvalue : m67=(Q rows base 67).getD 8 0
  evalue : e68=(Q rows base 68).getD 7 0
  nvalue : n68=(Q rows base 68).getD 8 0
  vvalue : r69=(Q rows base 69).getD 7 0
  bounds : t66≤18 ∧ r66≤18 ∧ m67≤18
  J66cut : J66.val=H rows base 66 8
  I66cut : I66.val=H rows base 66 9
  J67cut : J67.val=H rows base 67 8
  I67cut : I67.val=H rows base 67 9
  I68cut : I68.val=H rows base 68 9
  q66 : (Q rows base 66).take 9=[11,15,4,5,9,18,p66,t66,r66]
  q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,s67,m67]
  q68 : (Q rows base 68).take 9=[3,18,1,0,11,18,0,e68,n68]
  forward66 : (Q rows base 67).take 9=
    (step 66 ((Q rows base 66).take 9) I66.val).take 9
  forward67 : (Q rows base 68).take 9=
    (step 67 ((Q rows base 67).take 9) I67.val).take 9
  link66 : J66.val=(r66+I66.val)/10
  link67 : J67.val=(m67+I67.val)/10
  image66 : m67=ninth67 t66 r66 I66.val
  image67 : n68=ninth68 m67 I67.val
  image68 : r69=eighth69 e68 n68 I68.val
  source_port : FirstPort s67 t66
  no_trap : NoTrap t66 r66 I66.val I67.val
  selected : NinthPort s67 m67 I67.val n68 r69

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p72 n73 u74s v75s n76 v77 : Nat) (K68 : Fin 2)
    (p70 p71 s67 e68 n68 r69 e70 e71 : Nat)
    (A73 V75 K69 K70 K71 J67 J68 I68 J69 J70 J71 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.EarlyColumnProfile width rows base
      p72 n73 u74s v75s n76 v77 K68 p70 p71 s67 e68 n68 r69 e70 e71 A73 V75 K69 K70 K71 J67 J68 I68 J69 J70 J71)
    (p66 : Nat) (hp66 : p66=1 ∨ p66=10)
    (entry66 : (Q rows base 66).take 7=[11,15,4,5,9,18,p66]) :
    ∃ t66 r66 m67 : Nat, ∃ J66 I66 I67 : Fin 2,
      ColumnProfile width rows base p66 t66 r66 s67 m67 e68 n68 r69
        J66 I66 J67 I67 I68 := by
  have hw9 : 9≤width := old.source.width_nine
  have hw8 : 8≤width := by omega
  let t66 := (Q rows base 66).getD 7 0
  let r66 := (Q rows base 66).getD 8 0
  let m67 := (Q rows base 67).getD 8 0
  have ext66 := actual_extend width rows hc base hb 66 7 (by decide) hw8
    [11,15,4,5,9,18,p66] entry66
  have q66eight : (Q rows base 66).take 8=[11,15,4,5,9,18,p66,t66] := ext66.1
  have ext66n := actual_extend width rows hc base hb 66 8 (by decide) hw9
    [11,15,4,5,9,18,p66,t66] q66eight
  have q66 : (Q rows base 66).take 9=[11,15,4,5,9,18,p66,t66,r66] := ext66n.1
  have ext67 := actual_extend width rows hc base hb 67 8 (by decide) hw9
    [11,8,10,9,15,8,10,s67] old.source.q67
  have q67 : (Q rows base 67).take 9=[11,8,10,9,15,8,10,s67,m67] := ext67.1
  obtain ⟨J66,J66cut,out66eight⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨I66,I66cut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  obtain ⟨I67,I67cut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 9 (by decide) hw9 9 (by decide)
  change J66.val=H rows base 66 8 at J66cut
  change I66.val=H rows base 66 9 at I66cut
  change I67.val=H rows base 67 9 at I67cut
  change (Q rows base 67).take 8=
    (step 66 ((Q rows base 66).take 8) J66.val).take 8 at out66eight
  change (Q rows base 67).take 9=
    (step 66 ((Q rows base 66).take 9) I66.val).take 9 at out66
  change (Q rows base 68).take 9=
    (step 67 ((Q rows base 67).take 9) I67.val).take 9 at out67
  have svalues : s67=2 ∨ s67=7 := old.source.selected.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have eighth_image : s67=eighth67 p66 t66 J66.val := by
    have out := out66eight
    rw [q66eight] at out
    exact old.source.svalue.trans
      ((image_value _ _ 8 7 (by decide) out).trans (image66_eighth p66 t66 J66.val))
  have first := first_sources p66 t66 J66.val s67 hp66 ext66.2
    (Nat.le_of_lt_succ J66.isLt) svalues eighth_image
  have tvalues := first_values s67 t66 first
  have image66next : m67=ninth67 t66 r66 I66.val := by
    have out := out66
    rw [q66] at out
    exact (image_value _ _ 9 8 (by decide) out).trans
      (image66_ninth p66 t66 r66 I66.val hp66 tvalues)
  have image67next : n68=ninth68 m67 I67.val := by
    have out := out67
    rw [q67] at out
    exact old.nvalue.trans ((image_value _ _ 9 8 (by decide) out).trans
      (image67_ninth s67 m67 I67.val svalues))
  have link66 := actual_link width rows hc base hb 66 8 (by decide) hw9
  change H rows base 66 8=(r66+H rows base 66 9)/10 at link66
  rw [←J66cut,←I66cut] at link66
  have link67 := actual_link width rows hc base hb 67 8 (by decide) hw9
  change H rows base 67 8=(m67+H rows base 67 9)/10 at link67
  rw [←old.source.J67cut,←I67cut] at link67
  have eif : e68=(if s67=2 then 6 else 15) := by
    rcases old.source.selected with h | h
    · simpa only [h.1,↓reduceIte] using h.2.2.1
    · simpa only [h.1,↓reduceIte] using h.2.2.1
  have jif : J67.val=(if s67=2 then 1 else 0) := by
    rcases old.source.selected with h | h
    · simpa only [h.1,↓reduceIte] using h.2.1
    · simpa only [h.1,↓reduceIte] using h.2.1
  have no_trap := phase66_no_trap width rows hc base hb hw9
    p66 t66 r66 I66 I67 hp66 tvalues q66 I66cut I67cut
  have selected := ninth_ports s67 t66 r66 m67 n68 r69 I66 I67 I68
    ext66n.2 first image66next image67next
    (by simpa only [eif] using old.image68) (link67.symm.trans jif)
    ⟨old.sharp_bounds.1,old.sharp_bounds.2.1⟩ no_trap

  exact ⟨t66,r66,m67,J66,I66,I67,{
    width_nine := hw9
    pvalues := hp66
    tvalue := rfl
    rvalue := rfl
    svalue := old.source.svalue
    mvalue := rfl
    evalue := old.source.evalue
    nvalue := old.nvalue
    vvalue := old.rvalue
    bounds := ⟨ext66.2,ext66n.2,ext67.2⟩
    J66cut := J66cut
    I66cut := I66cut
    J67cut := old.source.J67cut
    I67cut := I67cut
    I68cut := old.I68cut
    q66 := q66
    q67 := q67
    q68 := old.q68
    forward66 := out66
    forward67 := out67
    link66 := link66
    link67 := link67
    image66 := image66next
    image67 := image67next
    image68 := old.image68
    source_port := first
    no_trap := no_trap
    selected := selected }⟩

end W20ScalarT240.Terminal69SixSeventhNinthAncestry
