import P196.W20ScalarT240.Terminal56SixTwelveSixthAlgebra
import P196.W20ScalarT240.Terminal57SixtyFiveRefined

namespace W20ScalarT240.Terminal57SevenFourLargeFifth
open Terminal76Boundary Terminal56SixTwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Structural projection of the accepted57/61/65 selection. -/
theorem four_ports (a y z e v t : Nat)
    (p : Terminal57SixtyFive.Selection57 9 4 a y z e v t) :
    a=0 ∧ (z=9 → e=0) := by
  have casesP :
      (a=0 ∧ y=6 ∧ z=8 ∧ e=1 ∧ v=13 ∧ t=0) ∨
      (a=0 ∧ y=6 ∧ z=9 ∧ e=0 ∧ v=15 ∧ t=1) := by
    simpa [Terminal57SixtyFive.Selection57,List.mem_cons,Prod.mk.injEq] using p
  rcases casesP with ⟨ha,_,hz,_,_,_⟩ | ⟨ha,_,_,he,_,_⟩
  · refine ⟨ha,?_⟩
    intro h9
    omega
  · exact ⟨ha,fun _ => he⟩

def source57 (i : Fin 2) : List Nat := [8,9,7,4,8+i.val]

def row58 (i a : Fin 2) : List Nat := (step 57 (source57 i) a.val).take 5

def row59 (i a b : Fin 2) : List Nat := (step 58 (row58 i a) b.val).take 5

def row60 (i a b c : Fin 2) : List Nat := (step 59 (row59 i a b) c.val).take 5

def row61 (i a b c d : Fin 2) : List Nat := (step 60 (row60 i a b c) d.val).take 4

def Image (i a c : Nat) (q58 q59 q60 q61 : List Nat) : Prop :=
  q58=[16,18,14,8,16+2*i+a] ∧
  q59=[15,16,14,13,15+2*i+a] ∧
  q60=[11,14,10,8,11+4*i+2*a+c] ∧
  q61=[7,6,9,10+4*i+2*a+c]

private def Gate (i a b c d : Fin 2) : Prop :=
  (8+i.val+a.val)/10=0 →
  Image i.val a.val c.val (row58 i a) (row59 i a b)
    (row60 i a b c) (row61 i a b c d)

private noncomputable instance (i a b c d : Fin 2) : Decidable (Gate i a b c d) := by
  unfold Gate Image
  infer_instance

private theorem checked : ∀ i a b c d : Fin 2, Gate i a b c d := by
  decide +kernel

/-- Only32 fresh next-column cells are checked. Both middle inlet bits
remain separate even though the displayed rows do not depend on them. -/
theorem certificate (i a b c d : Fin 2) (cut57 : (8+i.val+a.val)/10=0) :
    Image i.val a.val c.val (row58 i a) (row59 i a b)
      (row60 i a b c) (row61 i a b c d) :=
  checked i a b c d cut57

private theorem delayed_small (u d : Nat) (hu : u≤8) (hd : d≤1) :
    delayed u d=u+3 := by
  have hm : (u+1)%10=u+1 := by omega
  have hq : (u+d)/10=0 := by omega
  unfold delayed
  rw [hm,hq]
  omega

private theorem delayed_nine (b : Nat) (hb : b≤1) : delayed 9 b=2+b := by
  have hq : (9+b)/10=b := by omega
  unfold delayed
  rw [hq]
  omega

/-- At source53sixth4, the only small future corner is exactly the
shifted54 dual entry. This arithmetic projection adds no new classifier. -/
theorem four_corner (b c d e : Nat) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1)
    (gate : (delayed (2*delayed 9 b+c) d+e)/10=0) :
    (b=0 ∧ c=0) ∨ delayed (2*delayed 9 b+c) d=8 ∨
      delayed (2*delayed 9 b+c) d=9 := by
  have small : 2*(2+b)+c≤8 := by omega
  have value : delayed (2*delayed 9 b+c) d=7+2*b+c := by
    rw [delayed_nine b hb,delayed_small _ d small hd]
    omega
  rw [value] at gate ⊢
  omega

/-- Source53sixth6 with its high inlet gives the same forbidden8/9
future, without identifying that inlet with any later one. -/
theorem six_high_output (b c d : Nat) (hb : b≤1) (hc : c≤1) (hd : d≤1) :
    delayed (2*delayed 13 b+c) d=8+c := by
  have qb : (13+b)/10=1 := by omega
  have inner : delayed 13 b=7 := by
    unfold delayed
    rw [qb]
    rfl
  rw [inner]
  have qm : (14+c+d)/10=1 := by omega
  have rm : (14+c+1)%10=5+c := by omega
  change (14+c+1)%10+2+(14+c+d)/10=8+c
  rw [qm,rm]
  omega

#print axioms four_ports
#print axioms certificate
#print axioms four_corner
#print axioms six_high_output

end W20ScalarT240.Terminal57SevenFourLargeFifth
