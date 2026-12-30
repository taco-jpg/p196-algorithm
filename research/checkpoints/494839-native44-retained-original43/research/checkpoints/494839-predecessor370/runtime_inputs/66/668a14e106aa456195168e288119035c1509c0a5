import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal56SixTwelveSixteenSourceAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixthSource
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source53 (i : Fin 3) : List Nat :=
  if i.val=0 then [12,10,5,6,2]
  else if i.val=1 then [12,10,5,6,7] else [12,14,10,11,6]
def source54 (i : Fin 3) : List Nat :=
  if i.val=0 then [5,1,11,12,5]
  else if i.val=1 then [5,1,11,12,14] else [5,10,2,3,14]
def row54 (i : Fin 3) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 (source53 i ++ [x.val]) a.val).take 6
def row55 (i : Fin 3) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 i x a) b.val).take 6
def row56 (i : Fin 3) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 i x a b) c.val).take 6

/-- Structural projection of the accepted original16 source families. -/
theorem family_projection (q53 q54 q55 : List Nat)
    (h : Terminal56SixTwelveSixteenSource.Rows 1 q53 q54 q55) :
    ∃ i : Fin 3, q53=source53 i ∧ q54=source54 i ∧ q55=[7,6,3,5,8] := by
  rcases h with ⟨bad,_,_,_⟩ | ⟨_,h53,h54,h55⟩ |
    ⟨_,h53,h54,h55⟩ | ⟨_,h53,h54,h55⟩
  · cases bad
  · exact ⟨0,h53,h54,h55⟩
  · exact ⟨1,h53,h54,h55⟩
  · exact ⟨2,h53,h54,h55⟩

def Selection (i x a w : Nat) : Prop :=
  (i,x,a,w)∈[
    (0,10,0,11),
    (0,10,1,12),
    (0,10,1,13),
    (0,11,0,15),
    (0,11,1,16),
    (0,11,1,17),
    (0,15,0,12),
    (0,15,0,13),
    (0,15,1,15),
    (0,16,0,16),
    (0,16,0,17),
    (1,0,0,11),
    (1,0,1,12),
    (1,0,1,13),
    (1,1,0,15),
    (1,1,1,16),
    (1,1,1,17),
    (1,4,1,8),
    (1,4,1,11),
    (1,5,0,12),
    (1,5,0,13),
    (1,5,1,15),
    (1,6,0,16),
    (1,6,0,17),
    (2,9,1,8),
    (2,9,1,11),
    (2,10,0,11),
    (2,10,1,12),
    (2,10,1,13),
    (2,11,0,15),
    (2,11,1,16),
    (2,11,1,17),
    (2,14,1,8),
    (2,14,1,11),
    (2,15,0,12),
    (2,15,0,13),
    (2,15,1,15),
    (2,16,0,16),
    (2,16,0,17)]

private instance (i x a w : Nat) : Decidable (Selection i x a w) := by
  unfold Selection
  infer_instance

def Gate (i : Fin 3) (x : Fin 19) (a b c : Fin 2) : Prop :=
  (i.val=1 ∨ 9≤x.val) →
  (row54 i x a).take 5=source54 i →
  (row55 i x a b).take 5=[7,6,3,5,8] →
  (row56 i x a b c).take 5=[14,12,6,10,16] →
  ((row55 i x a b).getD 5 0+c.val)/10=0 →
  (row56 i x a b c).getD 5 0∈[2,3,4,6,7,8,11,12,13,15,16,17] →
  Selection i.val x.val a.val ((row56 i x a b c).getD 5 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 3) (x : Fin 19) (a b c : Fin 2) :
    Decidable (Gate i x a b c) := by
  unfold Gate
  infer_instance

private theorem family0 : ∀ x : Fin 19, ∀ a b c : Fin 2,
    Gate 0 x a b c := by decide +kernel
private theorem family1 : ∀ x : Fin 19, ∀ a b c : Fin 2,
    Gate 1 x a b c := by decide +kernel
private theorem family2 : ∀ x : Fin 19, ∀ a b c : Fin 2,
    Gate 2 x a b c := by decide +kernel

theorem certificate (i : Fin 3) (x : Fin 19) (a b c : Fin 2) :
    Gate i x a b c := by
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hi with hi | hi | hi
  · have eqi : i=(0 : Fin 3) := Fin.ext hi
    subst i
    exact family0 x a b c
  · have eqi : i=(1 : Fin 3) := Fin.ext hi
    subst i
    exact family1 x a b c
  · have eqi : i=(2 : Fin 3) := Fin.ext hi
    subst i
    exact family2 x a b c

theorem selected_values (i x a w : Nat) (h : Selection i x a w) :
    w∈[8,11,12,13,15,16,17] ∧
    (i=0 → x∈[10,11,15,16]) ∧
    (i=1 → x∈[0,1,4,5,6]) ∧
    (i=2 → x∈[9,10,11,14,15,16]) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp


/-- The only source tuples compatible with the low candidate eight. -/
theorem eight_source (i x a : Nat) (h : Selection i x a 8) :
    (i=1 ∧ x=4 ∧ a=1) ∨ (i=2 ∧ x=9 ∧ a=1) ∨ (i=2 ∧ x=14 ∧ a=1) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

private theorem eight_low_seven : ∀ b c : Fin 2,
    (row56 1 4 1 b c).getD 5 0=8 →
    (row54 1 4 1).getD 4 0=14 ∧ (row54 1 4 1).getD 5 0=9 ∧ b.val=0 ∧ c.val=0 := by
  decide +kernel

private theorem eight_high_nine : ∀ b c : Fin 2,
    (row56 2 9 1 b c).getD 5 0=8 →
    (row54 2 9 1).getD 4 0=14 ∧ (row54 2 9 1).getD 5 0=9 ∧ b.val=0 ∧ c.val=0 := by
  decide +kernel

private theorem eight_high_fourteen : ∀ b c : Fin 2,
    (row56 2 14 1 b c).getD 5 0=8 →
    (row54 2 14 1).getD 4 0=14 ∧ (row54 2 14 1).getD 5 0=9 ∧ b.val=0 ∧ c.val=0 := by
  decide +kernel

/-- Twelve new local bit assignments attach the candidate eight to the same
shifted54 ports used by the accepted dual-carry obstruction. -/
theorem eight_ports (i : Fin 3) (x : Fin 19) (a b c : Fin 2)
    (hs : Selection i.val x.val a.val 8)
    (h8 : (row56 i x a b c).getD 5 0=8) :
    (row54 i x a).getD 4 0=14 ∧ (row54 i x a).getD 5 0=9 ∧ b.val=0 ∧ c.val=0 := by
  rcases eight_source i.val x.val a.val hs with ⟨hi,hx,ha⟩ | ⟨hi,hx,ha⟩ | ⟨hi,hx,ha⟩
  · have ei : i=(1 : Fin 3) := Fin.ext hi
    have ex : x=(4 : Fin 19) := Fin.ext hx
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst i
    subst x
    subst a
    exact eight_low_seven b c h8
  · have ei : i=(2 : Fin 3) := Fin.ext hi
    have ex : x=(9 : Fin 19) := Fin.ext hx
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst i
    subst x
    subst a
    exact eight_high_nine b c h8
  · have ei : i=(2 : Fin 3) := Fin.ext hi
    have ex : x=(14 : Fin 19) := Fin.ext hx
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst i
    subst x
    subst a
    exact eight_high_fourteen b c h8

#print axioms family_projection
#print axioms certificate
#print axioms selected_values
#print axioms eight_source
#print axioms eight_ports
end W20ScalarT240.Terminal56SixSixteenSixthSource
