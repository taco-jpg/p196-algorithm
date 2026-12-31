import P196.W20ScalarT240.Terminal72NineSeventhExcludedAlgebra

namespace W20ScalarT240.Terminal69FiveSixSeventhRemaining
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh70 (p a : Nat) : Nat := (p+1)%10+(p+a)%10
def seventh71 (u b : Nat) : Nat := u%10+(9+(u+b)/10)%10
def seventh72 (v c : Nat) : Nat := (v+1)%10+(v+c)%10
def sixth70 (p a : Nat) : Nat := (9+(p+a)/10)%10
def sixth71 (u b : Nat) : Nat := 9+(2+(9+(u+b)/10)/10)%10
def sixth72 (v c : Nat) : Nat := 2+(12+(v+c)/10)%10

theorem image69_seventh (p a : Nat) :
    (step 69 [12,10,1,2,11,9,p] a).getD 6 0=seventh70 p a := by rfl
theorem image70_seventh (u b : Nat) :
    (step 70 [5,1,3,5,2,9,u] b).getD 6 0=seventh71 u b := by
  change (u+0)%10+(9+(u+b)/10)%10=u%10+(9+(u+b)/10)%10
  rw [Nat.add_zero]
theorem image71_seventh (v c : Nat) :
    (step 71 [13,6,4,8,7,12,v] c).getD 6 0=seventh72 v c := by rfl
theorem image69_sixth (p a : Nat) :
    (step 69 [12,10,1,2,11,9,p] a).getD 5 0=sixth70 p a := by
  change 0+(9+(p+a)/10)%10=(9+(p+a)/10)%10
  rw [Nat.zero_add]
theorem image70_sixth (u b : Nat) :
    (step 70 [5,1,3,5,2,9,u] b).getD 5 0=sixth71 u b := by rfl
theorem image71_sixth (v c : Nat) :
    (step 71 [13,6,4,8,7,12,v] c).getD 5 0=sixth72 v c := by rfl

def RemainingPort (p a u v c w : Nat) : Prop :=
  (p=5 ∧ a=1 ∧ u=12 ∧ v=2 ∧ c=1 ∧ w=6) ∨
  (p=6 ∧ a=0 ∧ u=13 ∧ v=3 ∧ c=1 ∧ w=8)

theorem three_column_certificate : ∀ (p : Fin 19) (a b c : Fin 2),
    sixth70 p.val a.val=9 →
    sixth71 (seventh70 p.val a.val) b.val=12 →
    sixth72 (seventh71 (seventh70 p.val a.val) b.val) c.val=4 →
    seventh72 (seventh71 (seventh70 p.val a.val) b.val) c.val∈[6,8,15,17,18] →
    p.val≠8 →
    RemainingPort p.val a.val (seventh70 p.val a.val)
      (seventh71 (seventh70 p.val a.val) b.val) c.val
      (seventh72 (seventh71 (seventh70 p.val a.val) b.val) c.val) := by
  unfold RemainingPort
  decide +kernel

theorem three_columns (p a u b v c w : Nat)
    (hp : p≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (low69 : sixth70 p a=9) (low70 : sixth71 u b=12)
    (low71 : sixth72 v c=4)
    (im69 : u=seventh70 p a) (im70 : v=seventh71 u b)
    (im71 : w=seventh72 v c) (cover : w∈[6,8,15,17,18])
    (not_eight : p≠8) : RemainingPort p a u v c w := by
  subst u
  subst v
  subst w
  exact three_column_certificate ⟨p,by omega⟩ ⟨a,by omega⟩
    ⟨b,by omega⟩ ⟨c,by omega⟩ low69 low70 low71 cover not_eight

theorem five_or_six (p a u v c w : Nat) (port : RemainingPort p a u v c w) :
    p=5 ∨ p=6 := by
  rcases port with five | six
  · exact Or.inl five.1
  · exact Or.inr six.1

#print axioms image69_seventh
#print axioms image70_seventh
#print axioms image71_seventh
#print axioms image69_sixth
#print axioms image70_sixth
#print axioms image71_sixth
#print axioms three_column_certificate
#print axioms three_columns
#print axioms five_or_six
end W20ScalarT240.Terminal69FiveSixSeventhRemaining
