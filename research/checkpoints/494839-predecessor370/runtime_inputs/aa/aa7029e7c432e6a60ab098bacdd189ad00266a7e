import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53Low58Incoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source53 (i : Fin 3) : List Nat :=
  if i.val=0 then [12,10,5] else if i.val=1 then [12,14,10] else [12,14,15]
def second54 (i : Fin 3) : Nat := if i.val=0 then 1 else 10
def third54 (i : Fin 3) : Nat := if i.val=1 then 2 else 11
def source54 (i : Fin 3) : List Nat := [5,second54 i,third54 i]
def firstCut (i : Fin 3) : Nat := if i.val=1 then 1 else 0
def lowThree (i : Fin 3) : Nat := if i.val=0 then 0 else 1

private theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem entry_image (i : Fin 3) :
    (step 53 (source53 i) (firstCut i)).take 3=source54 i := by
  rcases three_cases i with rfl | rfl | rfl <;> rfl

theorem entry_low (i : Fin 3) (l : Nat) (hl : l≤1) :
    (norm (source53 i) l).2=lowThree i := by
  have h : l=0 ∨ l=1 := by omega
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases h with rfl | rfl <;> rfl

theorem second54_values (i : Fin 3) : second54 i=1 ∨ second54 i=10 := by
  rcases three_cases i with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

theorem third54_bound (i : Fin 3) : third54 i≤18 := by
  rcases three_cases i with rfl | rfl | rfl <;> decide

theorem five_fourth (k a v : Nat) (hk : k≤18) (ha : a≤1)
    (cut : (k+a)/10=0) (image : v=k%10+(k+a)%10)
    (hv : v=3 ∨ v=12) :
    (k=1 ∧ a=1 ∧ v=3) ∨ (k=6 ∧ a=0 ∧ v=12) := by
  omega

theorem ten_fourth (k a v : Nat) (hk : k≤18) (ha : a≤1)
    (cut : (k+a)/10=1) (image : v=(k+1)%10+(k+a)%10)
    (hv : v=3 ∨ v=12) :
    (k=11 ∧ a=0 ∧ v=3) ∨ (k=15 ∧ a=1 ∧ v=12) := by
  omega

def FourthPorts (i k a l v : Nat) : Prop :=
  (i=0 ∧ l=0 ∧ ((k=1 ∧ a=1 ∧ v=3) ∨ (k=6 ∧ a=0 ∧ v=12))) ∨
  (i=1 ∧ l=1 ∧ ((k=11 ∧ a=0 ∧ v=3) ∨ (k=15 ∧ a=1 ∧ v=12))) ∨
  (i=2 ∧ l=0 ∧ ((k=1 ∧ a=0 ∧ v=3) ∨ (k=5 ∧ a=1 ∧ v=12)))

/-- The fifteen route reuses its established fourth/carry selection.
Only the five and ten source inverses above are new. -/
theorem fourth_ports (i : Fin 3) (k a l v : Nat)
    (hk : k≤18) (ha : a≤1)
    (cut : (k+a)/10=firstCut i)
    (low : l=(k+lowThree i)/10)
    (image : v=(k+lowThree i)%10+(k+a)%10)
    (hv : v=3 ∨ v=12)
    (fifteen : i.val=2 → ((k=1 ∧ a=0) ∨ (k=5 ∧ a=1))) :
    FourthPorts i.val k a l v := by
  rcases three_cases i with rfl | rfl | rfl
  · change (k+a)/10=0 at cut
    change l=k/10 at low
    change v=k%10+(k+a)%10 at image
    have selected := five_fourth k a v hk ha cut image hv
    have lzero : l=0 := by
      rcases selected with h | h
      · rw [h.1] at low
        exact low
      · rw [h.1] at low
        exact low
    exact Or.inl ⟨rfl,lzero,selected⟩
  · change (k+a)/10=1 at cut
    change l=(k+1)/10 at low
    change v=(k+1)%10+(k+a)%10 at image
    have selected := ten_fourth k a v hk ha cut image hv
    have lone : l=1 := by
      rcases selected with h | h
      · rw [h.1] at low
        exact low
      · rw [h.1] at low
        exact low
    exact Or.inr (Or.inl ⟨rfl,lone,selected⟩)
  · change l=(k+1)/10 at low
    change v=(k+1)%10+(k+a)%10 at image
    rcases fifteen rfl with ⟨hk1,ha0⟩ | ⟨hk5,ha1⟩
    · rw [hk1] at low
      rw [hk1,ha0] at image
      exact Or.inr (Or.inr ⟨rfl,low,Or.inl ⟨hk1,ha0,image⟩⟩)
    · rw [hk5] at low
      rw [hk5,ha1] at image
      exact Or.inr (Or.inr ⟨rfl,low,Or.inr ⟨hk5,ha1,image⟩⟩)

theorem fifth_inverse (p l b a : Nat)
    (hp : p≤18) (hl : l≤1) (hb : b≤1)
    (image : (p+l)%10+(p+b)%10=4) (cut : (p+b)/10=a) :
    b=l ∧ p=2-l+10*a := by
  omega

def SixthPorts (l a x c : Nat) : Prop :=
  (l,a,x,c)∈[(0,0,4,1),(1,0,9,1),(1,0,14,1),
    (0,1,4,0),(0,1,9,0),(1,1,14,0)]

theorem sixth_inverse (x l a c : Nat)
    (hx : x≤18) (hl : l≤1) (ha : a≤1) (hc : c≤1)
    (image : (x+a)%10+(x+c)%10=9) (cut : (x+c)/10=l) :
    SixthPorts l a x c := by
  have ll : l=0 ∨ l=1 := by omega
  have aa : a=0 ∨ a=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases ll with rfl | rfl <;> rcases aa with rfl | rfl <;> rcases cc with rfl | rfl
  · omega
  · have h4 : x=4 := by omega
    subst x
    simp [SixthPorts]
  · have h49 : x=4 ∨ x=9 := by omega
    rcases h49 with rfl | rfl <;> simp [SixthPorts]
  · omega
  · omega
  · have h914 : x=9 ∨ x=14 := by omega
    rcases h914 with rfl | rfl <;> simp [SixthPorts]
  · have h14 : x=14 := by omega
    subst x
    simp [SixthPorts]
  · omega

def Selection (i k p x a b c v : Nat) : Prop :=
  (i,k,p,x,a,b,c,v)∈[
    (0,1,12,4,1,0,0,3),(0,1,12,9,1,0,0,3),(0,6,2,4,0,0,1,12),
    (1,11,1,9,0,1,1,3),(1,11,1,14,0,1,1,3),(1,15,11,14,1,1,0,12),
    (2,1,2,4,0,0,1,3),(2,5,12,4,1,0,0,12),(2,5,12,9,1,0,0,12)]

theorem assemble (i k p x a b c l v : Nat)
    (first : FourthPorts i k a l v)
    (middle : b=l ∧ p=2-l+10*a)
    (last : SixthPorts l a x c) :
    Selection i k p x a b c v := by
  rcases first with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    rcases middle with ⟨rfl,rfl⟩
    simp [SixthPorts] at last
  · rcases last with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Selection]
  · rcases last with ⟨rfl,rfl⟩
    simp [Selection]
  · rcases last with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Selection]
  · rcases last with ⟨rfl,rfl⟩
    simp [Selection]
  · rcases last with ⟨rfl,rfl⟩
    simp [Selection]
  · rcases last with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Selection]

theorem fifth_sixth_values (i k p x a b c v : Nat)
    (h : Selection i k p x a b c v) :
    p∈[1,2,11,12] ∧ x∈[4,9,14] := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with
    ⟨_,_,rfl,rfl,_,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_,_⟩ |
    ⟨_,_,rfl,rfl,_,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_,_⟩ |
    ⟨_,_,rfl,rfl,_,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_,_⟩ | ⟨_,_,rfl,rfl,_,_,_,_⟩
  all_goals decide

#print axioms entry_image
#print axioms entry_low
#print axioms fourth_ports
#print axioms fifth_inverse
#print axioms sixth_inverse
#print axioms assemble
#print axioms fifth_sixth_values
end W20ScalarT240.Terminal53Low58Incoming
