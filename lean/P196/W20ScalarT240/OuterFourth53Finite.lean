import P196.W20ScalarT240.OuterThird51Finite

/-! UNCOMPILED coherent fourth-column leaf. It reuses the original prefix
normalizer and proves only a small necessary branch at third53=6 or16.
No full cap, realization of the surviving values, or root-pair exclusion is asserted. -/
namespace W20ScalarT240.OuterFourth53
open ExceptionalPrefix
open OuterThird51 (prefixNext)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def next54 (beta x a : Nat) : Nat :=
  (x+beta)%10+(x+a)%10

def next55 (beta x a b : Nat) : Nat :=
  (next54 beta x a+1)%10+4+(next54 beta x a+b)/10

def SixFourth (beta x : Nat) : Prop :=
  if beta=0 then x=12 ∨ x=13 ∨ x=14 ∨ x=16 ∨ x=17 ∨ x=18
  else x=11 ∨ x=12 ∨ x=13 ∨ x=16 ∨ x=17 ∨ x=18

/-- Actual depth4 source/third-row inlet requirements at three retained boundaries. -/
def BoundaryBits (beta x a c : Nat) : Prop :=
  (beta=0 → x=14 → a=0) ∧
  (beta=0 → x=16 → a=1 ∧ c=1) ∧
  (beta=1 → x=11 → a=1 ∧ c=1)

private def sixFourthB (beta x : Nat) : Bool :=
  if beta=0 then
    decide (x=12) || decide (x=13) || decide (x=14) ||
      decide (x=16) || decide (x=17) || decide (x=18)
  else
    decide (x=11) || decide (x=12) || decide (x=13) ||
      decide (x=16) || decide (x=17) || decide (x=18)

private theorem sixFourthB_sound (beta x : Nat)
    (h : sixFourthB beta x=true) : SixFourth beta x := by
  by_cases hb : beta=0
  · simpa [sixFourthB,SixFourth,hb,or_assoc] using h
  · simpa [sixFourthB,SixFourth,hb,or_assoc] using h

/-- Boolean decision for the three boundary implications. Avoid the
compiler's generated nested implication/conjunction decision dictionary. -/
private def boundaryBitsB (beta x a c : Nat) : Bool :=
  (if beta=0 then if x=14 then decide (a=0) else true else true) &&
  (if beta=0 then if x=16 then (decide (a=1) && decide (c=1)) else true else true) &&
  (if beta=1 then if x=11 then (decide (a=1) && decide (c=1)) else true else true)

private theorem boundaryBitsB_sound (beta x a c : Nat)
    (h : boundaryBitsB beta x a c=true) : BoundaryBits beta x a c := by
  unfold BoundaryBits
  refine ⟨?_, ?_, ?_⟩
  · intro hb hx
    subst beta
    subst x
    simpa [boundaryBitsB] using h
  · intro hb hx
    subst beta
    subst x
    simpa [boundaryBitsB] using h
  · intro hb hx
    subst beta
    subst x
    simpa [boundaryBitsB] using h

private theorem checked_zero :
    ∀ x : Fin 19, ∀ a b c : Fin 2,
      (x.val+a.val)/10=1 →
      (next55 0 x.val a.val b.val+c.val)/10=1 →
      sixFourthB 0 x.val=true ∧ boundaryBitsB 0 x.val a.val c.val=true := by
  decide +kernel

private theorem checked_one :
    ∀ x : Fin 19, ∀ a b c : Fin 2,
      (x.val+a.val)/10=1 →
      (next55 1 x.val a.val b.val+c.val)/10=1 →
      sixFourthB 1 x.val=true ∧ boundaryBitsB 1 x.val a.val c.val=true := by
  decide +kernel

/-- Coherent fourth53→54→55 arithmetic with the SAME actual inlet bits. -/
theorem six_fourth_arithmetic (beta : Fin 2) (x a b c : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (x+a)/10=1)
    (hv : (next55 beta.val x a b+c)/10=1) :
    SixFourth beta.val x ∧ BoundaryBits beta.val x a c := by
  rcases beta with ⟨beta,hbeta⟩
  have hcases : beta=0 ∨ beta=1 := by omega
  rcases hcases with rfl | rfl
  · have hh := checked_zero ⟨x,by omega⟩ ⟨a,by omega⟩
      ⟨b,by omega⟩ ⟨c,by omega⟩ hu hv
    exact ⟨sixFourthB_sound 0 x hh.1, boundaryBitsB_sound 0 x a c hh.2⟩
  · have hh := checked_one ⟨x,by omega⟩ ⟨a,by omega⟩
      ⟨b,by omega⟩ ⟨c,by omega⟩ hu hv
    exact ⟨sixFourthB_sound 1 x hh.1, boundaryBitsB_sound 1 x a c hh.2⟩

def twoPrefix (offset beta x a b : Nat) : List Nat :=
  prefixNext (54+offset)
    (prefixNext (53+offset) [12,10+4*beta,6+10*beta,x] a) b

private theorem prefix_0_0 :
    ∀ x : Fin 19, ∀ a b : Fin 2,
      (x.val+a.val)/10=1 →
      twoPrefix 0 0 x.val a.val b.val=
        [7,6,6,next55 0 x.val a.val b.val] := by
  decide +kernel

private theorem prefix_0_80 :
    ∀ x : Fin 19, ∀ a b : Fin 2,
      (x.val+a.val)/10=1 →
      twoPrefix 80 0 x.val a.val b.val=
        [7,6,6,next55 0 x.val a.val b.val] := by
  decide +kernel

private theorem prefix_0_160 :
    ∀ x : Fin 19, ∀ a b : Fin 2,
      (x.val+a.val)/10=1 →
      twoPrefix 160 0 x.val a.val b.val=
        [7,6,6,next55 0 x.val a.val b.val] := by
  decide +kernel

private theorem prefix_1_0 :
    ∀ x : Fin 19, ∀ a b : Fin 2,
      (x.val+a.val)/10=1 →
      twoPrefix 0 1 x.val a.val b.val=
        [7,6,6,next55 1 x.val a.val b.val] := by
  decide +kernel

private theorem prefix_1_80 :
    ∀ x : Fin 19, ∀ a b : Fin 2,
      (x.val+a.val)/10=1 →
      twoPrefix 80 1 x.val a.val b.val=
        [7,6,6,next55 1 x.val a.val b.val] := by
  decide +kernel

private theorem prefix_1_160 :
    ∀ x : Fin 19, ∀ a b : Fin 2,
      (x.val+a.val)/10=1 →
      twoPrefix 160 1 x.val a.val b.val=
        [7,6,6,next55 1 x.val a.val b.val] := by
  decide +kernel

private theorem prefix_zero_all (k : Fin 3) (x : Fin 19) (a b : Fin 2)
    (hu : (x.val+a.val)/10=1) :
    twoPrefix (80*k.val) 0 x.val a.val b.val=
      [7,6,6,next55 0 x.val a.val b.val] := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact prefix_0_0 x a b hu
  · exact prefix_0_80 x a b hu
  · exact prefix_0_160 x a b hu

private theorem prefix_one_all (k : Fin 3) (x : Fin 19) (a b : Fin 2)
    (hu : (x.val+a.val)/10=1) :
    twoPrefix (80*k.val) 1 x.val a.val b.val=
      [7,6,6,next55 1 x.val a.val b.val] := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact prefix_1_0 x a b hu
  · exact prefix_1_80 x a b hu
  · exact prefix_1_160 x a b hu

/-- Direct computation in the unchanged original prefix operator. The actual
consumer separately retains both original partialEdgeB hypotheses. -/
theorem two_prefix_formula (k : Fin 3) (beta : Fin 2) (x a b : Nat)
    (hx : x≤18) (ha : a≤1) (hb : b≤1) (hu : (x+a)/10=1) :
    twoPrefix (80*k.val) beta.val x a b=
      [7,6,6,next55 beta.val x a b] := by
  rcases beta with ⟨beta,hbeta⟩
  have hcases : beta=0 ∨ beta=1 := by omega
  rcases hcases with rfl | rfl
  · exact prefix_zero_all k ⟨x,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ hu
  · exact prefix_one_all k ⟨x,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ hu

#print axioms six_fourth_arithmetic
#print axioms two_prefix_formula
end W20ScalarT240.OuterFourth53
