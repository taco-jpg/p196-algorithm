import P196.W20ScalarT240.Terminal54FifteenSourceClosedAlgebra

namespace W20ScalarT240.Terminal57FiveFourteenNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source54 (j : Fin 3) (x p y : Nat) : List Nat :=
  Terminal54FifteenSourceClosed.triple j ++ [x,p,y]

def image55 (j : Fin 3) (x p y a : Nat) : List Nat :=
  (step 54 (source54 j x p y) a).take 6

def low3 (j : Fin 3) : Nat := if j.val=2 then 1 else 0

theorem low3_bound (j : Fin 3) : low3 j=0 ∨ low3 j=1 := by
  unfold low3
  split <;> simp

theorem image55_coordinates (j : Fin 3) (x p y a : Nat) :
    (image55 j x p y a).getD 3 0 =
      (x+low3 j)%10+(6+9*low3 j+(x+(p+(y+a)/10)/10)/10)%10 ∧
    (image55 j x p y a).getD 4 0 =
      (p+(x+low3 j)/10)%10+(x+(p+(y+a)/10)/10)%10 ∧
    (image55 j x p y a).getD 5 0 =
      (y+(p+(x+low3 j)/10)/10)%10+(p+(y+a)/10)%10 := by
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hj with hj | hj | hj
  · have he : j=(0 : Fin 3) := Fin.ext hj
    subst j
    exact ⟨rfl,rfl,rfl⟩
  · have he : j=(1 : Fin 3) := Fin.ext hj
    subst j
    exact ⟨rfl,rfl,rfl⟩
  · have he : j=(2 : Fin 3) := Fin.ext hj
    subst j
    exact ⟨rfl,rfl,rfl⟩

theorem fourth_fourteen_source (x B L : Nat)
    (hx : x≤18) (hB : B≤1) (hL : L=0 ∨ L=1)
    (image : (x+L)%10+(6+9*L+(x+B)/10)%10=14) :
    x=8 ∨ x=17 := by
  have hq : (x+B)/10=0 ∨ (x+B)/10=1 := by omega
  rcases hL with rfl | rfl <;>
    rcases hq with hq | hq <;>
    simp only [hq] at image <;> omega

theorem fifth_source (x p C L k : Nat)
    (hx : x=8 ∨ x=17) (hp : p≤18) (hC : C≤1) (hL : L≤1)
    (hk : k=9 ∨ k=10)
    (image : (p+(x+L)/10)%10+(x+(p+C)/10)%10=k) :
    p=k-8 ∨ p=k+1 := by
  have hB : (p+C)/10=0 ∨ (p+C)/10=1 := by omega
  rcases hx with rfl | rfl
  · have hlow : (8+L)/10=0 := by omega
    rcases hB with hB | hB <;>
      rcases hk with rfl | rfl <;>
      simp only [hlow,hB] at image <;> omega
  · have hlow : (17+L)/10=1 := by omega
    rcases hB with hB | hB <;>
      rcases hk with rfl | rfl <;>
      simp only [hlow,hB] at image <;> omega

theorem incoming_fifth_bounds (j : Fin 3) (x p y a k : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (hk : k=9 ∨ k=10)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=k) :
    (x=8 ∨ x=17) ∧ (p=k-8 ∨ p=k+1) ∧
      (image55 j x p y a).getD 5 0≤k+2 := by
  have coords := image55_coordinates j x p y a
  have hC : (y+a)/10≤1 := by omega
  have hB : (p+(y+a)/10)/10≤1 := by omega
  have hL := low3_bound j
  have hLle : low3 j≤1 := by omega
  have four := fourth_fourteen_source x ((p+(y+a)/10)/10) (low3 j)
    hx hB hL (coords.1.symm.trans fourth)
  have five := fifth_source x p ((y+a)/10) (low3 j) k
    four hp hC hLle hk (coords.2.1.symm.trans fifth)
  have reflected : (p+(y+a)/10)%10≤k-7 := by
    rcases hk with rfl | rfl <;>
      rcases five with five | five <;> omega
  have lowBound : (y+(p+(x+low3 j)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  refine ⟨four,five,?_⟩
  rw [coords.2.2]
  rcases hk with rfl | rfl <;> omega

theorem incoming_nine_upper (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=9) :
    (image55 j x p y a).getD 5 0≤11 :=
  (incoming_fifth_bounds j x p y a 9 hx hp hy ha
    (Or.inl rfl) fourth fifth).2.2

theorem incoming_ten_upper (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=10) :
    (image55 j x p y a).getD 5 0≤12 :=
  (incoming_fifth_bounds j x p y a 10 hx hp hy ha
    (Or.inr rfl) fourth fifth).2.2

def smallU (z c : Nat) : Nat := (z+1)%10+(z+c)%10

def small56 (z : Fin 12) (c : Fin 2) : List Nat :=
  (step 55 [7,6,7,14,9,z.val] c.val).take 6

def small57 (z : Fin 12) (c d : Fin 2) : List Nat :=
  (step 56 (small56 z c) d.val).take 5

private def SmallGate (z : Fin 12) (c d : Fin 2) : Prop :=
  (z.val+c.val)/10=1 →
  smallU z.val c.val≤4 ∧
  small56 z c=[14,12,15,9,0,smallU z.val c.val] ∧
  small57 z c d=[8,9,5,10,smallU z.val c.val]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 12) (c d : Fin 2) :
    Decidable (SmallGate z c d) := by
  unfold SmallGate
  infer_instance

private theorem small_gate :
    ∀ z : Fin 12, ∀ c d : Fin 2, SmallGate z c d := by
  decide +kernel

theorem small_forward (z : Fin 12) (c d : Fin 2)
    (source : (z.val+c.val)/10=1) :
    smallU z.val c.val≤4 ∧
    small56 z c=[14,12,15,9,0,smallU z.val c.val] ∧
    small57 z c d=[8,9,5,10,smallU z.val c.val] :=
  small_gate z c d source

#print axioms image55_coordinates
#print axioms fourth_fourteen_source
#print axioms fifth_source
#print axioms incoming_fifth_bounds
#print axioms incoming_nine_upper
#print axioms incoming_ten_upper
#print axioms small_forward
end W20ScalarT240.Terminal57FiveFourteenNineClosed
