import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceAlgebra

namespace W20ScalarT240.Terminal56SixSixteenElevenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def low54 (i : Fin 3) : Nat := if i.val=0 then 0 else 1
def fifth54 (i : Fin 3) : Nat := if i.val=0 then 5 else 14

def middle55 (i : Fin 3) (u t : Fin 19) (B : Fin 2) : List Nat :=
  (step 54 (Terminal56SixSixteenSixthSource.source54 i ++ [u.val,t.val]) B.val).take 7

def tail56 (p : Fin 19) (C : Fin 2) : List Nat :=
  (step 55 [7,6,3,5,8,5,p.val] C.val).take 7

def tail57 (p : Fin 19) (C D : Fin 2) : List Nat :=
  (step 56 (tail56 p C) D.val).take 6

private theorem family_values (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hi with hi | hi | hi
  · exact Or.inl (Fin.ext hi)
  · exact Or.inr (Or.inl (Fin.ext hi))
  · exact Or.inr (Or.inr (Fin.ext hi))

private theorem bit_values (b : Fin 2) : b=0 ∨ b=1 := by
  have hb : b.val=0 ∨ b.val=1 := by omega
  rcases hb with hb | hb
  · exact Or.inl (Fin.ext hb)
  · exact Or.inr (Fin.ext hb)

theorem source56_sixth_image (v c : Nat) :
    ((step 55 [7,6,3,5,8,v] c).take 6).getD 5 0=
      v%10+(v+c)%10 := by rfl

theorem eleven_preimage (v c : Nat) (hv : v≤18) (hc : c≤1)
    (cut5 : (v+c)/10=0) (image : v%10+(v+c)%10=11) :
    v=5 ∧ c=1 := by
  have smallSum : v+c<10 := by omega
  have smallV : v<10 := by omega
  rw [Nat.mod_eq_of_lt smallV,Nat.mod_eq_of_lt smallSum] at image
  omega

theorem middle_sixth (i : Fin 3) (u t : Fin 19) (B : Fin 2) :
    (middle55 i u t B).getD 5 0=
      (u.val+low54 i)%10+
        (fifth54 i+(u.val+(t.val+B.val)/10)/10)%10 := by
  rcases family_values i with rfl | rfl | rfl <;> rfl

theorem middle_seventh (i : Fin 3) (u t : Fin 19) (B : Fin 2) :
    (middle55 i u t B).getD 6 0=
      (t.val+(u.val+low54 i)/10)%10+
        (u.val+(t.val+B.val)/10)%10 := by
  rcases family_values i with rfl | rfl | rfl <;> rfl

private theorem fifth_low_preimage (u b : Nat) (hu : u≤18) (hb : b≤1)
    (image : u%10+(5+(u+b)/10)%10=5) : u=0 := by
  have quotient : (u+b)/10≤1 := by omega
  have small : 5+(u+b)/10<10 := by omega
  rw [Nat.mod_eq_of_lt small] at image
  have zero : (u+b)/10=0 := by omega
  have short : u<10 := by omega
  rw [Nat.mod_eq_of_lt short] at image
  omega

private theorem fifth_high_preimage (u b : Nat) (hu : u≤18) (hb : b≤1)
    (image : (u+1)%10+(14+(u+b)/10)%10=5) :
    u=0 ∨ (u=9 ∧ b=1) := by
  have quotient : (u+b)/10≤1 := by omega
  have reflected : (14+(u+b)/10)%10=4+(u+b)/10 := by omega
  rw [reflected] at image
  have equation : (u+1)%10+(u+b)/10=1 := by omega
  by_cases low : u≤8
  · have remainder : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have zero : (u+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [remainder,zero] at equation
    exact Or.inl (by omega)
  · by_cases nine : u≤9
    · have value : u=9 := by omega
      refine Or.inr ⟨value,?_⟩
      rw [value] at equation
      omega
    · have large : 10≤u := by omega
      have one : (u+b)/10=1 := by omega
      have remainder : (u+1)%10=u-9 := by omega
      rw [one,remainder] at equation
      omega

private theorem middle_seventh_bound (u t b L : Nat) (hb : b≤1) (hL : L≤1)
    (source : u=0 ∨ (u=9 ∧ L=1 ∧ b=1)) :
    (t+(u+L)/10)%10+(u+b)%10≤10 := by
  rcases source with rfl | ⟨rfl,rfl,rfl⟩
  · have smallL : L<10 := by omega
    have smallB : b<10 := by omega
    simp only [Nat.zero_add,Nat.div_eq_of_lt smallL,Nat.add_zero,
      Nat.mod_eq_of_lt smallB]
    have remainder := Nat.mod_lt t (by decide : 0<10)
    omega
  · change (t+1)%10≤10
    exact Nat.le_of_lt (Nat.mod_lt (t+1) (by decide : 0<10))

theorem middle_seventh_upper (i : Fin 3) (u t : Fin 19) (B : Fin 2)
    (image : (middle55 i u t B).getD 5 0=5) :
    (middle55 i u t B).getD 6 0≤10 := by
  let b : Nat := (t.val+B.val)/10
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have ht : t.val≤18 := Nat.le_of_lt_succ t.isLt
  have hB : B.val≤1 := Nat.le_of_lt_succ B.isLt
  have hb : b≤1 := by dsimp [b]; omega
  have hL : low54 i≤1 := by unfold low54; split <;> decide
  have value : (u.val+low54 i)%10+(fifth54 i+(u.val+b)/10)%10=5 := by
    simpa only [middle_sixth] using image
  have source : u.val=0 ∨ (u.val=9 ∧ low54 i=1 ∧ b=1) := by
    by_cases hi : i.val=0
    · have scalar : u.val%10+(5+(u.val+b)/10)%10=5 := by
        simpa only [low54,fifth54,hi,↓reduceIte,Nat.add_zero] using value
      exact Or.inl (fifth_low_preimage u.val b hu hb scalar)
    · have scalar : (u.val+1)%10+(14+(u.val+b)/10)%10=5 := by
        simpa only [low54,fifth54,hi,↓reduceIte] using value
      rcases fifth_high_preimage u.val b hu hb scalar with zero | ⟨nine,one⟩
      · exact Or.inl zero
      · exact Or.inr ⟨nine,by simp only [low54,hi,↓reduceIte],one⟩
  rw [middle_seventh]
  exact middle_seventh_bound u.val t.val b (low54 i) hb hL source

theorem tail_sixth_upper (p : Fin 19) (C D : Fin 2)
    (upper : p.val≤10) (cut6 : (p.val+C.val)/10=1) :
    (tail57 p C D).getD 5 0≤3 := by
  have hC : C.val≤1 := Nat.le_of_lt_succ C.isLt
  have values : p.val=9 ∨ p.val=10 := by omega
  rcases values with nine | ten
  · have ep : p=(9 : Fin 19) := Fin.ext nine
    have ec : C=(1 : Fin 2) := Fin.ext (by omega)
    subst p
    subst C
    rcases bit_values D with rfl | rfl <;> decide +kernel
  · have ep : p=(10 : Fin 19) := Fin.ext ten
    subst p
    rcases bit_values C with rfl | rfl <;>
      rcases bit_values D with rfl | rfl <;> decide +kernel

#print axioms source56_sixth_image
#print axioms eleven_preimage
#print axioms middle_sixth
#print axioms middle_seventh
#print axioms middle_seventh_upper
#print axioms tail_sixth_upper
end W20ScalarT240.Terminal56SixSixteenElevenClosed
