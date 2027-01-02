import P196.OriginalMotifScalarBoundaryLift

/-! SOURCE_ONLY_UNCOMPILED. Universal modulus-11 filter on every
legal scalar cap path after six clocks, WITHOUT assuming safety or
palindrome avoidance. Two original finite seeds with initial middle
lengths zero and one share the same cap trajectory. The accepted
uniform six-step divisibility theorem then forces both cap residues.
The condition holds at EVERY phase of a finite legal cycle. -/
namespace P196.OriginalMotifScalarBoundaryModEleven
open DecimalDigits
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem repunit_succ (L : Nat) :
    scalarRepunit (L+1)=scalarRepunit L+10^L := by
  simp only [scalarRepunit,value,Nat.one_mul]

private theorem repunit_nine (L : Nat) : 9*scalarRepunit L+1=10^L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [repunit_succ,Nat.pow_succ,Nat.mul_add]
    omega

private theorem packed_positive (S L x y d : Nat)
    (hy : 10^(S-1)≤y) : 0<scalarPacked S L x y d := by
  have hp : 0<y := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hy
  have hq : 0<10^L*y := Nat.mul_pos (Nat.pow_pos (by decide)) hp
  have hr : 0<d*scalarRepunit L+10^L*y := by omega
  have hs : 0<10^S*(d*scalarRepunit L+10^L*y) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hr
  unfold scalarPacked
  omega

private theorem grown_succ_initial (g : Nat → Nat) (L t : Nat) :
    grownMiddle g (L+1) t=grownMiddle g L t+1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [grownMiddle,ih]
    omega

private theorem cancel_pow10_mod11 (k a : Nat)
    (h : (10^k*a)%11=0) : a%11=0 := by
  induction k with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (10^k) 10,Nat.mul_assoc] at h
    have hz : (10^k*a)%11=0 := by omega
    exact ih hz

/-- A one-digit change of the uniform middle is an exact integer
difference with high coefficient 9y+d. -/
theorem packed_middle_difference (S L x y d : Nat) :
    scalarPacked S (L+1) x y d =
      scalarPacked S L x y d+10^(S+L)*(9*y+d) := by
  unfold scalarPacked
  rw [repunit_succ,Nat.pow_succ,Nat.pow_add,Nat.mul_assoc (10^L) 10 y]
  have hy : 10*y=y+9*y := by omega
  rw [hy]
  simp only [Nat.mul_add,Nat.mul_assoc]
  ac_rfl

/-- Exact two-packet representation, valid at all middle lengths. -/
theorem packed_nine_balance (S L x y d : Nat) :
    9*scalarPacked S L x y d+10^S*d =
      10^(S+L)*(9*y+d)+9*x := by
  calc
    _ = 9*x+10^S*(d*(9*scalarRepunit L+1)+10^L*(9*y)) := by
      simp only [scalarPacked,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
      ac_rfl
    _ = _ := by
      rw [repunit_nine,Nat.pow_add]
      simp only [Nat.mul_add,Nat.mul_assoc]
      ac_rfl

theorem packed_adjacent_mod11 (S L x y d : Nat)
    (h0 : scalarPacked S L x y d %11=0)
    (h1 : scalarPacked S (L+1) x y d %11=0) :
    (9*y+d)%11=0 ∧ (9*x)%11=(10^S*d)%11 := by
  have hdiff := congrArg (fun n : Nat => n%11)
    (packed_middle_difference S L x y d)
  have hprod : (10^(S+L)*(9*y+d))%11=0 := by
    simpa only [h1,Nat.add_mod,h0,Nat.zero_add,Nat.mod_mod] using hdiff.symm
  have hc := cancel_pow10_mod11 (S+L) (9*y+d) hprod
  have h9 : (9*scalarPacked S L x y d)%11=0 := by omega
  have hb := congrArg (fun n : Nat => n%11) (packed_nine_balance S L x y d)
  exact ⟨hc,by
    simpa only [Nat.add_mod,h9,hprod,Nat.zero_add,Nat.mod_mod] using hb.symm⟩

theorem scalar_legal_path_mod11 (S : Nat) (x y d g : Nat → Nat)
    (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (t : Nat) (ht : 6≤t) :
    (9*y t+d t)%11=0 ∧ (9*x t)%11=(10^S*d t)%11 := by
  have hy : 10^(S-1)≤y 0 := (h 0).2.1
  have h0 := AstraModular.orbit_mod11_eq_zero_of_six_le
    (scalarPacked S 0 (x 0) (y 0) (d 0)) t
    (packed_positive S 0 _ _ _ hy) ht
  have h1 := AstraModular.orbit_mod11_eq_zero_of_six_le
    (scalarPacked S 1 (x 0) (y 0) (d 0)) t
    (packed_positive S 1 _ _ _ hy) ht
  rw [scalar_legal_path_orbit S 0 x y d g hS h t] at h0
  rw [scalar_legal_path_orbit S 1 x y d g hS h t,
    grown_succ_initial g 0 t] at h1
  exact packed_adjacent_mod11 S (grownMiddle g 0 t) _ _ _ h0 h1

theorem scalar_legal_cycle_mod11 (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S) (hp : 0<p)
    (h : ∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x ((i+1)%p)) (y ((i+1)%p)) (d ((i+1)%p)) (g i)) :
    ∀ i, i<p →
      (9*y i+d i)%11=0 ∧ (9*x i)%11=(10^S*d i)%11 := by
  let X := fun t => x (t%p)
  let Y := fun t => y (t%p)
  let D := fun t => d (t%p)
  let G := fun t => g (t%p)
  have he : ∀ t, LegalScalarBoundary S (X t) (Y t) (D t)
      (X (t+1)) (Y (t+1)) (D (t+1)) (G t) := by
    intro t
    have hh := h (t%p) (Nat.mod_lt _ hp)
    rw [Nat.mod_add_mod] at hh
    exact hh
  intro i hi
  let t := i+p*6
  have ht : 6≤t := by dsimp [t]; omega
  have hm : t%p=i := by
    dsimp [t]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  have hh := scalar_legal_path_mod11 S X Y D G hS he t ht
  simpa only [X,Y,D,hm] using hh

private theorem pow10_mod11 (S : Nat) :
    10^S%11=if S%2=0 then 1 else 10 := by
  induction S with
  | zero => decide
  | succ S ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases h : S%2=0
    · have h' : (S+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (S+1)%2=0 := by omega
      simp [h,h']

/-- Explicit two-block residue filter. For d=3, high block y is
7 mod 11; for d=6, it is 3 mod 11. The low block has the same
residue at odd cap width and the negative residue at even width. -/
theorem scalar_legal_cycle_residues (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0<S) (hp : 0<p)
    (h : ∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x ((i+1)%p)) (y ((i+1)%p)) (d ((i+1)%p)) (g i)) :
    ∀ i, i<p →
      y i%11=(if d i=3 then 7 else 3) ∧
      x i%11=(if S%2=0 then 11-y i%11 else y i%11) := by
  intro i hi
  obtain ⟨hy,hx⟩ := scalar_legal_cycle_mod11 S p x y d g hS hp h i hi
  have hh := h i hi
  dsimp only [LegalScalarBoundary] at hh
  obtain ⟨_,_,_,_,_,_,hd,_,_,_,_,_⟩ := hh
  have hy' : y i%11=(if d i=3 then 7 else 3) := by
    rcases hd with h3|h6
    · rw [h3] at hy ⊢
      simp only [if_true]
      omega
    · rw [h6] at hy ⊢
      simp only [show (6:Nat)≠3 by decide,if_false]
      omega
  refine ⟨hy',?_⟩
  rw [Nat.mul_mod (10^S) (d i) 11,pow10_mod11] at hx
  rcases hd with h3|h6
  · by_cases hs : S%2=0 <;> simp [h3,hs] at hx hy' ⊢ <;> omega
  · by_cases hs : S%2=0 <;> simp [h6,hs] at hx hy' ⊢ <;> omega

#print axioms packed_middle_difference
#print axioms packed_nine_balance
#print axioms packed_adjacent_mod11
#print axioms scalar_legal_path_mod11
#print axioms scalar_legal_cycle_mod11
#print axioms scalar_legal_cycle_residues
end P196.OriginalMotifScalarBoundaryModEleven
