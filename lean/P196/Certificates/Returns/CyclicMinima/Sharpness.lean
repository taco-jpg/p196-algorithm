import P196.Certificates.Returns.CyclicMinima.Minima

/-! The 2P ceiling is sharp for abstract gain data. Negative total drift
prevents an actual infinite traversal regardless of any auxiliary variables
or correlations in a proposed invariant domain. -/

namespace PaperCyclicMinima

open Agent205.CyclicGuards

def extremal (P i : Nat) : Int :=
  if i+1<P then -2 else 2*((P:Int)-1)

theorem extremal_floor (P : Nat) (hP : 0<P) (i : Nat) : -2≤extremal P i := by
  simp only [extremal]
  split <;> omega

theorem extremal_prefix (P n : Nat) (hn : n<P) :
    partialSum (extremal P) n=-2*(n:Int) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum,ih (by omega)]
    simp only [extremal,hn,if_true]
    omega

theorem extremal_total (P : Nat) (hP : 0<P) : partialSum (extremal P) P=0 := by
  have he : P=(P-1)+1 := by omega
  rw [he,partialSum]
  rw [← he,extremal_prefix P (P-1) (by omega)]
  simp only [extremal]
  split <;> omega

theorem ceiling_sharp (P : Nat) (hP : 0<P) :
    CyclicBounds (extremal P) (fun _ => 2) P (leastAt (extremal P) P) ∧
      leastAt (extremal P) P 0=2*(P:Int) := by
  refine ⟨leastAt_feasible _ P hP (by rw [extremal_total P hP]; omega),?_⟩
  have hhi := leastAt_ceiling (extremal P) P hP (fun i _ => extremal_floor P hP i) 0
  have hlo := (leastAt_iff (extremal P) P 0 hP _).mp
    (Int.le_refl (leastAt (extremal P) P 0)) (P-1) (by omega)
  have he : partialSum (rotated (extremal P) P 0) (P-1)=
      partialSum (extremal P) (P-1) := by
    apply partialSum_congr
    intro i hi
    simp only [rotated,Nat.zero_add,Nat.mod_eq_of_lt (show i<P by omega)]
  rw [he,extremal_prefix P (P-1) (by omega)] at hlo
  omega

theorem actual_segment (a x : Nat → Int) (P : Nat)
    (hs : ∀ t, x (t+1)=x t+a (t%P)) (i k : Nat) :
    x (i+k)=x i+partialSum (rotated a P i) k := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [show i+(k+1)=(i+k)+1 by omega,hs,ih]
    simp only [partialSum,rotated]
    omega

theorem actual_cycle_drift (a x : Nat → Int) (P : Nat)
    (hs : ∀ t, x (t+1)=x t+a (t%P)) (n : Nat) :
    x (n*P)=x 0+(n:Int)*partialSum a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,actual_segment a x P hs,rotated_total,ih]
    rw [show ((n+1:Nat):Int)=(n:Int)+1 by omega,Int.add_mul,Int.one_mul]
    omega

theorem negative_drift_exits (a x : Nat → Int) (P : Nat)
    (hs : ∀ t, x (t+1)=x t+a (t%P)) (ht : partialSum a P<0) :
    ∃ n, x (n*P)<2 := by
  let n := (x 0).toNat+1
  refine ⟨n,?_⟩
  rw [actual_cycle_drift a x P hs]
  have hn : x 0<(n:Int) := by
    by_cases hx : 0≤x 0
    · have hh := Int.toNat_of_nonneg hx
      dsimp [n]
      omega
    · dsimp [n]
      omega
  have hd : partialSum a P≤-1 := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hd (show 0≤(n:Int) by omega)
  simp only [Int.mul_neg,Int.mul_one] at hm
  omega

theorem no_correlated_infinite_domain (a : Nat → Int) (P : Nat)
    (ht : partialSum a P<0) (D : Int → Int → Prop)
    (hfloor : ∀ g h, D g h → 2≤g) :
    ¬ ∃ x y : Nat → Int, (∀ t, D (x t) (y t)) ∧
      (∀ t, x (t+1)=x t+a (t%P)) := by
  rintro ⟨x,y,hD,hs⟩
  obtain ⟨n,hn⟩ := negative_drift_exits a x P hs ht
  have hh := hfloor _ _ (hD (n*P))
  omega

end PaperCyclicMinima
