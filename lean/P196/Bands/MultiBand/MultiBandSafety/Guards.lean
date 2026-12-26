import P196.Certificates.Returns.CyclicMinima.Sharpness

/-! All phases of all laps, coordinatewise, with exact least initial
reserves. The already verified reserve and negative-drift theorems are reused. -/

namespace PaperMultiBandSafety

open Agent205.CyclicGuards

def phaseLengths (d : Nat → Nat → Int) (P : Nat) (x : Nat → Int)
    (k j i : Nat) : Int :=
  x i+(k:Int)*partialSum (fun t=>d t i) P+partialSum (fun t=>d t i) j

def initialReserve (d : Nat → Nat → Int) (P i : Nat) : Int :=
  reserve (fun t=>d t i) (fun _=>2) (P-1)

def AllGuards (d : Nat → Nat → Int) (P r : Nat) (x : Nat → Int) : Prop :=
  ∀ k j i, j<P → i<r → 2≤phaseLengths d P x k j i

theorem nonnegative_of_all_laps (x D : Int) (h : ∀ k : Nat, 2≤x+(k:Int)*D) : 0≤D := by
  by_cases hd : 0≤D
  · exact hd
  apply False.elim
  have hs : ∀ t : Nat, x+((t+1:Nat):Int)*D=(x+(t:Int)*D)+D := by
    intro t
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega
  obtain ⟨n,hn⟩ := PaperCyclicMinima.negative_drift_exits (fun _=>D)
    (fun t=>x+(t:Int)*D) 1 hs (by simp only [partialSum,Int.zero_add]; omega)
  simp only [Nat.mul_one] at hn
  have hh := h n
  omega

theorem all_guards_iff (d : Nat → Nat → Int) (P r : Nat) (hP : 0<P) (x : Nat → Int) :
    AllGuards d P r x ↔ ∀ i, i<r →
      initialReserve d P i≤x i ∧ 0≤partialSum (fun t=>d t i) P := by
  constructor
  · intro h i hi
    refine ⟨?_,?_⟩
    · apply (initial_reserve_iff (fun t=>d t i) (fun _=>2) P hP (x i)).mpr
      intro j hj
      have hh := h 0 j i hj hi
      simpa only [phaseLengths,Int.natCast_zero,Int.zero_mul,Int.add_zero] using hh
    · apply nonnegative_of_all_laps (x i)
      intro k
      have hh := h k 0 i hP hi
      simpa only [phaseLengths,partialSum,Int.add_zero] using hh
  · intro h k j i hj hi
    exact every_traversal_guard (fun t=>d t i) (fun _=>2) P hP (x i)
      (h i hi).2 (h i hi).1 k j hj

theorem indefinite_guards_iff (d : Nat → Nat → Int) (P r : Nat) (hP : 0<P) :
    (∃ x, AllGuards d P r x) ↔ ∀ i, i<r → 0≤partialSum (fun t=>d t i) P := by
  constructor
  · rintro ⟨x,hx⟩ i hi
    exact ((all_guards_iff d P r hP x).mp hx i hi).2
  · intro h
    exact ⟨initialReserve d P,(all_guards_iff d P r hP _).mpr
      (fun i hi=>⟨Int.le_refl _,h i hi⟩)⟩

theorem least_initial_vector (d : Nat → Nat → Int) (P r : Nat) (hP : 0<P)
    (ht : ∀ i, i<r → 0≤partialSum (fun t=>d t i) P) :
    AllGuards d P r (initialReserve d P) ∧
      ∀ x, AllGuards d P r x → ∀ i, i<r → initialReserve d P i≤x i := by
  refine ⟨(all_guards_iff d P r hP _).mpr (fun i hi=>⟨Int.le_refl _,ht i hi⟩),?_⟩
  intro x hx i hi
  exact ((all_guards_iff d P r hP x).mp hx i hi).1

def TendsUp (f : Nat → Int) : Prop := ∀ H : Int, ∃ K : Nat, ∀ k, K≤k → H≤f k

theorem affine_tendsUp_iff (x D : Int) :
    TendsUp (fun k=>x+(k:Int)*D) ↔ 0<D := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := h (x+1)
    have hh := hK K (Nat.le_refl _)
    dsimp only at hh
    by_cases hn : 0<D
    · exact hn
    have hm := Int.mul_le_mul_of_nonneg_left (show D≤0 by omega) (show 0≤(K:Int) by omega)
    simp only [Int.mul_zero] at hm
    omega
  · intro h H
    refine ⟨(H-x).toNat,?_⟩
    intro k hk
    dsimp only
    have hm := Int.mul_le_mul_of_nonneg_left (show 1≤D by omega) (show 0≤(k:Int) by omega)
    simp only [Int.mul_one] at hm
    by_cases hz : 0≤H-x
    · have he := Int.toNat_of_nonneg hz
      omega
    · omega

theorem phase_growth_iff (d : Nat → Nat → Int) (P : Nat) (x : Nat → Int) (j i : Nat) :
    TendsUp (fun k=>phaseLengths d P x k j i) ↔ 0<partialSum (fun t=>d t i) P := by
  have he : (fun k=>phaseLengths d P x k j i)=
      (fun (k:Nat)=>(x i+partialSum (fun t=>d t i) j)+(k:Int)*partialSum (fun t=>d t i) P) := by
    funext k
    simp only [phaseLengths]
    omega
  rw [he,affine_tendsUp_iff]

theorem every_band_grows_iff (d : Nat → Nat → Int) (P r : Nat) (hP : 0<P) (x : Nat → Int) :
    (∀ j i, j<P → i<r → TendsUp (fun k=>phaseLengths d P x k j i)) ↔
      ∀ i, i<r → 0<partialSum (fun t=>d t i) P := by
  constructor
  · intro h i hi
    exact (phase_growth_iff d P x 0 i).mp (h 0 i hP hi)
  · intro h j i _ hi
    exact (phase_growth_iff d P x j i).mpr (h i hi)

end PaperMultiBandSafety
