import P196.DigitCarry.Centres.ThreeRun.Ordinary
import P196.DigitCarry.Centres.ThreeRun.Classification

/-! Exact finite counts and the lower-density consequence for actual
palindrome-free ordinary orbits. -/

namespace PaperThreeRun

open Lychrel196 DecimalQuantitativeMass

def visitBit (n t : Nat) : Nat := if 5≤profileRuns (orbit n t) then 1 else 0

def visitCount (n t₀ : Nat) : Nat → Nat
  | 0 => 0
  | N+1 => visitCount n t₀ N + visitBit n (t₀+N)

def visitTimes (n t₀ N : Nat) : List Nat :=
  (List.range' t₀ N).filter (fun t => decide (5≤profileRuns (orbit n t)))

theorem visitTimes_mem (n t₀ N t : Nat) :
    t∈visitTimes n t₀ N ↔ t₀≤t ∧ t<t₀+N ∧ 5≤profileRuns (orbit n t) := by
  simp [visitTimes,List.mem_range'_1,and_assoc]

theorem visitTimes_nodup (n t₀ N : Nat) : (visitTimes n t₀ N).Nodup :=
  List.Pairwise.filter _ List.nodup_range'

theorem visitCount_eq_length (n t₀ N : Nat) :
    visitCount n t₀ N=(visitTimes n t₀ N).length := by
  induction N with
  | zero => simp [visitTimes,visitCount]
  | succ N ih =>
    simp only [visitTimes] at ih ⊢
    rw [List.range'_1_concat,List.filter_append,List.length_append,← ih]
    by_cases h : 5≤profileRuns (orbit n (t₀+N)) <;> simp [visitCount,visitBit,h]

theorem visitCount_add (n t₀ N M : Nat) :
    visitCount n t₀ (N+M)=visitCount n t₀ N+visitCount n (t₀+N) M := by
  induction M with
  | zero => simp [visitCount]
  | succ M ih =>
    rw [show N+(M+1)=(N+M)+1 by omega,visitCount,ih,visitCount]
    rw [show t₀+(N+M)=t₀+N+M by omega]
    omega

theorem visitCount_mono (n t₀ N M : Nat) (hNM : N≤M) :
    visitCount n t₀ N≤visitCount n t₀ M := by
  have hs := visitCount_add n t₀ N (M-N)
  rw [show N+(M-N)=M by omega] at hs
  omega

theorem visitCount_three (n t : Nat)
    (h : ∃ j, j<3 ∧ 5≤profileRuns (orbit n (t+j))) : 1≤visitCount n t 3 := by
  obtain ⟨j,hj,hj5⟩ := h
  have hjc : j=0 ∨ j=1 ∨ j=2 := by omega
  have hb : visitBit n (t+j)=1 := by simp [visitBit,hj5]
  rcases hjc with rfl | rfl | rfl <;> simp only [visitCount,Nat.add_zero] at hb ⊢ <;> omega

theorem triples_count (n t₀ R : Nat)
    (hwin : ∀ t, t₀≤t → ∃ j, j<3 ∧ 5≤profileRuns (orbit n (t+j))) :
    R≤visitCount n t₀ (3*R) := by
  induction R with
  | zero => simp [visitCount]
  | succ R ih =>
    have h3 := visitCount_three n (t₀+3*R) (hwin _ (by omega))
    have hs := visitCount_add n t₀ (3*R) 3
    rw [show 3*(R+1)=3*R+3 by omega,hs]
    omega

/-- REPORT_207 (18): every complete triple contributes a distinct
actual orbit time whose entire profile has at least five maximal runs. -/
theorem orbit_count_bound (n : Nat) (hn : 0<n) (hp : IsLychrel n)
    (t₀ : Nat) (hwidth : 5≤decimalLength (orbit n t₀)) (N : Nat) :
    N/3≤visitCount n t₀ N := by
  have hwin : ∀ t, t₀≤t → ∃ j, j<3 ∧ 5≤profileRuns (orbit n (t+j)) := by
    intro t ht
    exact orbit_three_window n hn hp t (Nat.le_trans hwidth (orbit_width_from n hn t₀ t ht))
  have hs := triples_count n t₀ (N/3) hwin
  exact Nat.le_trans hs (visitCount_mono n t₀ (3*(N/3)) N (by omega))

/-- The exact density bound with the at-most-two residual states shown. -/
theorem density_error_bound (n : Nat) (hn : 0<n) (hp : IsLychrel n)
    (t₀ : Nat) (hwidth : 5≤decimalLength (orbit n t₀)) (N : Nat) :
    N≤3*visitCount n t₀ N+2 := by
  have hc := orbit_count_bound n hn hp t₀ hwidth N
  omega

/-- Rational lower-density formulation: every rational threshold below
one third is eventually attained uniformly in all prefix lengths. Taking
k to infinity gives lower asymptotic density at least one third. -/
theorem density_one_third (n : Nat) (hn : 0<n) (hp : IsLychrel n)
    (t₀ : Nat) (hwidth : 5≤decimalLength (orbit n t₀)) (k N : Nat)
    (hk : 0<k) (hN : 2*k≤N) :
    (k-1)*N≤3*k*visitCount n t₀ N := by
  have hd := density_error_bound n hn hp t₀ hwidth N
  have hm := Nat.mul_le_mul_left k hd
  rw [Nat.mul_add] at hm
  have hs : (k-1)*N+N=k*N := by
    have he := congrArg (fun j : Nat => j*N) (show k-1+1=k by omega)
    simpa only [Nat.add_mul,Nat.one_mul] using he
  rw [← Nat.mul_assoc,show k*3=3*k by omega] at hm
  omega

theorem eventual_count_bound (n : Nat) (hn : 0<n) (hp : IsLychrel n) :
    ∃ t₀, ∀ N, N/3≤visitCount n t₀ N := by
  obtain ⟨t₀,ht₀⟩ := reaches_width_five n hn
  exact ⟨t₀,orbit_count_bound n hn hp t₀ ht₀⟩

/-- Removing a finite initial prefix only adds a fixed error to the
unshifted count of all orbit times. -/
theorem global_density_error (n : Nat) (hn : 0<n) (hp : IsLychrel n) :
    ∃ C, ∀ N, N≤3*visitCount n 0 N+C := by
  obtain ⟨t₀,ht₀⟩ := reaches_width_five n hn
  refine ⟨t₀+2,?_⟩
  intro N
  by_cases hN : t₀≤N
  · have he := density_error_bound n hn hp t₀ ht₀ (N-t₀)
    have hs := visitCount_add n 0 t₀ (N-t₀)
    rw [Nat.zero_add,show t₀+(N-t₀)=N by omega] at hs
    omega
  · omega

/-- Full lower asymptotic density at least one third, expressed by
all positive rational tolerances in the unshifted ordinary orbit. -/
theorem global_density_one_third (n : Nat) (hn : 0<n) (hp : IsLychrel n)
    (k : Nat) (hk : 0<k) :
    ∃ N₀, ∀ N, N₀≤N → (k-1)*N≤3*k*visitCount n 0 N := by
  obtain ⟨C,hC⟩ := global_density_error n hn hp
  refine ⟨k*C,?_⟩
  intro N hN
  have hm := Nat.mul_le_mul_left k (hC N)
  rw [Nat.mul_add,← Nat.mul_assoc,show k*3=3*k by omega] at hm
  have hs : (k-1)*N+N=k*N := by
    have he := congrArg (fun j : Nat => j*N) (show k-1+1=k by omega)
    simpa only [Nat.add_mul,Nat.one_mul] using he
  omega

/-- A three-run bound on every intermediate state of any tail is
incompatible with a positive palindrome-free ordinary orbit. -/
theorem no_eventual_three_run_orbit (n : Nat) (hn : 0<n) (hp : IsLychrel n) :
    ¬ ∃ t₀, ∀ t, t₀≤t → profileRuns (orbit n t)≤3 := by
  rintro ⟨s,hs⟩
  obtain ⟨t₀,hwin⟩ := eventual_three_windows n hn hp
  obtain ⟨j,hj,hfive⟩ := hwin (max s t₀) (Nat.le_max_right _ _)
  have hthree := hs (max s t₀+j) (by omega)
  omega

#print axioms reduced_exists
#print axioms runCount_expand
#print axioms reduced_unique
#print axioms symmetric_small_shape
#print axioms symmetric_small_count
#print axioms norm_three_low
#print axioms norm_case_II
#print axioms norm_case_IV
#print axioms norm_case_V
#print axioms norm_case_VI
#print axioms norm_case_VII
#print axioms fold_three_low
#print axioms fold_case_II_one
#print axioms fold_case_II
#print axioms fold_case_IV
#print axioms fold_case_V
#print axioms fold_case_VI
#print axioms fold_case_VII
#print axioms fold_one_high
#print axioms count_lowHigh_one
#print axioms count_lowHigh
#print axioms count_neutralHigh
#print axioms count_high
#print axioms three_survivor_iff
#print axioms ridge_escape
#print axioms IIA_escape
#print axioms IIB_escape
#print axioms high_second_escape
#print axioms word_two_step_escape
#print axioms profile_length
#print axioms profile_step
#print axioms palNext_iff
#print axioms ordinary_two_step_escape
#print axioms ordinary_three_window
#print axioms orbit_three_window
#print axioms reaches_width_five
#print axioms eventual_three_windows
#print axioms visitTimes_mem
#print axioms visitTimes_nodup
#print axioms visitCount_eq_length
#print axioms orbit_count_bound
#print axioms density_error_bound
#print axioms density_one_third
#print axioms eventual_count_bound
#print axioms global_density_error
#print axioms global_density_one_third
#print axioms no_eventual_three_run_orbit

end PaperThreeRun
