import P196.InterfaceDynamics.MultibandSafety.Relength
import P196.InterfaceDynamics.MultibandSafety.Guards

/-! A finite cycle of literal trimming edges yields every guarded ordinary
iteration. An edge stores one actual literal witness; relengthing derives
its action at arbitrary guarded lengths with the same signed gains. -/

namespace PaperMultiBandSafety

open Agent109 PaperMultiBand Agent205.CyclicGuards

structure LiteralEdge where
  input : Config
  output : Config
  input_valid : input.Valid
  output_valid : output.Valid
  step : input.Step output

structure EdgeCycle where
  period : Nat
  positive : 0<period
  bands : Nat
  edge : Nat → LiteralEdge
  dimensions : ∀ j, j<period → dimension (edge j).input=bands
  closed : ∀ j, j<period → short (edge j).output=short (edge ((j+1)%period)).input

def EdgeCycle.gain (C : EdgeCycle) (j i : Nat) : Int :=
  configLengths (C.edge j).output i-configLengths (C.edge j).input i

def EdgeCycle.segment (C : EdgeCycle) (x : Nat → Int) (k j : Nat) : Config :=
  setLengths (C.edge (j%C.period)).input (phaseLengths C.gain C.period x k j)

theorem phase_wrap (d : Nat → Nat → Int) (P : Nat) (x : Nat → Int) (k : Nat) :
    phaseLengths d P x k P=phaseLengths d P x (k+1) 0 := by
  funext i
  simp only [phaseLengths,partialSum,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
  omega

theorem EdgeCycle.segment_guards (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x) (k j : Nat) (hj : j≤C.period)
    (i : Nat) (hi : i<C.bands) : 2≤phaseLengths C.gain C.period x k j i := by
  by_cases hj' : j<C.period
  · exact hg k j i hj' hi
  · have he : j=C.period := by omega
    rw [he,phase_wrap]
    exact hg (k+1) 0 i C.positive hi

theorem EdgeCycle.segment_lengths (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x) (k j : Nat) (hj : j≤C.period)
    (i : Nat) (hi : i<C.bands) :
    configLengths (C.segment x k j) i=phaseLengths C.gain C.period x k j i := by
  have hd := C.dimensions (j%C.period) (Nat.mod_lt _ C.positive)
  apply setLengths_values
  · intro q hq
    rw [hd] at hq
    exact C.segment_guards x hg k j hj q hq
  · rwa [hd]

theorem EdgeCycle.actual_band_growth (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x) (j i : Nat)
    (hj : j<C.period) (hi : i<C.bands) :
    TendsUp (fun k=>configLengths (C.segment x k j) i) ↔
      0<partialSum (fun t=>C.gain t i) C.period := by
  have he : (fun k=>configLengths (C.segment x k j) i)=
      (fun k=>phaseLengths C.gain C.period x k j i) := by
    funext k
    exact C.segment_lengths x hg k j (by omega) i hi
  rw [he,phase_growth_iff]

theorem EdgeCycle.segment_step (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x) (k j : Nat) (hj : j<C.period) :
    (C.segment x k j).Step (C.segment x k (j+1)) := by
  have hs := step_relength (C.edge j).input (C.edge j).output (C.edge j).step
    (phaseLengths C.gain C.period x k j) (phaseLengths C.gain C.period x k (j+1))
  have hn : Guarded (C.edge j).input (phaseLengths C.gain C.period x k j) := by
    intro i hi
    rw [C.dimensions j hj] at hi
    exact C.segment_guards x hg k j (by omega) i hi
  have hn' : Guarded (C.edge j).output (phaseLengths C.gain C.period x k (j+1)) := by
    intro i hi
    rw [step_dimension _ _ (C.edge j).step,C.dimensions j hj] at hi
    exact C.segment_guards x hg k (j+1) (by omega) i hi
  have hd : ∀ i, i<dimension (C.edge j).input →
      phaseLengths C.gain C.period x k (j+1) i=
        phaseLengths C.gain C.period x k j i+configLengths (C.edge j).output i-
          configLengths (C.edge j).input i := by
    intro i _
    simp only [phaseLengths,partialSum,EdgeCycle.gain]
    omega
  have hh := hs hn hn' hd
  rw [setLengths_shape _ _ _ (C.closed j hj)] at hh
  simpa only [EdgeCycle.segment,Nat.mod_eq_of_lt hj] using hh

theorem EdgeCycle.segment_path (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x) (k : Nat) :
    Path (C.segment x k) C.period := by
  refine ⟨?_,C.segment_step x hg k⟩
  intro j _
  exact setLengths_valid _ _ (C.edge (j%C.period)).input_valid

theorem EdgeCycle.segment_wrap (C : EdgeCycle) (x : Nat → Int) (k : Nat) :
    C.segment x k C.period=C.segment x (k+1) 0 := by
  simp only [EdgeCycle.segment,Nat.mod_self,Nat.zero_mod,phase_wrap]

theorem EdgeCycle.initial_shape (C : EdgeCycle) (x : Nat → Int) :
    C.segment x 0 0=setLengths (C.edge 0).input x := by
  have he : phaseLengths C.gain C.period x 0 0=x := by
    funext i
    simp [phaseLengths,partialSum]
  simp only [EdgeCycle.segment,Nat.zero_mod,he]

theorem EdgeCycle.segment_numeric (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x) (n : Nat)
    (hn : pairWord n=(setLengths (C.edge 0).input x).word) (k j : Nat) (hj : j≤C.period) :
    pairWord (Lychrel196.orbit n (k*C.period+j))=(C.segment x k j).word := by
  have base : ∀ k, pairWord (Lychrel196.orbit n (k*C.period))=(C.segment x k 0).word := by
    intro k
    induction k with
    | zero => simpa only [Nat.zero_mul,Lychrel196.orbit,C.initial_shape] using hn
    | succ k ih =>
      have hh := (C.segment_path x hg k).numeric (Lychrel196.orbit n (k*C.period)) ih
        C.period (Nat.le_refl _)
      rw [C.segment_wrap] at hh
      simpa only [LychrelCertificates.orbit_add,Nat.succ_mul] using hh
  have hh := (C.segment_path x hg k).numeric (Lychrel196.orbit n (k*C.period)) (base k) j hj
  simpa only [LychrelCertificates.orbit_add] using hh

theorem EdgeCycle.ordinary_safe (C : EdgeCycle) (x : Nat → Int)
    (hg : AllGuards C.gain C.period C.bands x)
    (hsafe : ∀ j, j<C.period → palindromeTest (C.edge j).input=false)
    (n : Nat) (hn : pairWord n=(setLengths (C.edge 0).input x).word) :
    ∀ t, ¬Lychrel196.Palindrome (Lychrel196.orbit (Lychrel196.step n) t) := by
  intro t hp
  have hj : t%C.period<C.period := Nat.mod_lt _ C.positive
  have he : t/C.period*C.period+t%C.period=t := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t C.period
  have hm := C.segment_numeric x hg n hn (t/C.period) (t%C.period) (by omega)
  rw [he] at hm
  have hv := (C.segment_path x hg (t/C.period)).valid (t%C.period) (by omega)
  have ht := (exact_palindrome_test (C.segment x (t/C.period) (t%C.period)) hv
    (Lychrel196.orbit n t) hm).mp (by
      simpa only [Lychrel196.orbit_from_step,Lychrel196.orbit] using hp)
  have hshort : short (C.segment x (t/C.period) (t%C.period))=short (C.edge (t%C.period)).input := by
    simp only [EdgeCycle.segment,Nat.mod_mod,setLengths_short]
  rw [test_shape_invariant _ _ hshort,hsafe _ hj] at ht
  contradiction

theorem EdgeCycle.finite_guard_soundness (C : EdgeCycle)
    (ht : ∀ i, i<C.bands → 0≤partialSum (fun t=>C.gain t i) C.period)
    (hsafe : ∀ j, j<C.period → palindromeTest (C.edge j).input=false)
    (n : Nat) (hn : pairWord n=
      (setLengths (C.edge 0).input (initialReserve C.gain C.period)).word) :
    ∀ t, ¬Lychrel196.Palindrome (Lychrel196.orbit (Lychrel196.step n) t) :=
  C.ordinary_safe _ (least_initial_vector C.gain C.period C.bands C.positive ht).1 hsafe n hn

end PaperMultiBandSafety
