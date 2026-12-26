import P196.Bands.Interfaces.InterfaceGrowth.Regions

/-! REPORT_205 D4. Equal returning oriented interfaces keep their canonical
cut separation. Literal intervening complete-run decompositions then give
the exact zero sum of run increments. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

theorem repeated_interface_run_sum (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q')
    (F : Nat → Word) (s N N' : Nat → Nat) (Z : Word) (L : List Nat)
    (h0 : RegionAt (pairWord n) (region F s N Z L) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (region F s N' Z L) p' q') :
    driftSum L N N'=0 := by
  have hv:=repeated_return_cuts n m u hd p q p' q' hpq hp hq
  have hl0:=region_at_length _ _ _ _ h0
  have hl1:=region_at_length _ _ _ _ h1
  have hl:=region_drift F s N N' Z L
  omega

theorem repeated_interface_nonnegative_runs (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q')
    (F : Nat → Word) (s N N' : Nat → Nat) (Z : Word) (L : List Nat)
    (h0 : RegionAt (pairWord n) (region F s N Z L) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (region F s N' Z L) p' q')
    (h : ∀ i,i∈L → N i≤N' i) : ∀ i,i∈L → N' i=N i :=
  zero_sum_nonnegative L N N'
    (repeated_interface_run_sum n m u hd p q p' q' hpq hp hq F s N N' Z L h0 h1) h

theorem repeated_interface_no_strict_growth (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q')
    (F : Nat → Word) (s N N' : Nat → Nat) (Z : Word) (L : List Nat) (hL : L≠[])
    (h0 : RegionAt (pairWord n) (region F s N Z L) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (region F s N' Z L) p' q') :
    ¬ (∀ i,i∈L → N i<N' i) := by
  intro h
  have he:=repeated_interface_nonnegative_runs n m u hd p q p' q' hpq hp hq
    F s N N' Z L h0 h1 (fun i hi=>Nat.le_of_lt (h i hi))
  cases L with
  | nil => exact hL rfl
  | cons i is =>
      have hh:=h i (by simp)
      have hh':=he i (by simp)
      omega

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.repeated_interface_run_sum
#print axioms PaperInterfaceGrowth.repeated_interface_nonnegative_runs
#print axioms PaperInterfaceGrowth.repeated_interface_no_strict_growth
