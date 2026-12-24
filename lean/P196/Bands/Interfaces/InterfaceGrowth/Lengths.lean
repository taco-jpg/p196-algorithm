import P196.Bands.Interfaces.InterfaceGrowth.ThreeRuns

/-! The most general D4 cancellation hypothesis: bounded words need
only retain their lengths. Their coefficients and run symbols may differ. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

theorem region_drift_same_fixed_lengths (F F' : Nat → Word) (s s' N N' : Nat → Nat)
    (Z Z' : Word) (L : List Nat) (hZ : Z'.length=Z.length)
    (hF : ∀ i,i∈L → (F' i).length=(F i).length) :
    ((region F' s' N' Z' L).length:Int)-(region F s N Z L).length=driftSum L N N' := by
  have he : L.map (fun i=>(F' i).length)=L.map (fun i=>(F i).length) :=
    List.map_congr_left hF
  rw [region_length,region_length,hZ,he,driftSum_eq]
  simp only [Int.natCast_add]
  omega

theorem repeated_run_sum_same_fixed_lengths (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q')
    (F F' : Nat → Word) (s s' N N' : Nat → Nat) (Z Z' : Word) (L : List Nat)
    (hZ : Z'.length=Z.length) (hF : ∀ i,i∈L → (F' i).length=(F i).length)
    (h0 : RegionAt (pairWord n) (region F s N Z L) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (region F' s' N' Z' L) p' q') :
    driftSum L N N'=0 := by
  have hv:=repeated_return_cuts n m u hd p q p' q' hpq hp hq
  have hl0:=region_at_length _ _ _ _ h0
  have hl1:=region_at_length _ _ _ _ h1
  have hl:=region_drift_same_fixed_lengths F F' s s' N N' Z Z' L hZ hF
  omega

theorem repeated_nonnegative_same_fixed_lengths (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q')
    (F F' : Nat → Word) (s s' N N' : Nat → Nat) (Z Z' : Word) (L : List Nat)
    (hZ : Z'.length=Z.length) (hF : ∀ i,i∈L → (F' i).length=(F i).length)
    (h0 : RegionAt (pairWord n) (region F s N Z L) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (region F' s' N' Z' L) p' q')
    (h : ∀ i,i∈L → N i≤N' i) : ∀ i,i∈L → N' i=N i :=
  zero_sum_nonnegative L N N'
    (repeated_run_sum_same_fixed_lengths n m u hd p q p' q' hpq hp hq
      F F' s s' N N' Z Z' L hZ hF h0 h1) h

theorem repeated_no_growth_same_fixed_lengths (n m : Nat) (u : Profile) (hd : u.low≠u.high)
    (p q p' q' : Int) (hpq : p<q)
    (hp : Returning n m u hd p p') (hq : Returning n m u hd q q')
    (F F' : Nat → Word) (s s' N N' : Nat → Nat) (Z Z' : Word) (L : List Nat) (hL : L≠[])
    (hZ : Z'.length=Z.length) (hF : ∀ i,i∈L → (F' i).length=(F i).length)
    (h0 : RegionAt (pairWord n) (region F s N Z L) p q)
    (h1 : RegionAt (pairWord (Lychrel196.orbit n m)) (region F' s' N' Z' L) p' q') :
    ¬ (∀ i,i∈L → N i<N' i) := by
  intro h
  have he:=repeated_nonnegative_same_fixed_lengths n m u hd p q p' q' hpq hp hq
    F F' s s' N N' Z Z' L hZ hF h0 h1 (fun i hi=>Nat.le_of_lt (h i hi))
  cases L with
  | nil => exact hL rfl
  | cons i is =>
      have hh:=h i (by simp)
      have hh':=he i (by simp)
      omega

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.region_drift_same_fixed_lengths
#print axioms PaperInterfaceGrowth.repeated_run_sum_same_fixed_lengths
#print axioms PaperInterfaceGrowth.repeated_nonnegative_same_fixed_lengths
#print axioms PaperInterfaceGrowth.repeated_no_growth_same_fixed_lengths
