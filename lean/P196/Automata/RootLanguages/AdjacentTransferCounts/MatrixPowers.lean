import P196.Automata.RootLanguages.AdjacentTransferCounts.Edges

/-! Small exact product certificates for the fourth transfer matrix.
Every cached table is proved to be the actual matrix power. -/
namespace P196.PaperAdjacentTransferCounts

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def fourCachedRows : Nat → List (List Nat)
  | 2 =>
    [[0,0,0,16,8,8,8,8],
     [16,16,16,32,16,16,0,0],
     [16,16,16,32,8,8,8,8],
     [8,8,8,40,16,16,16,16],
     [0,0,0,16,8,8,8,8],
     [16,16,16,32,16,16,0,0],
     [16,16,16,32,8,8,8,8],
     [0,0,0,48,24,24,24,24]]
  | 3 =>
    [[32,32,32,160,64,64,64,64],
     [128,128,128,320,128,128,64,64],
     [96,96,96,352,160,160,96,96],
     [96,96,96,416,176,176,144,144],
     [32,32,32,160,64,64,64,64],
     [128,128,128,320,128,128,64,64],
     [96,96,96,352,160,160,96,96],
     [96,96,96,480,192,192,192,192]]
  | 4 =>
    [[384,384,384,1664,704,704,576,576],
     [1024,1024,1024,3328,1408,1408,896,896],
     [1024,1024,1024,3584,1472,1472,1088,1088],
     [1088,1088,1088,4288,1792,1792,1408,1408],
     [384,384,384,1664,704,704,576,576],
     [1024,1024,1024,3328,1408,1408,896,896],
     [1024,1024,1024,3584,1472,1472,1088,1088],
     [1152,1152,1152,4992,2112,2112,1728,1728]]
  | 5 =>
    [[4352,4352,4352,17152,7168,7168,5632,5632],
     [9728,9728,9728,34304,14336,14336,10240,10240],
     [9984,9984,9984,37120,15616,15616,11520,11520],
     [11520,11520,11520,44288,18560,18560,14208,14208],
     [4352,4352,4352,17152,7168,7168,5632,5632],
     [9728,9728,9728,34304,14336,14336,10240,10240],
     [9984,9984,9984,37120,15616,15616,11520,11520],
     [13056,13056,13056,51456,21504,21504,16896,16896]]
  | _ => []

def fourCached (n s t : Nat) : Nat :=
  if n=1 then fourMatrix s t
  else ((fourCachedRows n).getD (fourStates.idxOf s) []).getD (fourStates.idxOf t) 0

private theorem four_product_check : [1,2,3,4].all (fun n =>
    fourStates.all (fun s => fourStates.all (fun t =>
      decide (fourCached (n+1) s t=matMul fourStates fourMatrix (fourCached n) s t))))=true := by
  decide +kernel

theorem four_cached_step (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 4)
    (s t : Nat) (hs : s ∈ fourStates) (ht : t ∈ fourStates) :
    fourCached (n+1) s t=matMul fourStates fourMatrix (fourCached n) s t := by
  have hm : n ∈ [1,2,3,4] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp four_product_check) n hm)) s hs)) t ht)

theorem four_cached_eq : ∀ n, 1 ≤ n → n ≤ 5 → ∀ s, s ∈ fourStates → ∀ t, t ∈ fourStates →
    fourCached n s t=matPower fourStates fourMatrix n s t := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn hmax s hs t ht
    by_cases hz : n=0
    · subst n
      change fourMatrix s t=matPower fourStates fourMatrix 1 s t
      exact (matPower_one fourStates (by decide) fourMatrix s t ht).symm
    · rw [four_cached_step n (by omega) (by omega) s t hs ht]
      change total fourStates (fun u => fourMatrix s u*fourCached n u t)=
        total fourStates (fun u => fourMatrix s u*matPower fourStates fourMatrix n u t)
      exact total_congr fourStates _ _ (fun u hu => congrArg (fun x => fourMatrix s u*x)
        (ih (by omega) (by omega) u hu t ht))

private theorem four_cached_relation_check : fourStates.all (fun s => fourStates.all (fun t => decide
    (fourCached 5 s t+8*fourCached 3 s t+96*fourCached 2 s t=12*fourCached 4 s t)))=true := by
  decide +kernel

theorem four_power_base (s t : Nat) (hs : s ∈ fourStates) (ht : t ∈ fourStates) :
    matPower fourStates fourMatrix 5 s t+8*matPower fourStates fourMatrix 3 s t+
      96*matPower fourStates fourMatrix 2 s t=12*matPower fourStates fourMatrix 4 s t := by
  have hc := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp four_cached_relation_check) s hs)) t ht)
  rwa [four_cached_eq 5 (by decide) (by decide) s hs t ht,
    four_cached_eq 3 (by decide) (by decide) s hs t ht,
    four_cached_eq 2 (by decide) (by decide) s hs t ht,
    four_cached_eq 4 (by decide) (by decide) s hs t ht] at hc

theorem four_trace_cached (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 5) :
    matrixTrace fourStates (matPower fourStates fourMatrix n)=matrixTrace fourStates (fourCached n) :=
  total_congr fourStates _ _ (fun s hs => (four_cached_eq n hn hmax s hs s hs).symm)

end P196.PaperAdjacentTransferCounts

