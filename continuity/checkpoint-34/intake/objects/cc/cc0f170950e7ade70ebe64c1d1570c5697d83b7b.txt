import Std

/-!
Finite forward cones for an abstract exception process.

A seed recorded at clock t is introduced at output time t+1. At final time K
it can move right at most K-t-1 positions, hence the strict bound d < K-t.
The lists may contain duplicates; their length is an upper bound for a cover.
This module assumes the propagation rule and per-clock seed bound explicitly.
It supplies no original decimal recurrence, clock schedule, uniform orbit
bound, or P196 conclusion. SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchForwardCones
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def cone (seeds : Nat → List Nat) (K : Nat) : List Nat :=
  (List.range K).flatMap (fun t =>
    (List.range (K-t)).flatMap (fun d =>
      (seeds t).map (fun x => x+d)))

theorem mem_cone_iff
    (seeds : Nat → List Nat) (K i : Nat) :
    i ∈ cone seeds K ↔
      ∃ t, t<K ∧ ∃ d, d<K-t ∧ ∃ x, x∈seeds t ∧ x+d=i := by
  simp only [cone,List.mem_flatMap,List.mem_range,List.mem_map]

private theorem cone_mem_next
    (seeds : Nat → List Nat) (n i : Nat)
    (hi : i∈cone seeds n) :
    i∈cone seeds (n+1) := by
  rcases (mem_cone_iff seeds n i).1 hi with ⟨t,ht,d,hd,x,hx,hxi⟩
  apply (mem_cone_iff seeds (n+1) i).2
  exact ⟨t,by omega,d,by omega,x,hx,hxi⟩

private theorem cone_mem_next_right
    (seeds : Nat → List Nat) (n i : Nat)
    (hi : i∈cone seeds n) :
    i+1∈cone seeds (n+1) := by
  rcases (mem_cone_iff seeds n i).1 hi with ⟨t,ht,d,hd,x,hx,hxi⟩
  apply (mem_cone_iff seeds (n+1) (i+1)).2
  exact ⟨t,by omega,d+1,by omega,x,hx,by omega⟩

private theorem layer_length
    (xs : List Nat) (n : Nat) :
    ((List.range n).flatMap (fun d =>
      xs.map (fun x => x+d))).length = n*xs.length := by
  simp only [List.length_flatMap,List.length_map,List.map_const',
    List.length_range,List.sum_replicate_nat]

private theorem weighted_length_bound
    (seeds : Nat → List Nat) (K C : Nat) (L : List Nat) :
    (∀ t, t∈L → (seeds t).length≤C) →
      (L.flatMap (fun t =>
        (List.range (K-t)).flatMap (fun d =>
          (seeds t).map (fun x => x+d)))).length ≤
        C*(L.map (fun t => K-t)).sum := by
  induction L with
  | nil =>
      intro _
      change 0≤0
      exact Nat.le_refl 0
  | cons t L ih =>
      intro hSize
      have ht : (seeds t).length≤C := hSize t List.mem_cons_self
      have hRest : ∀ u, u∈L → (seeds u).length≤C :=
        fun u hu => hSize u (List.mem_cons_of_mem t hu)
      have hTerm : (K-t)*(seeds t).length≤C*(K-t) := by
        calc
          (K-t)*(seeds t).length ≤ (K-t)*C :=
            Nat.mul_le_mul_left (K-t) ht
          _ = C*(K-t) := Nat.mul_comm (K-t) C
      rw [List.flatMap_cons,List.length_append,layer_length,
        List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add hTerm (ih hRest)

theorem cone_length_le
    (seeds : Nat → List Nat) (K C : Nat)
    (hSize : ∀ t, t<K → (seeds t).length≤C) :
    (cone seeds K).length ≤
      C*((List.range K).map (fun t => K-t)).sum := by
  exact weighted_length_bound seeds K C (List.range K)
    (fun t ht => hSize t (List.mem_range.1 ht))

theorem propagation_cover_and_length
    (seeds : Nat → List Nat) (Bad : Nat → Nat → Prop) (K C : Nat)
    (hZero : ∀ i, ¬Bad 0 i)
    (hStep : ∀ t, t<K → ∀ i, Bad (t+1) i →
      i∈seeds t ∨ Bad t i ∨ ∃ j, Bad t j ∧ i=j+1)
    (hSize : ∀ t, t<K → (seeds t).length≤C) :
    (∀ i, Bad K i → i∈cone seeds K) ∧
      (cone seeds K).length ≤
        C*((List.range K).map (fun t => K-t)).sum := by
  have hCover : ∀ n, n≤K → ∀ i, Bad n i → i∈cone seeds n := by
    intro n
    induction n with
    | zero =>
        intro _ i hi
        exact False.elim (hZero i hi)
    | succ n ih =>
        intro hn i hi
        have hnK : n<K := by omega
        have hPast : n≤K := by omega
        rcases hStep n hnK i hi with hSeed | hOld | ⟨j,hj,hShift⟩
        · apply (mem_cone_iff seeds (n+1) i).2
          exact ⟨n,by omega,0,by omega,i,hSeed,Nat.add_zero i⟩
        · exact cone_mem_next seeds n i (ih hPast i hOld)
        · rw [hShift]
          exact cone_mem_next_right seeds n j (ih hPast j hj)
  exact ⟨hCover K (Nat.le_refl K),cone_length_le seeds K C hSize⟩

theorem propagation_cover_twenty
    (seeds : Nat → List Nat) (Bad : Nat → Nat → Prop) (C : Nat)
    (hZero : ∀ i, ¬Bad 0 i)
    (hStep : ∀ t, t<20 → ∀ i, Bad (t+1) i →
      i∈seeds t ∨ Bad t i ∨ ∃ j, Bad t j ∧ i=j+1)
    (hSize : ∀ t, t<20 → (seeds t).length≤C) :
    (∀ i, Bad 20 i → i∈cone seeds 20) ∧
      (cone seeds 20).length≤210*C := by
  obtain ⟨hCover,hBound⟩ :=
    propagation_cover_and_length seeds Bad 20 C hZero hStep hSize
  have hWeight : ((List.range 20).map (fun t => 20-t)).sum=210 := by decide
  refine ⟨hCover,?_⟩
  calc
    (cone seeds 20).length ≤ C*210 := by
      simpa only [hWeight] using hBound
    _ = 210*C := Nat.mul_comm C 210

theorem propagation_cover_twelve
    (seeds : Nat → List Nat) (Bad : Nat → Nat → Prop) (C : Nat)
    (hZero : ∀ i, ¬Bad 0 i)
    (hStep : ∀ t, t<12 → ∀ i, Bad (t+1) i →
      i∈seeds t ∨ Bad t i ∨ ∃ j, Bad t j ∧ i=j+1)
    (hSize : ∀ t, t<12 → (seeds t).length≤C) :
    (∀ i, Bad 12 i → i∈cone seeds 12) ∧
      (cone seeds 12).length≤78*C := by
  obtain ⟨hCover,hBound⟩ :=
    propagation_cover_and_length seeds Bad 12 C hZero hStep hSize
  have hWeight : ((List.range 12).map (fun t => 12-t)).sum=78 := by decide
  refine ⟨hCover,?_⟩
  calc
    (cone seeds 12).length ≤ C*78 := by
      simpa only [hWeight] using hBound
    _ = 78*C := Nat.mul_comm C 78

end N152CarrySeparation.CarrySwitchForwardCones

#print axioms N152CarrySeparation.CarrySwitchForwardCones.mem_cone_iff
#print axioms N152CarrySeparation.CarrySwitchForwardCones.cone_length_le
#print axioms N152CarrySeparation.CarrySwitchForwardCones.propagation_cover_and_length
#print axioms N152CarrySeparation.CarrySwitchForwardCones.propagation_cover_twenty
#print axioms N152CarrySeparation.CarrySwitchForwardCones.propagation_cover_twelve
