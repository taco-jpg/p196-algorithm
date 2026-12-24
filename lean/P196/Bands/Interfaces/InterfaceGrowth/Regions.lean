import P196.Bands.Interfaces.InterfaceGrowth.Isolation

/-! Literal fixed-block/complete-run regions in the actual finite pair
word. Their length accounting follows from list concatenation. -/

namespace PaperInterfaceGrowth

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry

def region (F : Nat → Word) (s N : Nat → Nat) (Z : Word) : List Nat → Word
  | [] => Z
  | i::is => F i ++ List.replicate (N i) (s i) ++ region F s N Z is

theorem region_length (F : Nat → Word) (s N : Nat → Nat) (Z : Word) (L : List Nat) :
    (region F s N Z L).length=Z.length+(L.map (fun i=>(F i).length)).sum+(L.map N).sum := by
  induction L with
  | nil => simp [region]
  | cons i is ih =>
      simp only [region,List.length_append,List.length_replicate,List.map_cons,List.sum_cons,ih]
      omega

/-- The marked cuts are literal prefix boundaries of this exact region. -/
def RegionAt (W R : Word) (p q : Int) : Prop :=
  ∃ B E : Word, W=B++R++E ∧ (B.length:Int)=p ∧ ((B++R).length:Int)=q

theorem region_at_length (W R : Word) (p q : Int) (h : RegionAt W R p q) :
    (R.length:Int)=q-p := by
  obtain ⟨B,E,_,hp,hq⟩:=h
  simp only [List.length_append,Int.natCast_add] at hq
  omega

theorem region_at_bounds (W R : Word) (p q : Int) (h : RegionAt W R p q) :
    0≤p ∧ p≤q ∧ q≤(W.length:Int) := by
  obtain ⟨B,E,hW,hp,hq⟩:=h
  rw [hW]
  simp only [List.length_append,Int.natCast_add] at hq ⊢
  omega

def driftSum (L : List Nat) (N N' : Nat → Nat) : Int :=
  (L.map (fun i=>(N' i:Int)-N i)).sum

theorem driftSum_eq (L : List Nat) (N N' : Nat → Nat) :
    driftSum L N N'=((L.map N').sum:Int)-((L.map N).sum:Int) := by
  induction L with
  | nil => simp [driftSum]
  | cons i is ih =>
      simp only [driftSum,List.map_cons,List.sum_cons,Int.natCast_add] at ih ⊢
      omega

theorem region_drift (F : Nat → Word) (s N N' : Nat → Nat) (Z : Word) (L : List Nat) :
    ((region F s N' Z L).length:Int)-(region F s N Z L).length=driftSum L N N' := by
  rw [region_length,region_length,driftSum_eq]
  simp only [Int.natCast_add]
  omega

theorem mapped_sum_mono (L : List Nat) (N N' : Nat → Nat)
    (h : ∀ i,i∈L → N i≤N' i) : (L.map N).sum≤(L.map N').sum := by
  induction L with
  | nil => simp
  | cons i is ih =>
      have hh:=h i (by simp)
      have ht:=ih (fun j hj=>h j (by simp [hj]))
      simp only [List.map_cons,List.sum_cons]
      omega

theorem zero_sum_nonnegative (L : List Nat) (N N' : Nat → Nat)
    (he : driftSum L N N'=0) (h : ∀ i,i∈L → N i≤N' i) :
    ∀ i,i∈L → N' i=N i := by
  rw [driftSum_eq] at he
  induction L with
  | nil => simp
  | cons i is ih =>
      have hh:=h i (by simp)
      have ht : ∀ j,j∈is → N j≤N' j:=fun j hj=>h j (by simp [hj])
      have hm:=mapped_sum_mono is N N' ht
      simp only [List.map_cons,List.sum_cons,Int.natCast_add] at he
      have hi : N' i=N i := by omega
      have hs : ((is.map N').sum:Int)-((is.map N).sum:Int)=0 := by omega
      intro j hj
      rcases List.mem_cons.mp hj with hj|hj
      · simpa only [hj] using hi
      · exact ih hs ht j hj

end PaperInterfaceGrowth

#print axioms PaperInterfaceGrowth.region_length
#print axioms PaperInterfaceGrowth.region_at_length
#print axioms PaperInterfaceGrowth.region_at_bounds
#print axioms PaperInterfaceGrowth.region_drift
#print axioms PaperInterfaceGrowth.zero_sum_nonnegative
