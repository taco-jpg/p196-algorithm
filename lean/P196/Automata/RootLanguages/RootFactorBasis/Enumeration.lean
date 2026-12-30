import P196.Automata.RootLanguages.RootFactorBasis.Graph

/-! The finite path enumeration is complete without a word-length
cutoff: the graph rank proves that eleven remaining bits suffice. -/

namespace PaperRootFactorBasis

def branchWords (f : Nat→List (List Bool)) (i : Nat) (b : Bool) : List (List Bool) :=
  (if kills b i then [[b]] else []) ++
  (if next b i<42 then (f (next b i)).map (fun w=>b::w) else [])

def killWords : Nat→Nat→List (List Bool)
  | 0,_ => []
  | n+1,i => if rank i=0 then [] else
      branchWords (killWords n) i false ++ branchWords (killWords n) i true

theorem mem_branch (f : Nat→List (List Bool)) (i : Nat) (b : Bool) (w : List Bool) :
    w∈branchWords f i b ↔ (kills b i=true ∧ w=[b]) ∨
      (next b i<42 ∧ ∃ v,v∈f (next b i) ∧ w=b::v) := by
  by_cases hk : kills b i=true <;> by_cases hn : next b i<42 <;>
    simp [branchWords,hk,hn,eq_comm]

theorem branch_member (n i : Nat) (b : Bool) (w : List Bool) (hr : 0<rank i)
    (h : w∈branchWords (killWords n) i b) : w∈killWords (n+1) i := by
  have hz : rank i≠0 := by omega
  cases b
  · simp only [killWords,if_neg hz,List.mem_append]
    exact Or.inl h
  · simp only [killWords,if_neg hz,List.mem_append]
    exact Or.inr h

theorem killWords_sound (n i : Nat) (w : List Bool) (h : w∈killWords n i) : KillPath i w := by
  induction n generalizing i w with
  | zero => simp [killWords] at h
  | succ n ih =>
    unfold killWords at h
    split at h
    · simp at h
    · obtain h|h:=List.mem_append.mp h
      · obtain ⟨hk,rfl⟩|⟨hn,v,hv,rfl⟩:=(mem_branch _ _ _ _).mp h
        · exact KillPath.stop i false hk
        · exact KillPath.more i false v hn (ih _ _ hv)
      · obtain ⟨hk,rfl⟩|⟨hn,v,hv,rfl⟩:=(mem_branch _ _ _ _).mp h
        · exact KillPath.stop i true hk
        · exact KillPath.more i true v hn (ih _ _ hv)

theorem KillPath.mem_killWords {i : Nat} {w : List Bool} (h : KillPath i w) (hi : i<42)
    (n : Nat) (hn : w.length≤n) : w∈killWords n i := by
  induction h generalizing n with
  | stop i b hk =>
    cases n with
    | zero => simp at hn
    | succ n =>
      apply branch_member n i b [b] ((rank_certificate i hi).2.1 b hk)
      exact (mem_branch _ _ _ _).mpr (Or.inl ⟨hk,rfl⟩)
  | more i b w hj h ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hr := (h.rank_bound hj).2
      have hd := (rank_certificate i hi).2.2 b hj hr
      apply branch_member n i b (b::w) (by omega)
      apply (mem_branch _ _ _ _).mpr
      exact Or.inr ⟨hj,w,ih hj n (by simpa using hn),rfl⟩

theorem all_killing_paths (i : Nat) (w : List Bool) (hi : i<42) :
    KillPath i w ↔ w∈killWords 11 i := by
  constructor
  · intro h
    exact h.mem_killWords hi 11 (Nat.le_trans (h.rank_bound hi).1 (rank_certificate i hi).1)
  · exact killWords_sound 11 i w

def discovered : List (List Bool) :=
  (killWords 11 (start false)).map (fun w=>false::w) ++
  (killWords 11 (start true)).map (fun w=>true::w)

def basis : List (List Bool) :=
  [[true,true,false,true],
   [true,true,true,true],
   [true,true,false,false,true],
   [true,false,false,false,false,false],
   [true,false,false,false,false,true,false,false],
   [true,false,false,false,false,true,true,false],
   [true,true,false,false,false,true,true,true],
   [true,false,false,false,false,true,false,true,false,false],
   [true,false,false,false,false,true,false,true,true,false],
   [true,true,false,false,false,true,false,true,true,true],
   [true,true,false,false,false,true,false,true,false,true,false],
   [true,false,false,false,false,true,false,true,false,true,true,false],
   [true,true,false,false,false,true,false,true,false,true,true,true]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem exact_enumeration : discovered.Perm basis := by decide +kernel

theorem basis_cardinality : basis.length=13 ∧ basis.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem basis_minimal_ends : ∀ w∈basis,MinimalEnds w := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem core_enumeration : ∀ i,i<42 → (killWords 11 i≠[] ↔ 0<rank i) := by decide +kernel

theorem surviving_core_exact (i : Nat) (hi : i<42) :
    i∈coreIds ↔ ∃ w,KillPath i w := by
  simp only [coreIds,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,hr⟩
    have hn := (core_enumeration i hi).mpr hr
    cases he : killWords 11 i with
    | nil => contradiction
    | cons w ws => exact ⟨w,killWords_sound 11 i w (by rw [he]; simp)⟩
  · rintro ⟨w,hw⟩
    exact ⟨hi,(hw.rank_bound hi).2⟩

theorem discovered_iff (b : Bool) (w : List Bool) :
    b::w∈discovered ↔ KillPath (start b) w := by
  rw [all_killing_paths _ _ (initial_certificate b).1]
  cases b <;> simp [discovered]

end PaperRootFactorBasis
