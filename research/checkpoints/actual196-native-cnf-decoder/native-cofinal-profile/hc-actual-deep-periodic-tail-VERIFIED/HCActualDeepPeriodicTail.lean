import HCActualDeepEntry
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact literal block powers, not actions on abstract HC profiles. -/
def deepBlockRepeat (u : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => u++deepBlockRepeat u n

theorem deepBlockRepeat_run (M : DFA J) (s : Fin J) (u : List Nat)
    (h : M.run s u=s) (n : Nat) : M.run s (deepBlockRepeat u n)=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [deepBlockRepeat,DFA.run_append,h,ih]

/-- Pigeonhole on a genuine deep literal prefix segment. The source,
    endpoint and every intermediate literal prefix of the resulting
    cycle lie in the cofinal growth-full state class, conditional only
    on the second branch of the previous exact dichotomy. -/
theorem actual_growth_tail_periodic_block (M : DFA J) (D : Nat)
    (hD : ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      ActualGrowthFullStateCofinal M (M.run M.start p))
    (B : Nat) : ∃ t : Nat, ∃ p u r : List Nat,
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
      (actualWord (t+1)).pairs=p++u++r ∧ B≤p.length ∧
      0<u.length ∧ u.length≤J ∧
      M.run (M.run M.start p) u=M.run M.start p ∧
      (∀ k, k≤u.length → ActualGrowthFullStateCofinal M (M.run M.start (p++u.take k))) := by
  let d := max D B
  obtain ⟨t,ht,hg,_⟩ := actual_non7_growth_cofinal (d+J)
  let xs := (actualWord (t+1)).pairs
  have hxs : d+J≤xs.length := by dsimp [xs]; omega
  let f : Fin (J+1) → Fin J := fun i => M.run M.start (xs.take (d+i.val))
  have hne : ¬∀ i j, f i=f j → i=j := by
    intro hi
    have hello := fin_injective_le (J+1) J f hi
    omega
  have he : ∃ i j : Fin (J+1), i.val<j.val ∧ f i=f j := by
    apply Classical.byContradiction
    intro hn
    apply hne
    intro i j hij
    apply Fin.ext
    by_cases hl : i.val<j.val
    · exact False.elim (hn ⟨i,j,hl,hij⟩)
    · by_cases hr : j.val<i.val
      · exact False.elim (hn ⟨j,i,hr,hij.symm⟩)
      · omega
  obtain ⟨i,j,hij,hf⟩ := he
  let a := d+i.val
  let n := j.val-i.val
  let p := xs.take a
  let u := (xs.drop a).take n
  let r := xs.drop (a+n)
  have han : a+n=d+j.val := by dsimp [a,n]; omega
  have hle : a+n≤xs.length := by rw [han]; have := j.isLt; omega
  have hp : p.length=a := List.length_take_of_le (by omega)
  have hu : u.length=n := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hpu : xs.take (a+n)=p++u := List.take_add
  have hword : xs=p++u++r := by
    rw [←hpu]
    exact (List.take_append_drop _ _).symm
  have hrun : M.run (M.run M.start p) u=M.run M.start p := by
    rw [←DFA.run_append,←hpu,han]
    exact hf.symm
  refine ⟨t,p,u,r,hg,hword,?_,?_,?_,hrun,?_⟩
  · rw [hp]; dsimp [a,d]; omega
  · rw [hu]; dsimp [n]; omega
  · rw [hu]; dsimp [n]; have := j.isLt; omega
  · intro k hk
    have htake : xs.take (a+k)=p++u.take k := by
      rw [List.take_add]
      change p++(xs.drop a).take k=p++((xs.drop a).take n).take k
      rw [List.take_take,Nat.min_eq_left (hu ▸ hk)]
    refine hD t (p++u.take k) (xs.drop (a+k)) hg ?_ ?_
    · change xs=(p++u.take k)++xs.drop (a+k)
      rw [←htake]; exact (List.take_append_drop _ _).symm
    · rw [List.length_append,hp]; dsimp [a,d]; omega

/-- Every sufficiently deep prefix accepted branch supplies a
    virtual ultimately periodic literal stream whose every truncation
    at or after the chosen prefix has the cofinal growth-full state
    property. All p,u themselves are from one actual growth target. -/
theorem actual_growth_tail_periodic_prefixes (M : DFA J) (D : Nat)
    (hD : ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      ActualGrowthFullStateCofinal M (M.run M.start p))
    (B : Nat) : ∃ t : Nat, ∃ p u r : List Nat,
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
      (actualWord (t+1)).pairs=p++u++r ∧ B≤p.length ∧
      0<u.length ∧ u.length≤J ∧
      (∀ n k : Nat, k≤u.length →
        ActualGrowthFullStateCofinal M (M.run M.start (p++deepBlockRepeat u n++u.take k))) := by
  obtain ⟨t,p,u,r,hg,hw,hB,hpos,hJ,hloop,hprefix⟩ := actual_growth_tail_periodic_block M D hD B
  refine ⟨t,p,u,r,hg,hw,hB,hpos,hJ,?_⟩
  intro n k hk
  rw [DFA.run_append,DFA.run_append,deepBlockRepeat_run M _ u hloop]
  have h := hprefix k hk
  rw [DFA.run_append] at h
  exact h

/-- Original Closed/Safe/seed consequence: either the true deep entry
    exists, or a repeated nonempty literal block from arbitrarily
    deep actual growth-target prefixes yields an entire family of
    absent-center words immune to every finite original bad path.
    This is virtual periodic continuation, not actual time recurrence. -/
theorem original_growth_deep_entry_or_periodic_safe_prefixes (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    (∃ i : ActualFullEntryIndex J, (∀ B, ActualDeepGrowthEntryFiber M i B) ∧
      i.1≠M.step i.1 i.2.val) ∨
    (∀ B, ∃ t : Nat, ∃ p u r : List Nat,
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
      (actualWord (t+1)).pairs=p++u++r ∧ B≤p.length ∧
      0<u.length ∧ u.length≤J ∧
      (∀ n k : Nat, k≤u.length →
        ¬LiteralBadPath ⟨p++deepBlockRepeat u n++u.take k,none⟩)) := by
  rcases actual_growth_deep_entry_or_tail M with h|⟨D,hD⟩
  · exact Or.inl h
  · right
    intro B
    obtain ⟨t,p,u,r,hg,hw,hB,hpos,hJ,hprefix⟩ := actual_growth_tail_periodic_prefixes M D hD B
    refine ⟨t,p,u,r,hg,hw,hB,hpos,hJ,?_⟩
    intro n k hk hbad
    exact literalBadPath_rejected M hc hsafe hs hbad
      (actualGrowthFullStateCofinal_accepts_none M hc hs (hprefix n k hk))

#print axioms deepBlockRepeat
#print axioms deepBlockRepeat_run
#print axioms actual_growth_tail_periodic_block
#print axioms actual_growth_tail_periodic_prefixes
#print axioms original_growth_deep_entry_or_periodic_safe_prefixes
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
