import HCActualDeepPeriodicTail
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- A fixed literal prefix, not merely an observer state, which
    occurs on genuine actual growth targets at unbounded widths. -/
def CofinalGrowthPrefix (p : List Nat) : Prop :=
  ∀ B, ∃ t : Nat, ∃ r : List Nat,
    B≤(actualWord t).pairs.length ∧
    (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
    (actualWord (t+1)).pairs=p++r

theorem cofinalGrowthPrefix_nil : CofinalGrowthPrefix [] := by
  intro B
  obtain ⟨t,hB,hg,_⟩ := actual_non7_growth_cofinal B
  exact ⟨t,(actualWord (t+1)).pairs,hB,hg,rfl⟩

theorem cofinalGrowthPrefix_shorten {p u : List Nat}
    (h : CofinalGrowthPrefix (p++u)) : CofinalGrowthPrefix p := by
  intro B
  obtain ⟨t,r,hB,hg,hw⟩ := h B
  exact ⟨t,u++r,hB,hg,by rw [hw,List.append_assoc]⟩

/-- Genuine finite-alphabet extension by one fixed letter, with
    cofinal width quantified after that letter is chosen. -/
theorem cofinalGrowthPrefix_extend {p : List Nat} (hp : CofinalGrowthPrefix p) :
    ∃ a : Fin 19, CofinalGrowthPrefix (p++[a.val]) := by
  let P (a : Fin 19) (B : Nat) := ∃ t : Nat, ∃ r : List Nat,
    B≤(actualWord t).pairs.length ∧
    (actualWord t).pairs.length < (actualWord (t+1)).pairs.length ∧
    (actualWord (t+1)).pairs=(p++[a.val])++r
  have hm : ∀ a l m, l≤m → P a m → P a l := by
    intro a l m hle h
    obtain ⟨t,r,hm,hg,hw⟩ := h
    exact ⟨t,r,Nat.le_trans hle hm,hg,hw⟩
  have H : ∀ B, ∃ a∈List.finRange 19, P a B := by
    intro B
    obtain ⟨t,r,ht,hg,hw⟩ := hp (max B (p.length+1))
    have hplen : p.length < (actualWord (t+1)).pairs.length := by omega
    cases r with
    | nil => simp at hw; rw [hw] at hplen; omega
    | cons a r =>
      have ha := fold_pairs_lt _ _ (actual_admissible (t+1))
      change ∀ x∈(actualWord (t+1)).pairs, x<19 at ha
      have hbound := ha a (by rw [hw]; simp)
      let i : Fin 19 := ⟨a,hbound⟩
      refine ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,t,r,?_,hg,?_⟩
      · omega
      · rw [hw]; simp [i,List.append_assoc]
  obtain ⟨a,_,ha⟩ := finite_cofinal_fiber (List.finRange 19) P hm H
  exact ⟨a,ha⟩

/-- Any fixed cofinal prefix can be extended by exactly any specified
    finite number of literal positions, preserving cofinality. -/
theorem cofinalGrowthPrefix_extend_length {p : List Nat}
    (hp : CofinalGrowthPrefix p) (k : Nat) :
    ∃ u : List Nat, u.length=k ∧ CofinalGrowthPrefix (p++u) := by
  induction k generalizing p with
  | zero => exact ⟨[],rfl,by simpa using hp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := cofinalGrowthPrefix_extend hp
    obtain ⟨u,hu,hco⟩ := ih ha
    exact ⟨a.val::u,by simp [hu],by simpa [List.append_assoc] using hco⟩

theorem cofinalGrowthPrefix_take {p : List Nat} (h : CofinalGrowthPrefix p) (k : Nat) :
    CofinalGrowthPrefix (p.take k) := by
  apply cofinalGrowthPrefix_shorten (u:=p.drop k)
  rwa [List.take_append_drop]

/-- Conditional eventual membership on the actual growth-prefix tree.
    The virtual word itself need not be any true full orbit word. -/
theorem cofinalGrowthPrefix_state_tail (M : DFA J) (D : Nat)
    (hD : ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      ActualGrowthFullStateCofinal M (M.run M.start p))
    {p : List Nat} (hp : CofinalGrowthPrefix p) (hlen : D≤p.length) :
    ActualGrowthFullStateCofinal M (M.run M.start p) := by
  obtain ⟨t,r,_,hg,hw⟩ := hp 0
  exact hD t p r hg hw hlen

/-- Pigeonhole on a fixed cofinal literal prefix. The repeated block
    and its initial prefix are themselves jointly cofinally present
    in actual growth targets, in contrast with an isolated true word. -/
theorem cofinalGrowthPrefix_periodic_block (M : DFA J) (D : Nat)
    (hD : ∀ t (p r : List Nat),
      (actualWord t).pairs.length < (actualWord (t+1)).pairs.length →
      (actualWord (t+1)).pairs=p++r → D≤p.length →
      ActualGrowthFullStateCofinal M (M.run M.start p))
    (B : Nat) : ∃ p u : List Nat,
      CofinalGrowthPrefix (p++u) ∧ B≤p.length ∧ 0<u.length ∧ u.length≤J ∧
      (∀ n k : Nat, k≤u.length →
        ActualGrowthFullStateCofinal M (M.run M.start (p++deepBlockRepeat u n++u.take k))) := by
  let d := max D B
  obtain ⟨xs,hxs0,hxs⟩ := cofinalGrowthPrefix_extend_length cofinalGrowthPrefix_nil (d+J)
  have hx : CofinalGrowthPrefix xs := by simpa using hxs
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
  have han : a+n=d+j.val := by dsimp [a,n]; omega
  have hle : a+n≤xs.length := by rw [han]; have := j.isLt; omega
  have hp : p.length=a := List.length_take_of_le (by omega)
  have hu : u.length=n := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hpu : xs.take (a+n)=p++u := List.take_add
  have hrun : M.run (M.run M.start p) u=M.run M.start p := by
    rw [←DFA.run_append,←hpu,han]
    exact hf.symm
  refine ⟨p,u,?_,?_,?_,?_,?_⟩
  · rw [←hpu]; exact cofinalGrowthPrefix_take hx _
  · rw [hp]; dsimp [a,d]; omega
  · rw [hu]; dsimp [n]; omega
  · rw [hu]; dsimp [n]; have := j.isLt; omega
  · intro m k hk
    have htake : xs.take (a+k)=p++u.take k := by
      rw [List.take_add]
      change p++(xs.drop a).take k=p++((xs.drop a).take n).take k
      rw [List.take_take,Nat.min_eq_left (hu ▸ hk)]
    have hco : CofinalGrowthPrefix (p++u.take k) := by
      rw [←htake]; exact cofinalGrowthPrefix_take hx _
    have hdepth : D≤(p++u.take k).length := by rw [List.length_append,hp]; dsimp [a,d]; omega
    have hP := cofinalGrowthPrefix_state_tail M D hD hco hdepth
    rw [DFA.run_append,DFA.run_append,deepBlockRepeat_run M _ u hrun]
    rw [DFA.run_append] at hP
    exact hP

/-- Strong exact alternative, with cofinally physical *literal* anchor
    p++u. Pumped copies are virtual and not asserted literal actual
    prefixes themselves. -/
theorem original_growth_deep_entry_or_cofinal_periodic_safe_prefixes (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    (∃ i : ActualFullEntryIndex J, (∀ B, ActualDeepGrowthEntryFiber M i B) ∧
      i.1≠M.step i.1 i.2.val) ∨
    (∀ B, ∃ p u : List Nat, CofinalGrowthPrefix (p++u) ∧ B≤p.length ∧
      0<u.length ∧ u.length≤J ∧
      (∀ n k : Nat, k≤u.length →
        ¬LiteralBadPath ⟨p++deepBlockRepeat u n++u.take k,none⟩)) := by
  rcases actual_growth_deep_entry_or_tail M with h|⟨D,hD⟩
  · exact Or.inl h
  · right
    intro B
    obtain ⟨p,u,hco,hB,hpos,hJ,hprefix⟩ := cofinalGrowthPrefix_periodic_block M D hD B
    refine ⟨p,u,hco,hB,hpos,hJ,?_⟩
    intro n k hk hbad
    exact literalBadPath_rejected M hc hsafe hs hbad
      (actualGrowthFullStateCofinal_accepts_none M hc hs (hprefix n k hk))

#print axioms CofinalGrowthPrefix
#print axioms cofinalGrowthPrefix_nil
#print axioms cofinalGrowthPrefix_shorten
#print axioms cofinalGrowthPrefix_extend
#print axioms cofinalGrowthPrefix_extend_length
#print axioms cofinalGrowthPrefix_take
#print axioms cofinalGrowthPrefix_state_tail
#print axioms cofinalGrowthPrefix_periodic_block
#print axioms original_growth_deep_entry_or_cofinal_periodic_safe_prefixes
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
