import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.X07AdaptiveZeros.RankRefinement

/-!
Soundness of the complete coupled-rank predicates.  The finite certificates
remain explicit hypotheses.  No SCC decomposition, supplied graph edge list,
or computational rank report is assumed correct.

In particular, a crossing edge uses the checked local cap of its destination.
Both actual inlet bits are retained, and the successor bounds are proved before
the global certificate interface is instantiated at that destination.
-/
namespace X07AdaptiveZeros.CoupledRank
open FrontFourCycle

/-- Complete finite-domain base certificate interface. -/
def BaseChecks : Prop :=
  ∀ a p f t : Nat, 0<a → a≤18 → p≤18 → f≤18 → t≤18 → BaseAt a p f t

/-- The member index is zero based; the packed rank index is one based. -/
def LocalChecks : Prop :=
  ∀ i b v : Nat, i<1761 → b≤18 → v≤18 → LocalAt i b v

private theorem mem_bits (n : Nat) (hn : n≤1) : n∈[0,1] := by
  have h : n=0 ∨ n=1 := by omega
  rcases h with rfl | rfl <;> decide

/-- The retained second outer column determines the old model's inlet. -/
theorem outer_two_first_projection (a b d : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤1) :
    (outerTwoNext a b d).1=frontPairOuterNext a ((b+d)/10) := by
  unfold outerTwoNext frontPairOuterNext frontPairOuterCarry outerTwoCarry
  by_cases hg : (a+(b+d)/10)/10=0
  · have hsum : a+(b+d)/10<10 := by omega
    have hasmall : a<10 := by omega
    simp only [hg,ite_true,Nat.mod_eq_of_lt hasmall,Nat.mod_eq_of_lt hsum]
    omega
  · simp only [hg,ite_false]

/-- Project the actual two-outer/four-front update to the old triple model. -/
theorem coupled_projection (a p f t b v d u : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤1) :
    let g := outerTwoCarry a b d
    let z := outerTwoNext a b d
    let w := frontFourStep g p f t v u
    tripleNext a p f t ((b+d)/10) ((v+u)/10)=
      (z.1,w.1,w.2.1,w.2.2.1) := by
  let g := outerTwoCarry a b d
  let z := outerTwoNext a b d
  let w := frontFourStep g p f t v u
  change tripleNext a p f t ((b+d)/10) ((v+u)/10)=
    (z.1,w.1,w.2.1,w.2.2.1)
  have ho := outer_two_first_projection a b d ha hb hd
  have hf := front_four_projection g p f t v u
  unfold tripleNext
  apply Prod.ext
  · exact ho.symm
  · apply Prod.ext
    · exact (congrArg (fun x : Nat×Nat×Nat => x.1) hf).symm
    · apply Prod.ext
      · exact (congrArg (fun x : Nat×Nat×Nat => x.2.1) hf).symm
      · exact (congrArg (fun x : Nat×Nat×Nat => x.2.2) hf).symm

private theorem outer_two_second_bounded (a b d : Nat) :
    (outerTwoNext a b d).2≤18 := by
  by_cases hg : outerTwoCarry a b d=0
  · simp only [outerTwoNext,hg,ite_true]
    omega
  · simp only [outerTwoNext,hg,ite_false]
    omega

/-- Every coefficient needed by the destination checks remains in range. -/
theorem coupled_successor_bounded (a p f t b v d u : Nat)
    (ha : 0<a) (ha18 : a≤18) (hp : p≤18) (hf : f≤18)
    (ht : t≤18) (hb : b≤18) (hv : v≤18) (hd : d≤1) (hu : u≤1) :
    let g := outerTwoCarry a b d
    let z := outerTwoNext a b d
    let w := frontFourStep g p f t v u
    g≤1 ∧ 0<z.1 ∧ z.1≤18 ∧ w.1≤18 ∧ w.2.1≤18 ∧
      w.2.2.1≤18 ∧ z.2≤18 ∧ w.2.2.2≤18 := by
  let g := outerTwoCarry a b d
  let z := outerTwoNext a b d
  let w := frontFourStep g p f t v u
  change g≤1 ∧ 0<z.1 ∧ z.1≤18 ∧ w.1≤18 ∧ w.2.1≤18 ∧
    w.2.2.1≤18 ∧ z.2≤18 ∧ w.2.2.2≤18
  have hD : (b+d)/10≤1 := by omega
  have hU : (v+u)/10≤1 := by omega
  have hfront : (t+(v+u)/10)/10≤1 := by omega
  have ho := front_pair_outer_bounded a ((b+d)/10) ha ha18 hD
  have hg : g≤1 := ho.1
  have hz : 0<z.1 ∧ z.1≤18 := by
    change 0<(outerTwoNext a b d).1 ∧ (outerTwoNext a b d).1≤18
    rw [outer_two_first_projection a b d ha18 hb hd]
    exact ho.2
  have hpair := front_pair_bounded g p f ((t+(v+u)/10)/10) hg hp hf hfront
  refine ⟨hg,hz.1,hz.2,?_,?_,?_,?_,?_⟩
  · exact hpair.1
  · exact hpair.2
  · exact front_third_bounded g p f t ((v+u)/10)
  · exact outer_two_second_bounded a b d
  · exact front_fourth_bounded g p f t v u

/-- BaseAt bounds the positive lookup index; LocalAt supplies its local cap.
The zero index uses the explicit zero local rank. -/
theorem local_rank_cap_of_checks (a p f t b v : Nat)
    (hbase : BaseAt a p f t)
    (hlocal : ∀ i : Nat, i<1761 → LocalAt i b v) :
    localRank (rankIndex a p f t) b v≤rankCap (rankIndex a p f t) := by
  let i := rankIndex a p f t
  change localRank i b v≤rankCap i
  by_cases hi : i=0
  · simpa only [hi,local_rank_zero] using (Nat.zero_le (rankCap 0))
  · have hmember : i=0 ∨ (i≤1761 ∧ memberState (i-1)=(a,p,f,t)) :=
      hbase.2.1
    have himax : i≤1761 := (hmember.resolve_left hi).1
    have hi1 : i-1+1=i := by omega
    have hcap := (hlocal (i-1) (by omega)).1
    simpa only [hi1] using hcap

/-- A pointwise base check and its local checks give the advertised bound. -/
theorem global_rank_bound_of_checks (a p f t b v : Nat)
    (hbase : BaseAt a p f t)
    (hlocal : ∀ i : Nat, i<1761 → LocalAt i b v) :
    globalRank a p f t b v≤121 := by
  have hcap := local_rank_cap_of_checks a p f t b v hbase hlocal
  exact Nat.le_trans (Nat.add_le_add_left hcap (rankBase a p f t)) hbase.1

/-- Pointwise strict decrease keeps both destination checks explicit.
The destination's entire local cap is paid on the inequality branch of BaseAt. -/
theorem global_rank_strict_of_checks (a p f t b v d u : Nat)
    (ha18 : a≤18) (hb : b≤18) (hv : v≤18) (hd : d≤1) (hu : u≤1)
    (hbase : BaseAt a p f t)
    (hnextBase :
      let g := outerTwoCarry a b d
      let z := outerTwoNext a b d
      let w := frontFourStep g p f t v u
      BaseAt z.1 w.1 w.2.1 w.2.2.1)
    (hlocal : ∀ i : Nat, i<1761 → LocalAt i b v)
    (hnextLocal :
      let g := outerTwoCarry a b d
      let z := outerTwoNext a b d
      let w := frontFourStep g p f t v u
      ∀ i : Nat, i<1761 → LocalAt i z.2 w.2.2.2)
    (htight : OldTight a p f t ((b+d)/10) ((v+u)/10)) :
    let g := outerTwoCarry a b d
    let z := outerTwoNext a b d
    let w := frontFourStep g p f t v u
    globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2<globalRank a p f t b v := by
  let g := outerTwoCarry a b d
  let z := outerTwoNext a b d
  let w := frontFourStep g p f t v u
  let i := rankIndex a p f t
  let j := rankIndex z.1 w.1 w.2.1 w.2.2.1
  change BaseAt z.1 w.1 w.2.1 w.2.2.1 at hnextBase
  change (∀ k : Nat, k<1761 → LocalAt k z.2 w.2.2.2) at hnextLocal
  change globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2<globalRank a p f t b v
  have hD : (b+d)/10≤1 := by omega
  have hU : (v+u)/10≤1 := by omega
  have hprojection := coupled_projection a p f t b v d u ha18 hb hd
  have hbranches := hbase.2.2 ((b+d)/10) (mem_bits _ hD)
    ((v+u)/10) (mem_bits _ hU) htight
  rw [hprojection] at hbranches
  change (0<i ∧ rankGroup i=rankGroup j ∧
      rankBase z.1 w.1 w.2.1 w.2.2.1=rankBase a p f t) ∨
    rankBase z.1 w.1 w.2.1 w.2.2.1+rankCap j<rankBase a p f t at hbranches
  have hnextCap := local_rank_cap_of_checks z.1 w.1 w.2.1 w.2.2.1
    z.2 w.2.2.2 hnextBase hnextLocal
  change localRank j z.2 w.2.2.2≤rankCap j at hnextCap
  have hstep :
      (rankBase a p f t=rankBase z.1 w.1 w.2.1 w.2.2.1 ∧
        localRank j z.2 w.2.2.2<localRank i b v) ∨
      rankBase z.1 w.1 w.2.1 w.2.2.1+rankCap j<rankBase a p f t := by
    rcases hbranches with ⟨hi,hgroup,hbaseEq⟩ | hcross
    · have hmember : i=0 ∨ (i≤1761 ∧ memberState (i-1)=(a,p,f,t)) :=
        hbase.2.1
      have hm : i≤1761 ∧ memberState (i-1)=(a,p,f,t) :=
        hmember.resolve_left (by omega)
      have hi1 : i-1+1=i := by omega
      have hinside := (hlocal (i-1) (by omega)).2
        d (mem_bits _ hd) u (mem_bits _ hu)
      rw [hm.2,hi1] at hinside
      have hdrop : localRank j z.2 w.2.2.2<localRank i b v :=
        hinside htight hgroup
      exact Or.inl ⟨hbaseEq.symm,hdrop⟩
    · exact Or.inr hcross
  have hr := RankRefinement.component_rank_strict
    (fun x : Nat×Nat => x.1) (fun n : Nat => n)
    (fun _ : Nat => rankCap j) (fun x : Nat×Nat => x.2)
    (rankBase a p f t,localRank i b v)
    (rankBase z.1 w.1 w.2.1 w.2.2.1,localRank j z.2 w.2.2.2)
    hnextCap hstep
  exact hr

/-- Global bound obtained from the complete finite certificate interfaces. -/
theorem global_rank_bound (hbase : BaseChecks) (hlocal : LocalChecks)
    (a p f t b v : Nat) (ha : 0<a) (ha18 : a≤18)
    (hp : p≤18) (hf : f≤18) (ht : t≤18) (hb : b≤18) (hv : v≤18) :
    globalRank a p f t b v≤121 := by
  exact global_rank_bound_of_checks a p f t b v
    (hbase a p f t ha ha18 hp hf ht)
    (fun i hi => hlocal i b v hi hb hv)

/-- Complete tight-edge rank decrease on the valid coupled domain.
Successor bounds justify every destination base and local certificate use. -/
theorem global_rank_strict (hbase : BaseChecks) (hlocal : LocalChecks)
    (a p f t b v d u : Nat) (ha : 0<a) (ha18 : a≤18)
    (hp : p≤18) (hf : f≤18) (ht : t≤18) (hb : b≤18) (hv : v≤18)
    (hd : d≤1) (hu : u≤1)
    (htight : OldTight a p f t ((b+d)/10) ((v+u)/10)) :
    let g := outerTwoCarry a b d
    let z := outerTwoNext a b d
    let w := frontFourStep g p f t v u
    globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2<globalRank a p f t b v := by
  let g := outerTwoCarry a b d
  let z := outerTwoNext a b d
  let w := frontFourStep g p f t v u
  change globalRank z.1 w.1 w.2.1 w.2.2.1 z.2 w.2.2.2<globalRank a p f t b v
  have hnext := coupled_successor_bounded a p f t b v d u
    ha ha18 hp hf ht hb hv hd hu
  change g≤1 ∧ 0<z.1 ∧ z.1≤18 ∧ w.1≤18 ∧ w.2.1≤18 ∧
    w.2.2.1≤18 ∧ z.2≤18 ∧ w.2.2.2≤18 at hnext
  obtain ⟨hg,haNext,ha18Next,hpNext,hfNext,htNext,hbNext,hvNext⟩ := hnext
  have hsourceBase := hbase a p f t ha ha18 hp hf ht
  have htargetBase := hbase z.1 w.1 w.2.1 w.2.2.1
    haNext ha18Next hpNext hfNext htNext
  have hsourceLocal : ∀ i : Nat, i<1761 → LocalAt i b v :=
    fun i hi => hlocal i b v hi hb hv
  have htargetLocal : ∀ i : Nat, i<1761 → LocalAt i z.2 w.2.2.2 :=
    fun i hi => hlocal i z.2 w.2.2.2 hi hbNext hvNext
  exact global_rank_strict_of_checks a p f t b v d u ha18 hb hv hd hu
    hsourceBase htargetBase hsourceLocal htargetLocal htight

#print axioms outer_two_first_projection
#print axioms coupled_projection
#print axioms coupled_successor_bounded
#print axioms local_rank_cap_of_checks
#print axioms global_rank_bound_of_checks
#print axioms global_rank_strict_of_checks
#print axioms global_rank_bound
#print axioms global_rank_strict
end X07AdaptiveZeros.CoupledRank
