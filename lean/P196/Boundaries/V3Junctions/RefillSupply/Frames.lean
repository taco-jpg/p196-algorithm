import P196.Boundaries.V3Junctions.RefillCompatibility.PostRefill

/-! Exact normalization interface needed to compare moving neutral/cap
boundaries. This reuses the published all-length neutral normalization;
it asserts no source return, accepted edge, or new gauge mechanism. -/
namespace V3RefillSupply.Frames
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3SourceConnection.Regroup
open V3RefillCompatibility.PostRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem same_prefix_shift (q b : Nat) (D : List Nat) :
    b::(List.replicate q b++D)=List.replicate q b++(b::D) := by
  calc
    b::(List.replicate q b++D)=List.replicate (q+1) b++D := by
      simp [List.replicate_succ]
    _=(List.replicate q b++[b])++D := by rw [List.replicate_succ']
    _=List.replicate q b++(b::D) := by simp only [List.append_assoc,List.singleton_append]

/-- Moving an existing leading neutral run between the cap and channel
does not change either actual cap carry or the original RIGHT port. The
whole cap update retains the same leading run, in both parity phases. -/
theorem leading_neutral_transport (t q : Nat) (R : List Nat)
    (hR : ∀ v ∈ R, v≤18) (hne : R≠[]) :
    highCarry t (List.replicate q 9++R)=highCarry t R ∧
    capIn t (List.replicate q 9++R)=capIn t R ∧
    capNext t (List.replicate q 9++R)=List.replicate q 9++capNext t R ∧
    capPort t (List.replicate q 9++R)=capPort t R := by
  let d := highCarry t R
  let e := capIn t R
  obtain ⟨hd,he,hop⟩ := actual_opposed_inlet t R hR
  change d≤1 at hd
  change e≤1 at he
  change e+d=1 at hop
  have hnL : norm 10 (List.replicate q 9) e=(List.replicate q (9*(1-e)),e) :=
    norm_replicate_neutral 10 (by decide) q e he
  have hnH : norm 10 (List.replicate q 9) d=(List.replicate q (9*(1-d)),d) :=
    norm_replicate_neutral 10 (by decide) q d hd
  have hRcarry : (norm 10 R.reverse (rightCarry t)).2=d := rfl
  have hlow : norm 10 (List.replicate q 9++R) e=
      (List.replicate q (9*(1-e))++(norm 10 R e).1,(norm 10 R e).2) := by
    simp only [norm_append,hnL]
  have hhigh : norm 10 (List.replicate q 9++R).reverse (rightCarry t)=
      ((norm 10 R.reverse (rightCarry t)).1++List.replicate q (9*(1-d)),d) := by
    simp only [List.reverse_append,List.reverse_replicate,norm_append,hRcarry,hnH]
  have hc : highCarry t (List.replicate q 9++R)=d := by
    simpa only [highCarry] using congrArg Prod.snd hhigh
  have hi : capIn t (List.replicate q 9++R)=e := by
    simp only [capIn,hc,e,d]
  have hsum : 9*(1-e)+9*(1-d)=9 := by omega
  refine ⟨hc,hi,?_,?_⟩
  · by_cases ho : t%2=1
    · simp only [capNext,ho,if_pos rfl,capOdd,hi,←show capIn t R=e from rfl]
      rw [hlow,hhigh]
      simp only [List.reverse_append,List.reverse_replicate]
      rw [List.zipWith_append (by simp),List.zipWith_replicate,Nat.min_self,hsum]
      rfl
    · have hev : t%2=0 := by omega
      rw [V3RefillSources.even_cap_whole t _ hev,V3RefillSources.even_cap_whole t R hev]
      rw [hc,hi,hlow,hhigh]
      simp only [List.reverse_append,List.reverse_replicate]
      rw [same_prefix_shift,List.zipWith_append (by simp),List.zipWith_replicate,Nat.min_self,hsum]
  · by_cases ho : t%2=1
    · simp only [capPort,ho,if_pos rfl,hi,hlow]
      rfl
    · cases hr : R.reverse with
      | nil =>
        have hz : R=[] := by simpa using congrArg List.reverse hr
        exact False.elim (hne hz)
      | cons x S =>
        simp only [capPort,ho,if_neg ho,List.reverse_append,List.reverse_replicate,
          hr,List.cons_append,List.reverse_append,List.reverse_reverse,hi,norm_append,hnL]
        rfl

#print axioms leading_neutral_transport
end V3RefillSupply.Frames
