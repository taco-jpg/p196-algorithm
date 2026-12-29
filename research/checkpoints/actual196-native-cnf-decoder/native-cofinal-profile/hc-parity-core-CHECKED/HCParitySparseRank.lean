import HCResidueGapExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
variable {K N : Nat}

/-- Forty-five proposed rank raises; the existing center-projected rank
    is unchanged. This table is not a certificate by itself. -/
def hcParityOverrides : List (Nat × Nat × Nat × Nat) := [
(15,0,0,5),
(17,0,0,9),
(17,3,0,5),
(17,4,0,6),
(17,5,0,6),
(17,7,0,6),
(17,8,0,6),
(17,9,0,5),
(17,10,0,6),
(18,0,0,7),
(108,5,0,6),
(108,9,0,6),
(108,10,0,6),
(111,0,1,7),
(111,3,1,6),
(111,4,1,6),
(111,5,1,6),
(111,8,1,6),
(111,9,1,6),
(111,10,1,6),
(117,5,0,6),
(117,9,0,6),
(117,10,0,6),
(120,0,1,7),
(120,3,1,6),
(120,4,1,6),
(120,5,1,6),
(120,8,1,6),
(120,9,1,6),
(120,10,1,6),
(141,8,0,6),
(182,5,1,6),
(182,10,1,5),
(191,5,1,6),
(191,10,1,5),
(417,0,0,5),
(477,0,0,9),
(477,3,0,5),
(477,4,0,6),
(477,5,0,6),
(477,7,0,6),
(477,8,0,6),
(477,9,0,5),
(477,10,0,6),
(499,0,0,7)
]
def hcParityOverride (i z r : Nat) : Nat :=
  ((hcParityOverrides.find? (fun a => a.1==i && a.2.1==z && a.2.2.1==r)).map
    (fun a => a.2.2.2)).getD 0
def hcRankHP (x : FinalCell (223*29)) (r : Fin 2) : Nat :=
  let (a,b) := unpack fullHead29.positive x.1
  max (hcRankH x) (hcParityOverride (fullRankIndex a b) x.2.val r.val)
def hcMinRankP (x : FinalCell HCStates) (r : Fin 2) : Nat :=
  min (hcRankHP (cellProject hcProjH x) r) (hcRankC (cellProject hcProjC x))

theorem hc_parity_override_count : hcParityOverrides.length=45 := by decide +kernel
theorem hc_rankH_raise (x : FinalCell (223*29)) (r : Fin 2) : hcRankH x≤hcRankHP x r := Nat.le_max_left _ _
theorem hc_old_min_le_parity (x : FinalCell HCStates) (r : Fin 2) : hcMinRank x≤hcMinRankP x r := by
  unfold hcMinRank hcMinRankP
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (hc_rankH_raise _ _),Nat.min_le_right _ _⟩
theorem hc_parity_min_leH (x : FinalCell HCStates) (r : Fin 2) :
    hcMinRankP x r≤hcRankHP (cellProject hcProjH x) r := Nat.min_le_left _ _
theorem hc_parity_min_leC (x : FinalCell HCStates) (r : Fin 2) :
    hcMinRankP x r≤hcRankC (cellProject hcProjC x) := Nat.min_le_right _ _

/-- The positive witness needs only all sufficiently long lengths of the
    designated parity; it need not revisit every exact finite profile
    or every residue class in a large product. -/
def MixedParityDense (R : DFA K) (S : DFA N) (a : MixedNode K N) (r : Fin 2) : Prop :=
  ∃ B, ∀ n, B≤n → n%2=r.val → ∃ xs ys, xs.length=n ∧ MixedTrace R S a xs ys

theorem mixed_two_cycle_dense (R : DFA K) (S : DFA N) (a b : MixedNode K N)
    (xs ys : List Nat) (r : Fin 2) (hp : xs.length%2=r.val)
    (ht : MixedTrace R S a xs ys) (q o q' o' : Nat)
    (he : MixedArc R S a b q o) (he' : MixedArc R S b a q' o') :
    MixedParityDense R S a r := by
  refine ⟨xs.length,?_⟩
  have H : ∀ k, ∃ us vs, us.length=xs.length+2*k ∧ MixedTrace R S a us vs := by
    intro k
    induction k with
    | zero => exact ⟨xs,ys,by simp,ht⟩
    | succ k ih =>
      obtain ⟨us,vs,hl,htr⟩ := ih
      have h1 := mixed_trace_more R S htr he
      have h2 := mixed_trace_more R S h1 he'
      exact ⟨(us++[q])++[q'],(vs++[o])++[o'],by simp [hl]; omega,h2⟩
  intro n hn hr
  obtain ⟨us,vs,hln,htr⟩ := H ((n-xs.length)/2)
  exact ⟨us,vs,by omega,htr⟩

theorem mixed_dense_more (R : DFA K) (S : DFA N) (a b : MixedNode K N)
    (r : Fin 2) (q o : Nat) (he : MixedArc R S a b q o)
    (h : MixedParityDense R S a r) : MixedParityDense R S b (gapFlip r) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+1,?_⟩
  intro n hn hr
  have hp : (n-1)%2=r.val := by rw [gap_flip_val] at hr; have := r.isLt; omega
  obtain ⟨xs,ys,hl,ht⟩ := hB (n-1) (by omega) hp
  exact ⟨xs++[q],ys++[o],by simp [hl]; omega,mixed_trace_more R S ht he⟩

/-- A genuine physical mixed exit at every sufficiently long source
    length of the given parity; the exact original terminal row may add
    its terminal extra and uses its original literal center. -/
def MixedParityLengthExit (R : DFA K) (S : DFA N) (x : FinalCell K) (y : FinalCell N) (r : Fin 2) : Prop :=
  ∃ B, ∀ n, B≤n → n%2=r.val →
    ∃ u v : Word, Link u v ∧ u.pairs.length=n ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    S.run S.start v.pairs=y.1 ∧ v.center=slotCenter y.2.val

theorem mixed_dense_terminal (R : DFA K) (S : DFA N) (a : MixedNode K N)
    (r : Fin 2) (h : MixedParityDense R S a r) (z : Fin 11) (row : FinishRow)
    (hr : row∈finishRows a.1.val z.val) (hs : row.slot<11) :
    MixedParityLengthExit R S (a.2.1,z) (S.run a.2.2 row.extra.toList,⟨row.slot,hs⟩) r := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro n hn hp
  obtain ⟨xs,ys,hln,htr⟩ := hB n hn hp
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ := native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt row hr
  let u : Word := ⟨xs,slotCenter z.val⟩
  let v : Word := ⟨ys++row.extra.toList,slotCenter row.slot⟩
  obtain ⟨g,hg,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter z.val) ht)
  have hwalk : Walk (initial g) u v := by
    dsimp [u,v]
    simpa only [List.append_nil,hExtra,hCenter] using hw
  refine ⟨u,v,(link_iff _ _).2 ⟨g,hg,hwalk⟩,hln,htr.2.1,rfl,?_,rfl⟩
  change S.run S.start (ys++row.extra.toList)=_
  rw [DFA.run_append,htr.2.2]

#print axioms hc_parity_override_count
#print axioms hc_rankH_raise
#print axioms hc_old_min_le_parity
#print axioms hc_parity_min_leH
#print axioms hc_parity_min_leC
#print axioms mixed_two_cycle_dense
#print axioms mixed_dense_more
#print axioms mixed_dense_terminal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
