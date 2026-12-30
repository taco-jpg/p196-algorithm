import OriginalNineCorridorComplexity
import OriginalControlledNineCutAlternative
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact quantitative supply hypothesis for a pumping/cut route:
    for every scale B there is a genuine virtual bad hit by n
    links, from a literal prefix agreeing with true actual width
    over B+nB+1 pairs. The hit horizon n may grow freely with B;
    this is a depth-to-time ratio premise, not a fixed arbitrary
    finite search horizon, and is NOT asserted for actual 196. -/
def OriginalScaledBadCutSupply : Prop :=
  ∀ B : Nat, ∃ t n : Nat, ∃ V : Nat → Word,
    0<t ∧ (∀ j, j<n → Link (V j) (V (j+1))) ∧
    OriginalSharedPrefix (actualWord t) (V 0) (B+n*B+1) ∧
    (∃ j, j≤n ∧ FiniteBad (V j))

/-- True actual protective gaps at unbounded literal cut depths. -/
def ActualCofinalProtectiveGap : Prop :=
  ∀ B : Nat, ∃ t k : Nat, B≤k ∧ 0<k ∧ k≤(actualWord t).pairs.length ∧
    ¬OriginalProtectivePrefix ((actualWord t).pairs.take k)

/-- Actual controlled neutral-nine windows of unbounded length,
    with a genuine preceding actual source window and exact
    original flat/growth restrictions. -/
def ActualCofinalControlledNines : Prop :=
  ∀ B : Nat, ∃ t k R : Nat, 0<t ∧ B≤R ∧
    OriginalAllNineWindow (actualWord t) k R ∧
    OriginalNineSourceControlled (actualWord (t-1)) (actualWord t) k R

/-- Uniform cofinal tradeoff from a scaled genuine bad-cut supply.
    If there are not actual protective gaps at arbitrarily large
    cut depths, there must be actual controlled nine windows of
    arbitrarily large width. No additional acceptance assumption,
    and no finite orbit sample, is used. -/
theorem original_scaled_bad_cut_supply_dichotomy
    (hs : OriginalScaledBadCutSupply) :
    ActualCofinalProtectiveGap ∨ ActualCofinalControlledNines := by
  classical
  by_cases hg : ActualCofinalProtectiveGap
  · exact Or.inl hg
  · right
    have hg' : ¬∀ B : Nat, ∃ t k : Nat,
        B≤k ∧ 0<k ∧ k≤(actualWord t).pairs.length ∧
        ¬OriginalProtectivePrefix ((actualWord t).pairs.take k) := hg
    obtain ⟨B,hB⟩ := Classical.not_forall.mp hg'
    intro C
    let q := max (B+1) C
    obtain ⟨t,n,V,ht,hV,hshared,hbad⟩ := hs q
    have hs0 := originalSharedPrefix_mono hshared (Nat.le_succ _)
    have hlen : q+n*q+1≤(actualWord t).pairs.length := by
      obtain ⟨p,r,r',hp,hu,hv⟩ := hshared
      rw [hu,List.length_append,hp]
      omega
    rcases original_actual_bad_cut_gap_or_nines t q q n V hV hs0 hbad with ⟨j,hj,hgap⟩|⟨j,hj,h9⟩
    · have hw := actual_pairs_width_mono t (t+j) (by omega)
      exact False.elim (hB ⟨t+j,q,by dsimp [q]; omega,by dsimp [q]; omega,by omega,hgap⟩)
    · have hup := gc28_actual_pair_width_upper (t-1) 1
      rw [show t-1+1=t by omega] at hup
      have hprec : q+n*q≤(actualWord (t-1)).pairs.length := by omega
      have hprev : q+n*q≤(actualWord (t+j-1)).pairs.length :=
        Nat.le_trans hprec (actual_pairs_width_mono _ _ (by omega))
      have hmul : (n-(j+1)+1)*q≤n*q := Nat.mul_le_mul_right q (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmul
      have hwidth : q+(n-(j+1))*q+q≤(actualWord (t+j-1)).pairs.length := by omega
      have hl := actual_link (t+j-1)
      rw [show t+j-1+1=t+j by omega] at hl
      exact ⟨t+j,q+(n-(j+1))*q,q,by omega,by dsimp [q]; omega,h9,
        original_nine_window_source_control hl _ _ hwidth h9⟩

/-- The first branch is a genuine supply of actual literal prefix
    truncations rejected under the original Safe definition.
    Their time may have either actual terminal-center parity;
    none is the terminal center of each virtual truncation only. -/
theorem original_actual_cofinal_gap_rejections (M : DFA J) (hsafe : Safe M)
    (h : ActualCofinalProtectiveGap) :
    ∀ B : Nat, ∃ t k : Nat, B≤k ∧ 0<k ∧ k≤(actualWord t).pairs.length ∧
      ¬M.accepts ⟨(actualWord t).pairs.take k,none⟩ := by
  intro B
  obtain ⟨t,k,hB,hk,hlen,hgap⟩ := h B
  exact ⟨t,k,hB,hk,hlen,original_actual_protective_gap_rejected M hsafe t k hk hlen hgap⟩

/-- Conditional cofinal rejected-prefix supply in exactly the
    original Safe semantics, if one can rule out controlled
    neutral-nine windows at unbounded actual widths. The two
    substantive physical hypotheses are explicit. -/
theorem original_scaled_bad_cut_cofinal_rejections (M : DFA J) (hsafe : Safe M)
    (hs : OriginalScaledBadCutSupply) (hn : ¬ActualCofinalControlledNines) :
    ∀ B : Nat, ∃ t k : Nat, B≤k ∧ 0<k ∧ k≤(actualWord t).pairs.length ∧
      ¬M.accepts ⟨(actualWord t).pairs.take k,none⟩ := by
  rcases original_scaled_bad_cut_supply_dichotomy hs with h|h
  · exact original_actual_cofinal_gap_rejections M hsafe h
  · exact False.elim (hn h)

#print axioms OriginalScaledBadCutSupply
#print axioms ActualCofinalProtectiveGap
#print axioms ActualCofinalControlledNines
#print axioms original_scaled_bad_cut_supply_dichotomy
#print axioms original_actual_cofinal_gap_rejections
#print axioms original_scaled_bad_cut_cofinal_rejections
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
