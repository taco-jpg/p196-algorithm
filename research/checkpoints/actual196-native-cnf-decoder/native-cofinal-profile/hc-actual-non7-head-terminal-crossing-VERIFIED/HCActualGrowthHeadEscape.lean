import HC28GrowthHeadDisjoint
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

def gcActualWidth (t : Nat) := (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).1
def gcActualHead (t : Nat) := (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).2 0

/-- Original head below nine prevents overflow. Its next head is
    precisely twice itself plus one Boolean inward carry. -/
theorem gcActual_head_le8_flat (t : Nat) (h : gcActualHead t≤8) :
    gcActualWidth (t+1)=gcActualWidth t ∧
      (gcActualHead (t+1)=2*gcActualHead t ∨ gcActualHead (t+1)=2*gcActualHead t+1) := by
  let L := gcActualWidth t
  let q := (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).2
  have ha : Admissible L q := actual_admissible t
  have hL := ha.1
  have hin : L-1<L := by omega
  have hs := ha.2.2.2.1 0 hL
  simp only [Nat.sub_zero] at hs
  have hcarry : carry q L=(q 0+carry q (L-1))/10 := by
    have he : L=(L-1)+1 := by omega
    calc
      carry q L=carry q ((L-1)+1) := congrArg (carry q) he
      _=(q (L-1)+carry q (L-1))/10 := rfl
      _=(q 0+carry q (L-1))/10 := by rw [hs.symm]
  have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  change q 0≤8 at h
  have hc : carry q L=0 := by omega
  have hfirst : carry q 1=0 := by simp only [carry]; omega
  have he := next_column_no_overflow q L 0 hL ha.2.2.2.1 hc
  simp only [Nat.zero_add,Nat.sub_zero,carry,hc,hfirst] at he
  change nextWidth q L=L ∧ (nextColumns q L 0=2*q 0 ∨ nextColumns q L 0=2*q 0+1)
  refine ⟨by simp [nextWidth,hc],?_⟩
  omega

/-- Original head at least ten forces overflow. Since admissible
    outer coefficient≤18, the new head is exactly old head minus9. -/
theorem gcActual_head_ge10_growth (t : Nat) (h : 10≤gcActualHead t) :
    gcActualWidth (t+1)=gcActualWidth t+1 ∧
      gcActualHead (t+1)=gcActualHead t-9 := by
  let L := gcActualWidth t
  let q := (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).2
  have ha : Admissible L q := actual_admissible t
  have hL := ha.1
  have hs := ha.2.2.2.1 0 hL
  simp only [Nat.sub_zero] at hs
  have hcarry : carry q L=(q 0+carry q (L-1))/10 := by
    have he : L=(L-1)+1 := by omega
    calc
      carry q L=carry q ((L-1)+1) := congrArg (carry q) he
      _=(q (L-1)+carry q (L-1))/10 := rfl
      _=(q 0+carry q (L-1))/10 := by rw [hs.symm]
  have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hq := ha.2.2.1 0 hL
  change 10≤q 0 at h
  have hc : carry q L=1 := by omega
  have hf : carry q 1=q 0/10 := by simp [carry]
  have he := next_column_overflow_outer q L hL hc
  rw [hf] at he
  change nextWidth q L=L+1 ∧ nextColumns q L 0=q 0-9
  exact ⟨by simp [nextWidth,hc],by omega⟩

theorem gcActual_pair_width (t : Nat) :
    (actualWord t).pairs.length=gcActualWidth t/2 := by
  simp [actualWord,foldPrefix,gcActualWidth]

theorem gcActual_width_even (t : Nat) (he : (actualWord t).center=none) :
    gcActualWidth t%2=0 := by
  change inputCenter (gcActualWidth t)
    (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).2=none at he
  by_cases h : gcActualWidth t%2=0
  · exact h
  · simp [inputCenter,h] at he

theorem gcActual_head_from_pairs (t a : Nat) (xs : List Nat)
    (h : (actualWord t).pairs=a::xs) : gcActualHead t=a := by
  have hlen : 0<(actualWord t).pairs.length := by rw [h]; simp
  have h1 : ((actualWord t).pairs)[0]'hlen=a := by simp [h]
  have h2 : ((actualWord t).pairs)[0]'hlen=gcActualHead t := by
    change (List.ofFn (fun i : Fin (gcActualWidth t/2) =>
      (Agent104.DFASafety.NativeCNF.Reverse.Renewal.actualState t).2 i.val))[0]'hlen=_
    rw [List.getElem_ofFn]
    rfl
  exact h2.symm.trans h1

/-- If an actual even-width word has head7, then four actual
    original steps later it has gained one pair and the new head
    is 1..4. Flat, overflow, flat, overflow are forced by the
    exact head equations, not a sampled trajectory. -/
theorem gcActual_head7_even_escape (u : Nat) (heven : gcActualWidth u%2=0)
    (h7 : gcActualHead u=7) :
    (actualWord (u+3)).pairs.length<(actualWord (u+4)).pairs.length ∧
      gcActualHead (u+4)≠7 := by
  obtain ⟨hw1,hh1⟩ := gcActual_head_le8_flat u (by omega)
  have hge1 : 10≤gcActualHead (u+1) := by omega
  obtain ⟨hw2,hh2⟩ := gcActual_head_ge10_growth (u+1) hge1
  rw [show u+1+1=u+2 by omega] at hw2 hh2
  have hle2 : gcActualHead (u+2)≤8 := by omega
  obtain ⟨hw3,hh3⟩ := gcActual_head_le8_flat (u+2) hle2
  rw [show u+2+1=u+3 by omega] at hw3 hh3
  have hge3 : 10≤gcActualHead (u+3) := by omega
  obtain ⟨hw4,hh4⟩ := gcActual_head_ge10_growth (u+3) hge3
  rw [show u+3+1=u+4 by omega] at hw4 hh4
  constructor
  · rw [gcActual_pair_width,gcActual_pair_width]
    omega
  · omega

/-- Genuine actual pair-growth targets with non7 head occur at
    unbounded pair widths: if a supplied target head is7, the
    exact head escape produces a new genuine growth target within
    four more steps. No claim about frequency of any specific head. -/
theorem actual_non7_growth_cofinal (B : Nat) :
    ∃ t, B≤(actualWord t).pairs.length ∧
      (actualWord t).pairs.length<(actualWord (t+1)).pairs.length ∧
      gcActualHead (t+1)≠7 := by
  obtain ⟨T,hT⟩ := actual_long_pairs B
  obtain ⟨t,ht,hg⟩ := actual_pair_growth_after T
  have hB := Nat.le_trans (Nat.le_of_lt hT) (actual_pairs_width_mono T t ht)
  by_cases h7 : gcActualHead (t+1)=7
  · have heven := gcActual_width_even (t+1) (actual_growth_target_none t hg)
    obtain ⟨he,hn⟩ := gcActual_head7_even_escape (t+1) heven h7
    rw [show t+1+4=t+5 by omega] at he hn
    exact ⟨t+4,Nat.le_trans hB (actual_pairs_width_mono t (t+4) (by omega)),he,hn⟩
  · exact ⟨t,hB,hg,h7⟩

#print axioms gcActualWidth
#print axioms gcActualHead
#print axioms gcActual_head_le8_flat
#print axioms gcActual_head_ge10_growth
#print axioms gcActual_pair_width
#print axioms gcActual_width_even
#print axioms gcActual_head_from_pairs
#print axioms gcActual_head7_even_escape
#print axioms actual_non7_growth_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
