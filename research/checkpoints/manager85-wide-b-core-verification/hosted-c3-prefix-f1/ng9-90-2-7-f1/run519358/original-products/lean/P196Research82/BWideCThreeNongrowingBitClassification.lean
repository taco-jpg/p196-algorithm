import P196Research82.BWideCThreeNongrowingFourteenFirstBit
import P196Research82.BWideCThreeNongrowingZeroOne
import P196Research82.BWideCThreeNongrowingZeroZeroOne

/-!
SOURCE_ONLY_UNCOMPILED. Compose exact existing supplied-row endpoints.
The same canonical z and complete z-to-v column join are used in every branch.
No new predecessor selection is performed by this module. The nonzero-bit
condition is explicit only in the two scoped first-terminal corollaries.
This restricts necessary prefixes; it does not prove their occurrence or
exclude all nongrowing histories, and does not resolve original decimal196.
-/
namespace P196Research82.BWideCThreeNongrowingBitClassification

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

theorem late_supplied_nongrowing_fourteen_bit_alternatives
    (t K o k h p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (ho : o≤1) (hk : k≤1) (hh : h≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1+9*o,8+9*k,6+9*h,3+9*p]) :
    o=0 ∧ ((k=0 ∧ h=0) ∨ (h=1 ∧ p=k)) := by
  have h0 : columnSum v K 0=9 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum v K) 6 [9,17,1+9*o,8+9*k,6+9*h,3+9*p]
      hprefix 0 (by decide)
  have h1 : columnSum v K 1=17 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum v K) 6 [9,17,1+9*o,8+9*k,6+9*h,3+9*p]
      hprefix 1 (by decide)
  have h2 : columnSum v K 2=1+9*o := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum v K) 6 [9,17,1+9*o,8+9*k,6+9*h,3+9*p]
      hprefix 2 (by decide)
  have h3 : columnSum v K 3=8+9*k := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum v K) 6 [9,17,1+9*o,8+9*k,6+9*h,3+9*p]
      hprefix 3 (by decide)
  have h4 : columnSum v K 4=6+9*h := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum v K) 6 [9,17,1+9*o,8+9*k,6+9*h,3+9*p]
      hprefix 4 (by decide)
  have ho0 :=
    P196Research82.BWideCThreeNongrowingFourteenFirstBit.late_supplied_nongrowing_fourteen_first_bit_zero
      t K o k h z v ht hK hz hc ho hk hh hcols ⟨h0,h1,h2,h3,h4⟩
  refine ⟨ho0,?_⟩
  have hkCases : k=0 ∨ k=1 := by omega
  rcases hkCases with hk0 | hk1
  · have hhCases : h=0 ∨ h=1 := by omega
    rcases hhCases with hh0 | hh1
    · exact Or.inl ⟨hk0,hh0⟩
    · have hSpecial : wordPrefix (columnSum v K) 6=
          [9,17,1,8,15,3+9*p] := by
        simpa only [ho0,hk0,hh1,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.reduceAdd] using hprefix
      have hPrior :=
        P196Research82.BWideCThreeNongrowingZeroZeroOne.late_supplied_nongrowing_zero_zero_one_sixth_bit
          t K p z v ht hK hz hc hp hcols hSpecial
      exact Or.inr ⟨hh1,hPrior.1.trans hk0.symm⟩
  · have hSpecial : wordPrefix (columnSum v K) 6=
        [9,17,1,17,6+9*h,3+9*p] := by
      simpa only [ho0,hk1,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd] using hprefix
    obtain ⟨hh1,hp1⟩ :=
      P196Research82.BWideCThreeNongrowingZeroOne.late_supplied_nongrowing_zero_one_sixth_forces_one_bits
        t K h p z v ht hK hz hc hh hp hcols hSpecial
    exact Or.inr ⟨hh1,hp1.trans hk1.symm⟩

#print axioms late_supplied_nongrowing_fourteen_bit_alternatives

theorem late_supplied_nongrowing_first_terminal_bits
    (t K o k h p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (ho : o≤1) (hk : k≤1) (hh : h≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1+9*o,8+9*k,6+9*h,3+9*p])
    (hne : o=1 ∨ k=1 ∨ h=1) :
    o=0 ∧ h=1 ∧ p=k ∧
    wordPrefix (columnSum v K) 6=[9,17,1,8+9*k,15,3+9*k] := by
  obtain ⟨ho0,hAlternative⟩ :=
    late_supplied_nongrowing_fourteen_bit_alternatives
      t K o k h p z v ht hK hz hc ho hk hh hp hcols hprefix
  have hSelected : h=1 ∧ p=k := by
    rcases hAlternative with hZero | hOne
    · rcases hZero with ⟨hk0,hh0⟩
      rcases hne with ho1 | hk1 | hh1 <;> omega
    · exact hOne
  obtain ⟨hh1,hpk⟩ := hSelected
  refine ⟨ho0,hh1,hpk,?_⟩
  simpa only [ho0,hh1,hpk,Nat.mul_zero,Nat.mul_one,
    Nat.add_zero,Nat.reduceAdd] using hprefix

#print axioms late_supplied_nongrowing_first_terminal_bits

theorem late_supplied_nongrowing_first_terminal_two_prefixes
    (t K o k h p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (ho : o≤1) (hk : k≤1) (hh : h≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1+9*o,8+9*k,6+9*h,3+9*p])
    (hne : o=1 ∨ k=1 ∨ h=1) :
    wordPrefix (columnSum v K) 6=[9,17,1,8,15,3] ∨
    wordPrefix (columnSum v K) 6=[9,17,1,17,15,12] := by
  have hBits := late_supplied_nongrowing_first_terminal_bits
    t K o k h p z v ht hK hz hc ho hk hh hp hcols hprefix hne
  have hkCases : k=0 ∨ k=1 := by omega
  rcases hkCases with hk0 | hk1
  · left
    simpa only [hk0,Nat.mul_zero,Nat.add_zero] using hBits.2.2.2
  · right
    simpa only [hk1,Nat.mul_one,Nat.reduceAdd] using hBits.2.2.2

#print axioms late_supplied_nongrowing_first_terminal_two_prefixes

end P196Research82.BWideCThreeNongrowingBitClassification
