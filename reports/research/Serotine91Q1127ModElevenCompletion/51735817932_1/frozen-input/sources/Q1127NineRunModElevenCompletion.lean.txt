import P196.Direct196Nongrowth.Q1127NineRunCompletion
import P196.Direct196Nongrowth.Q1127NineRunResidue

namespace P196.Direct196Nongrowth.Q1127NineRunModElevenCompletion

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A thin composition on the SAME witnesses returned by the uniform family.
Both the canonical width 和 the consecutive nine-run exceed the supplied bound.
The source remains uncompiled until both imported endpoints receive genuine acceptance. -/
theorem arbitrarily_wide_mod_eleven_completion (B : Nat) :
    ∃ (k n : Nat) (d e1 e2 e3 : Nat → Nat),
      B < 2*k+9 ∧
      B < k+1 ∧
      k%2=1 ∧
      0<n ∧
      n%11=0 ∧
      Canonical n d (2*k+9) ∧
      [columnSum d (2*k+9) 0,columnSum d (2*k+9) 1,columnSum d (2*k+9) 2]=[11,2,7] ∧
      (∀ i : Nat, 3≤i → i<k+4 → columnSum d (2*k+9) i=9) ∧
      columnSum d (2*k+9) (k+4)=10 ∧
      Canonical (orbit n 1) e1 (2*k+10) ∧
      Canonical (orbit n 2) e2 (2*k+10) ∧
      Canonical (orbit n 3) e3 (2*k+10) ∧
      carry (columnSum d (2*k+9)) (2*k+9)=1 ∧
      carry (columnSum e1 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e2 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e3 (2*k+10)) (2*k+10)=0 ∧
      (∀ j : Nat, j<4 → ¬ Palindrome (orbit n j)) ∧
      Palindrome (orbit n 4) := by
  let k : Nat := 2*B+1
  have hwidth : B < 2*k+9 := by
    dsimp only [k]
    omega
  have hrun : B < k+1 := by
    dsimp only [k]
    omega
  have hk : k%2=1 := by
    dsimp only [k]
    omega
  have hk0 : ¬ k%2=0 := by omega
  obtain ⟨n,d,e1,e2,e3,hd,hprefix,hnines,hcenter,hrest⟩ :=
    P196.Direct196Nongrowth.Q1127NineRunCompletion.arbitrarily_long_nine_completion k
  have hres :=
    P196.Direct196Nongrowth.Q1127NineRunResidue.canonical_mod_eleven
      k n d hd hprefix hnines hcenter
  have hnmod : n%11=0 := by
    simpa only [if_neg hk0] using hres
  have hnpos : 0<n := by
    simpa only [hd.2.2.2] using
      (DecimalDigits.value_positive d (2*k+9) hd.1 hd.2.2.1)
  exact ⟨k,n,d,e1,e2,e3,hwidth,hrun,hk,hnpos,hnmod,
    hd,hprefix,hnines,hcenter,hrest⟩

#print axioms P196.Direct196Nongrowth.Q1127NineRunModElevenCompletion.arbitrarily_wide_mod_eleven_completion

end P196.Direct196Nongrowth.Q1127NineRunModElevenCompletion
