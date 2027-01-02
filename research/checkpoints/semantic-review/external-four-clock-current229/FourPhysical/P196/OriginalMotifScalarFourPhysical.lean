import P196.OriginalMotifScalarFourColumn
import P196.OriginalMotifScalarBoundaryLift

/-! SOURCE_ONLY_UNCOMPILED. Connect the width-independent six-column
certificate to the original canonical decimal addition algorithm.
The return premise identifies actual individual digits, not just their sums.
No replacement reverse, checker or carry law is used. -/
namespace P196.OriginalMotifScalarFourPhysical
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarFourColumn
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

private theorem cell_original (e : Nat → Nat) (W i : Nat)
    (hi : i<W) :
    cell (e i) (e (W-1-i)) (carry (columnSum e W) i)
        (carry (columnSum e W) (W-(i+1))) =
      ⟨output (columnSum e W) i,
        output (columnSum e W) (W-1-i),
        carry (columnSum e W) (i+1),
        carry (columnSum e W) (W-i)⟩ := by
  have hq : columnSum e W i=e i+e (W-1-i) := rfl
  have hr : columnSum e W (W-1-i)=e i+e (W-1-i) :=
    (columnSum_symmetric e W i hi).symm.trans hq
  have ht := folded_carry_transition (columnSum e W) W i hi
    (fun j hj => columnSum_symmetric e W j hj)
  have hidx : W-(i+1)=W-1-i := by omega
  rw [hidx]
  simp only [cell,output,ht.1,ht.2,hq,hr]

/-- Three true flat transitions followed by a true one-digit growth
cannot return the first seven physical pairs of ordinary digits.
The proof only uses the first six transition columns. -/
theorem original_four_growth_last_no_outer_return
    (n : Nat → Nat) (e : Nat → Nat → Nat) (W : Nat)
    (hW : 7≤W)
    (hc : ∀ t, t<4 → Canonical (n t) (e t) W)
    (hc4 : Canonical (n 4) (e 4) (W+1))
    (hs : ∀ t, t<4 → n (t+1)=Lychrel196.step (n t))
    (hr : ∀ i, i≤6 → e 4 i=e 0 i ∧ e 4 (W-i)=e 0 (W-1-i)) :
    False := by
  have hf : ∀ t, t<3 → carry (columnSum (e t) W) W=0 ∧
      ∀ j, j<W → output (columnSum (e t) W) j=e (t+1) j := by
    intro t ht
    have hct := hc t (by omega)
    have hcn := hc (t+1) (by omega)
    rcases actual_overflow_cases (e t) W hct.2.1 with h0|h1
    · have hnext := canonical_next_no_overflow (n t) (e t) W hct h0
      rw [←hs t (by omega)] at hnext
      exact ⟨h0,value_injective _ _ W hnext.2.1 hcn.2.1
        (hnext.2.2.2.trans hcn.2.2.2.symm)⟩
    · have hnext := canonical_next_overflow (n t) (e t) W hct h1
      rw [←hs t (by omega)] at hnext
      have hw := (decimalLength_of_canonical _ _ _ hnext).symm.trans
        (decimalLength_of_canonical _ _ _ hcn)
      omega
  have hg : carry (columnSum (e 3) W) W=1 ∧
      ∀ j, j<W+1 → extended (columnSum (e 3) W) W j=e 4 j := by
    have hct := hc 3 (by decide)
    rcases actual_overflow_cases (e 3) W hct.2.1 with h0|h1
    · have hnext := canonical_next_no_overflow (n 3) (e 3) W hct h0
      have heq : n 4=Lychrel196.step (n 3) := hs 3 (by decide)
      rw [←heq] at hnext
      have hw := (decimalLength_of_canonical _ _ _ hnext).symm.trans
        (decimalLength_of_canonical _ _ _ hc4)
      omega
    · have hnext := canonical_next_overflow (n 3) (e 3) W hct h1
      have heq : n 4=Lychrel196.step (n 3) := hs 3 (by decide)
      rw [←heq] at hnext
      exact ⟨h1,value_injective _ _ (W+1) hnext.2.1 hc4.2.1
        (hnext.2.2.2.trans hc4.2.2.2.symm)⟩
  let A := fun t i => e t i
  let B := fun t i => e t (W-1-i)
  let L := fun t i => carry (columnSum (e t) W) i
  let H := fun t i => carry (columnSum (e t) W) (W-i)
  apply physical_four_columns A B L H
  · intro i hi
    have hb := (hc 0 (by decide)).2.1 i (by omega)
    change e 0 i<10
    omega
  · intro t i ht hi
    exact carry_bounded _ W (columnSum_bounded _ W (hc t ht).2.1)
      i (by omega)
  · intro t i ht hi
    exact carry_bounded _ W (columnSum_bounded _ W (hc t ht).2.1)
      (W-i) (by omega)
  · intro t ht
    rfl
  · simpa only [H,Nat.sub_zero] using
      (show carry (columnSum (e 0) W) W=0 ∧
        carry (columnSum (e 1) W) W=0 ∧
        carry (columnSum (e 2) W) W=0 ∧
        carry (columnSum (e 3) W) W=1 from
          ⟨(hf 0 (by decide)).1,(hf 1 (by decide)).1,
            (hf 2 (by decide)).1,hg.1⟩)
  · have hlead := hg.2 W (by omega)
    simp only [extended,Nat.lt_irrefl,if_false,hg.1] at hlead
    have hret := (hr 0 (by decide)).2
    change e 4 W=e 0 (W-1) at hret
    change e 0 (W-1-0)=1
    simpa only [Nat.sub_zero] using hret.symm.trans hlead.symm
  · intro t i ht hi
    dsimp only [A,B,L,H]
    rw [cell_original (e t) W i (by omega),
      (hf t ht).2 i (by omega),
      (hf t ht).2 (W-1-i) (by omega)]
  · intro i hi
    dsimp only [A,B,L,H]
    have hlow := hg.2 i (by omega)
    have hhigh := hg.2 (W-1-i) (by omega)
    simp only [extended,if_pos (show i<W by omega)] at hlow
    simp only [extended,if_pos (show W-1-i<W by omega)] at hhigh
    have hret1 := (hr i (by omega)).1
    have hret2 := (hr (i+1) (by omega)).2
    have hidx : W-1-i=W-(i+1) := by omega
    rw [cell_original (e 3) W i (by omega),hlow,hhigh,hret1,
      hidx,hret2]

/-- For equal caps/digit, changing the length of a sufficiently long
uniform middle preserves individual physical digits at each outer cut.
This is the digit-level strengthening of scalar_packed_outer_column. -/
theorem packed_outer_digits_return (S L L' x y d i : Nat)
    (hL : 7≤L) (hL' : 7≤L') (hi : i≤6) :
    scalarPackedDigits S L' x y d i=scalarPackedDigits S L x y d i ∧
      scalarPackedDigits S L' x y d (S+L'+S-1-i)=
        scalarPackedDigits S L x y d (S+L+S-1-i) := by
  change
    (if i<S then x/10^i%10 else if i<S+L' then d
      else y/10^(i-(S+L'))%10) =
    (if i<S then x/10^i%10 else if i<S+L then d
      else y/10^(i-(S+L))%10) ∧
    (if S+L'+S-1-i<S then x/10^(S+L'+S-1-i)%10
      else if S+L'+S-1-i<S+L' then d
      else y/10^(S+L'+S-1-i-(S+L'))%10) =
    (if S+L+S-1-i<S then x/10^(S+L+S-1-i)%10
      else if S+L+S-1-i<S+L then d
      else y/10^(S+L+S-1-i-(S+L))%10)
  by_cases h : i<S
  · have a : ¬ S+L'+S-1-i<S := by omega
    have b : ¬ S+L'+S-1-i<S+L' := by omega
    have c : ¬ S+L+S-1-i<S := by omega
    have f : ¬ S+L+S-1-i<S+L := by omega
    simp only [if_pos h,if_neg a,if_neg b,if_neg c,if_neg f]
    rw [show S+L'+S-1-i-(S+L')=S-1-i by omega,
        show S+L+S-1-i-(S+L)=S-1-i by omega] <;> exact ⟨rfl,rfl⟩
  · have a : i<S+L' := by omega
    have b : i<S+L := by omega
    have c : ¬ S+L'+S-1-i<S := by omega
    have f : S+L'+S-1-i<S+L' := by omega
    have j : ¬ S+L+S-1-i<S := by omega
    have k : S+L+S-1-i<S+L := by omega
    simp only [if_neg h,if_pos a,if_pos b,if_neg c,if_pos f,
      if_neg j,if_pos k] <;> exact ⟨rfl,rfl⟩

#print axioms original_four_growth_last_no_outer_return
#print axioms packed_outer_digits_return
end P196.OriginalMotifScalarFourPhysical
