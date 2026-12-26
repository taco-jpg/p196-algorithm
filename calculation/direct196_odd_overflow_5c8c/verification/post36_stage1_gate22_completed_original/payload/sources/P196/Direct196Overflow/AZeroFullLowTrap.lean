import P196.Direct196Overflow.AZeroAbsorbingLow
import P196.Direct196Overflow.AZeroFullColumns

/-!
Low-trap persistence reaches the end of the SAME original source row.
For its actual growing successor, the final successor high carry is
carry e 1. The retained source delay forces output f 0=9, hence e 0=10
and carry e 1=1, contradicting the retained successor high0.
Unlike the high-trap theorem, the starting index is bounded by WF.
-/
namespace Direct196Overflow.AZeroFullLowTrap
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingLow
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

theorem physical_successor_avoids_low_trap_growing :
    ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WE = WF+1) (_hk : k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ LowTrapped (actualState WF f k) (actualState WE e k) := by
  intro f e WF WE k hf he hwidth hk hmap htrap
  let n := WF-k
  have hfinish := low_trapped_path
    (fun j => actualState WF f (k+j))
    (fun j => actualState WE e (k+j))
    (fun j => f (k+j)) (fun j => e (k+j)) n
    (by simpa only [Nat.add_zero] using htrap)
    (by
      intro j hj
      have hF : k+j < WF := by dsimp only [n] at hj; omega
      have hE : k+j < WE := by omega
      have hi : k+(j+1) = (k+j)+1 := by omega
      refine ⟨?_,?_,?_⟩
      · simpa only [hi] using actual_transition_full WF f hf (k+j) hF
      · simpa only [hi] using actual_transition_full WE e he (k+j) hE
      · simpa only [hi] using
          (actual_emit_full WF f hf (k+j) hF).trans (hmap (k+j) hF))
  have hend : k+n = WF := by dsimp only [n]; omega
  have hzero : WF-(k+n) = 0 := by omega
  have hg : DecimalDigits.carry f WF = 1 := hfinish.1
  have hd := hfinish.2.2.2.1
  change (if DecimalDigits.carry f WF = 0 then (-1 : Int)
    else Int.ofNat (extended f WF (WF-(k+n)))).toNat = 9 at hd
  simp only [hg,Nat.one_ne_zero,if_false] at hd
  change extended f WF (WF-(k+n)) = 9 at hd
  rw [hzero] at hd
  have hout : output f 0 = 9 := by
    simpa only [extended,hf.1,if_true] using hd
  have houter := next_column_overflow_outer f WF hf.1 hg
  have hcolumn := column_equation f 0
  have hc0 : DecimalDigits.carry f 0 = 0 := rfl
  simp only [hc0,hout,Nat.zero_add,Nat.add_zero] at hcolumn
  have hmap0 := hmap 0 hf.1
  have he0 : e 0 = 10 := by omega
  have hh : DecimalDigits.carry e (WE-(k+n)) = 0 := hfinish.2.2.2.2
  have hlast : WE-(k+n) = 1 := by omega
  rw [hlast] at hh
  have hfirst : DecimalDigits.carry e 1 = 1 := by
    change (e 0 + 0) / 10 = 1
    rw [he0]
  omega

theorem physical_successor_avoids_low_trap_full :
    ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WE = nextWidth f WF) (_hk : k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ LowTrapped (actualState WF f k) (actualState WE e k) := by
  intro f e WF WE k hf he hwidth hk hmap htrap
  have hg : DecimalDigits.carry f WF = 1 := htrap.1
  have hw : WE = WF+1 := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
  exact physical_successor_avoids_low_trap_growing
    f e WF WE k hf he hw hk hmap htrap

#print axioms physical_successor_avoids_low_trap_growing
#print axioms physical_successor_avoids_low_trap_full
end Direct196Overflow.AZeroFullLowTrap
