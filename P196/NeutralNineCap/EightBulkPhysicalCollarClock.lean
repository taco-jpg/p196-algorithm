import P196.NeutralNineCap.EightBulkPrefixReturn
import P196.Foundations.LychrelDigitSums

/-! Exact physical clock forced by the original E8 collar.
Three consecutive original source coefficients and two original output
coefficients suffice, with both actual directional boundary carries
arbitrary bits. The prescribed target crop remains explicit.
No FamilyWitness-to-collar extraction or physical return is assumed. -/
namespace NeutralNineCap.EightBulkPhysicalCollarClock

open DecimalDigits FoldedDecimal
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.FrontierZeroCycle NeutralNineCap.EightBulkRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The literal original E8 word at a parity and spatial rotation. -/
def collar (p r : Nat) : List Nat :=
  (if p=0 then eightEven else eightOdd).rotateLeft r

private def firstOut (a b c lo hi g : Nat) : Nat :=
  (b+(a+lo)/10)%10+
    (if g=0 then (b+(c+hi)/10)%10
     else (a+(b+(c+hi)/10)/10)%10)

private def secondOut (a b c lo hi g : Nat) : Nat :=
  (c+(b+(a+lo)/10)/10)%10+
    (if g=0 then (c+hi)%10 else (b+(c+hi)/10)%10)

/-- This is the new opposite-clock test, not the existing E8 port or
schedule table. Both original boundary carries remain arbitrary bits. -/
private theorem opposite_clock_table :
    ∀ p : Fin 2, ∀ r : Fin 8, ∀ m : Fin 2,
      ∀ lo : Fin 2, ∀ hi : Fin 2,
      let A := collar p.val r.val
      let Z := collar (1-p.val) ((r.val+m.val)%8)
      firstOut (A.getD 0 0) (A.getD 1 0) (A.getD 2 0)
          lo.val hi.val p.val ≠ Z.getD (1-m.val) 0 ∨
      secondOut (A.getD 0 0) (A.getD 1 0) (A.getD 2 0)
          lo.val hi.val p.val ≠ Z.getD (2-m.val) 0 := by
  decide +kernel

/-- These are outputs of the original complete admissible row.
The reverse boundary carry is at L-(a+3), not an independently
chosen source trace. The source index a may be any interior cut. -/
private theorem actual_three_outputs (L : Nat) (q : Nat → Nat) (a : Nat)
    (hAd : Admissible L q) (ha : a+2<L) :
    nextColumns q L (a+1)=
      firstOut (q a) (q (a+1)) (q (a+2))
        (carry q a) (carry q (L-(a+3))) (carry q L) ∧
    nextColumns q L (a+2)=
      secondOut (q a) (q (a+1)) (q (a+2))
        (carry q a) (carry q (L-(a+3))) (carry q L) := by
  have hsym := hAd.2.2.2.1
  have back (i : Nat) (hi : i<L) :
      carry q (L-i)=(q i+carry q (L-(i+1)))/10 := by
    have hidx : L-i=(L-(i+1))+1 := by omega
    have hm : L-1-i=L-(i+1) := by omega
    have hs := hsym i hi
    rw [hm] at hs
    calc
      carry q (L-i)=carry q ((L-(i+1))+1) := by rw [hidx]
      _=(q (L-(i+1))+carry q (L-(i+1)))/10 := rfl
      _=(q i+carry q (L-(i+1)))/10 := by rw [←hs]
  have bh1 := back (a+1) (by omega)
  have bh2 := back (a+2) ha
  simp only [Nat.add_assoc,Nat.reduceAdd] at bh1 bh2
  have bl1 : carry q (a+1)=(q a+carry q a)/10 := rfl
  have bl2 : carry q (a+2)=(q (a+1)+(q a+carry q a)/10)/10 := rfl
  have hm0 : L-1-a=L-(a+1) := by omega
  have hm1 : L-1-(a+1)=L-(a+2) := by omega
  have hm2 : L-1-(a+2)=L-(a+3) := by omega
  have hg := carry_bounded q L hAd.2.2.1 L (by omega)
  have hbits : carry q L=0 ∨ carry q L=1 := by omega
  rcases hbits with hg0|hg1
  · constructor
    · rw [folded_emission_no_overflow q L (a+1) (by omega) hsym hg0]
      rw [hm1,bl1,bh2]
      simp only [firstOut,hg0,ite_true]
    · rw [folded_emission_no_overflow q L (a+2) ha hsym hg0]
      rw [hm2,bl2]
      simp only [secondOut,hg0,ite_true]
  · have hd1 := folded_delay_update q L a (by omega) hsym
    have hd2 := folded_delay_update q L (a+1) (by omega) hsym
    simp only [Nat.add_assoc,Nat.reduceAdd] at hd2
    constructor
    · rw [folded_emission_overflow q L (a+1) (by omega) hg1]
      rw [hd1,hm0,bl1,bh1,bh2]
      simp only [firstOut,hg1,Nat.one_ne_zero,ite_false]
    · rw [folded_emission_overflow q L (a+2) ha hg1]
      rw [hd2,hm1,bl2,bh2]
      simp only [secondOut,hg1,Nat.one_ne_zero,ite_false]

/-- Source and target entries are actual coefficients of one original
admissible full row and its exact nextColumns output. The target's
rotation and 0/1 crop are retained; no abstract free trace is used. -/
theorem actual_eight_collar_clock (L : Nat) (q : Nat → Nat) (a : Nat)
    (p : Fin 2) (r : Fin 8) (m : Fin 2)
    (hAd : Admissible L q) (ha : a+2<L)
    (hsource : ∀ i, i<3 → q (a+i)=(collar p.val r.val).getD i 0)
    (htarget1 : nextColumns q L (a+1)=
      (collar (1-p.val) ((r.val+m.val)%8)).getD (1-m.val) 0)
    (htarget2 : nextColumns q L (a+2)=
      (collar (1-p.val) ((r.val+m.val)%8)).getD (2-m.val) 0) :
    carry q L=1-p.val := by
  let lo : Fin 2 := ⟨carry q a,by
    have h := carry_bounded q L hAd.2.2.1 a (by omega)
    omega⟩
  let hi : Fin 2 := ⟨carry q (L-(a+3)),by
    have h := carry_bounded q L hAd.2.2.1 (L-(a+3)) (by omega)
    omega⟩
  obtain ⟨hfirst,hsecond⟩ := actual_three_outputs L q a hAd ha
  have hs0 := hsource 0 (by decide)
  have hs1 := hsource 1 (by decide)
  have hs2 := hsource 2 (by decide)
  simp only [Nat.add_zero] at hs0
  rw [hs0,hs1,hs2] at hfirst hsecond
  have htable :
      firstOut ((collar p.val r.val).getD 0 0)
        ((collar p.val r.val).getD 1 0) ((collar p.val r.val).getD 2 0)
        (carry q a) (carry q (L-(a+3))) p.val ≠
          (collar (1-p.val) ((r.val+m.val)%8)).getD (1-m.val) 0 ∨
      secondOut ((collar p.val r.val).getD 0 0)
        ((collar p.val r.val).getD 1 0) ((collar p.val r.val).getD 2 0)
        (carry q a) (carry q (L-(a+3))) p.val ≠
          (collar (1-p.val) ((r.val+m.val)%8)).getD (2-m.val) 0 := by
    simpa only [lo,hi] using opposite_clock_table p r m lo hi
  by_cases he : carry q L=p.val
  · rw [he] at hfirst hsecond
    have hf := hfirst.symm.trans htarget1
    have hs := hsecond.symm.trans htarget2
    rcases htable with h|h
    · exact False.elim (h hf)
    · exact False.elim (h hs)
  · have hg := carry_bounded q L hAd.2.2.1 L (by omega)
    have hp := p.isLt
    omega

macro "existingPhysicalCollarSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "existingPhysicalCollarNextWord" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.next_word))

/-- Exact Fin304 specialization. The physical source cut a and the
next two target positions are identified with the E8 collar using
the SAME prescribed targetLeft crop. This supplies the missing
physical clock equality only when those actual placements hold. -/
theorem actual_e8_frame_clock (L : Nat) (q : Nat → Nat) (a : Nat)
    (t : Fin 304) (hAd : Admissible L q) (ha : a+2<L)
    (hsource : ∀ i, i<3 → q (a+i)=(word t.val).getD i 0)
    (htarget1 : nextColumns q L (a+1)=
      (word (next t.val)).getD (1-(rightFrameAt t.val).targetLeft.length) 0)
    (htarget2 : nextColumns q L (a+2)=
      (word (next t.val)).getD (2-(rightFrameAt t.val).targetLeft.length) 0) :
    carry q L=(rightFrameAt t.val).highLeft0.length := by
  have hs := existingPhysicalCollarSchedule t
  have hm : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hs.2.2.2
  let p : Fin 2 := ⟨phase t.val%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t.val,Nat.mod_lt _ (by decide)⟩
  let m : Fin 2 := ⟨(rightFrameAt t.val).targetLeft.length,hm⟩
  have hnext : word (next t.val)=
      collar (1-p.val) ((r.val+m.val)%8) := by
    simpa only [collar,p,r,m,rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate] using existingPhysicalCollarNextWord t
  have hsrc : ∀ i, i<3 → q (a+i)=(collar p.val r.val).getD i 0 := by
    simpa only [collar,p,r,word] using hsource
  have ht1 : nextColumns q L (a+1)=
      (collar (1-p.val) ((r.val+m.val)%8)).getD (1-m.val) 0 := by
    simpa only [hnext,m] using htarget1
  have ht2 : nextColumns q L (a+2)=
      (collar (1-p.val) ((r.val+m.val)%8)).getD (2-m.val) 0 := by
    simpa only [hnext,m] using htarget2
  have hclock := actual_eight_collar_clock L q a p r m hAd ha hsrc ht1 ht2
  have hlen : (rightFrameAt t.val).highLeft0.length=1-phase t.val%2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hs.2.2.1
  exact hclock.trans hlen.symm

end NeutralNineCap.EightBulkPhysicalCollarClock
