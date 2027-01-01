import P196.Direct196Overflow.AZeroMixedCenterElevenResidual
import P196.Foundations.LychrelDigitSums

/-!
The SAME p-to-H mixed interval, with all ordinary and reflected carries.
The exact decimal telescope keeps the interior carry charge; only its
multiple of 11 disappears after reduction. The complete oriented successor
test is equivalent to the already retained predecessor residue alternatives.
This proves redundancy of this transfer test, not a center or A exclusion.
-/
namespace Direct196Overflow.AZeroMixedCarryTelescoping

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedCenterElevenResidual

set_option autoImplicit false
set_option Elab.async false

def BlockValue (q : Nat → Nat) (a n : Nat) : Nat :=
  value (fun j => q (a+j)) n

/-- Both cuts belong to the same full row. -/
def CarryPair (q : Nat → Nat) (W i : Nat) : Nat :=
  carry q i+carry q (W-i)

/-- The outgoing ordinary cut and the incoming reflected cut in one cell. -/
def CarryCharge (q : Nat → Nat) (W i : Nat) : Nat :=
  carry q (i+1)+carry q (W-i)

/-- The interior term is retained exactly, before taking any residue. -/
private theorem interval_telescope
    (q H S C : Nat → Nat) (a n : Nat)
    (rows : ∀ j, j<n →
      H (a+j)+11*C (a+j)=2*q (a+j)+S (a+j)+S (a+j+1)) :
    BlockValue H a n+10^n*S (a+n)+11*BlockValue C a n=
      2*BlockValue q a n+S a+
        11*BlockValue (fun i => S (i+1)) a n := by
  induction n generalizing a with
  | zero => simp [BlockValue,value]
  | succ n ih =>
    have prior := ih a (fun j hj => rows j (by omega))
    have last := congrArg (fun x : Nat => x*10^n) (rows n (by omega))
    simp only [BlockValue,value] at prior ⊢
    simp only [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.add_assoc,
      Nat.mul_assoc] at last ⊢
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at prior last ⊢
    omega

private theorem balance_mod
    (u v power last charge first inside : Nat)
    (eq : u+power*last+11*charge=2*v+first+11*inside) :
    (u+power*last)%11=(2*v+first)%11 := by
  have raw := congrArg (fun x : Nat => x%11) eq
  simpa only [Nat.add_mod,Nat.mul_mod,Nat.reduceMod,Nat.zero_mul,
    Nat.add_zero,Nat.mod_mod] using raw

/-- Literal private donor from the selected 296fd source. -/
private theorem ten_power_eleven (i : Nat) :
    10^i%11=elevenWeight i := by
  have raw := congrArg (fun x : Nat => x%11) (AstraModular.ten_pow_mod99 i)
  have reduced : 10^i%11=(if i%2=0 then 1 else 10)%11 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  by_cases even : i%2=0 <;> simpa [elevenWeight,even] using reduced

private theorem orient_center_transfer
    (u v k bit : Nat)
    (eq : (u+10^k*(1+bit))%11=(2*v)%11) :
    ((elevenWeight k*u)%11+1+bit)%11=
      (2*((elevenWeight k*v)%11))%11 := by
  have weighted := congrArg (fun x : Nat => (elevenWeight k*x)%11) eq
  by_cases even : k%2=0 <;>
    simp only [Nat.add_mod,Nat.mul_mod,ten_power_eleven,elevenWeight,
      even,if_pos,if_neg,Nat.reduceMod,Nat.one_mul,Nat.mul_one,
      Nat.mod_mod] at weighted ⊢ <;> omega

/-- This equivalence uses the transfer equation, not the old residue result. -/
private theorem transfer_test_iff
    (u v bit : Nat) (uBound : u<11) (vBound : v<11)
    (bitBound : bit≤1)
    (eq : (u+1+bit)%11=(2*v)%11) :
    (u=2 ↔ (bit=0 ∧ v=7) ∨ (bit=1 ∧ v=2)) := by
  omega

/-- Whole original actual record first. The mixed telescope retains its
actual two endpoint pairs and every ordinary/reflected interior carry.
The final equivalence identifies exactly the already supplied residue test. -/
def MixedCarryTransferAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let a := m+3
  let n := k-a
  let bit := carry q (k+1)
  OriginalMixedElevenAt t L m k d e f g h p ∧
  orbit 196 (t-4)%11=0 ∧ h k=9 ∧
  (∀ i, i<W →
    H i+11*CarryCharge q W i=
      2*q i+CarryPair q W i+CarryPair q W (i+1)) ∧
  CarryPair q W k=1+bit ∧
  (BlockValue H a n+10^n*(1+bit)+11*BlockValue (CarryCharge q W) a n=
    2*BlockValue q a n+CarryPair q W a+
      11*BlockValue (fun i => CarryPair q W (i+1)) a n) ∧
  ((BlockValue H a n+10^n*(1+bit))%11=
    (2*BlockValue q a n+CarryPair q W a)%11) ∧
  ((CenterElevenResidue H k+1+bit)%11=
    (2*SplitElevenResidue q m k)%11) ∧
  (CenterElevenResidue H k=2 ↔
    (bit=0 ∧ SplitElevenResidue q m k=7) ∨
    (bit=1 ∧ SplitElevenResidue q m k=2)) ∧
  CenterElevenResidue H k=2

/-- The full actual nongrowing map supplies every row of the telescope.
All mixed and center room follows from the retained original record.
No additional carry, center, orbit, or clock assumption is introduced. -/
theorem actual_mixed_carry_transfer
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    MixedCarryTransferAt t L m k d e f g h p := by
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let a := m+3
  let n := k-a
  let bit := carry q (k+1)
  have old := actual_mixed_center_eleven t L m k d e f g h p given
  obtain ⟨_clock,_pMod,width,_centerDigit,split,_zero,_one,modes⟩ := old
  change W=2*k+1 at width
  obtain ⟨_w,_centerAd,_centerEnd,_centerMap,_pAccept,_pTerminal,inlet,bitBound,_rest⟩ :=
    given.gap.1
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  have startRoom : m+6≤k := given.gap.2.1
  have endIndex : a+n=k := by dsimp [a,n]; omega
  have mixedRoom : a+n<W := by omega
  have centerIndex : W-k=k+1 := by omega
  have reflectedCenter : W-1-k=k := by omega
  have rows : ∀ i, i<W →
      H i+11*CarryCharge q W i=
        2*q i+CarryPair q W i+CarryPair q W (i+1) := by
    intro i hi
    have cell := next_column_no_overflow q W i hi pAd.2.2.2.1 pEnd
    rw [pMap i hi] at cell
    have reflectedIndex : W-1-i=W-(i+1) := by omega
    change H i+10*(carry q (i+1)+carry q (W-i))=
      2*q i+carry q i+carry q (W-1-i) at cell
    rw [reflectedIndex] at cell
    dsimp [CarryCharge,CarryPair]
    omega
  have centerPair : CarryPair q W k=1+bit := by
    dsimp [CarryPair,bit]
    rw [centerIndex,inlet]
  have firstPair : CarryPair q W 0=0 := by
    simp [CarryPair,carry,pEnd]
  have mixed := interval_telescope q H (CarryPair q W) (CarryCharge q W)
    a n (fun j hj => rows (a+j) (by omega))
  rw [endIndex,centerPair] at mixed
  have mixedMod := balance_mod
    (BlockValue H a n) (BlockValue q a n) (10^n) (1+bit)
    (BlockValue (CarryCharge q W) a n) (CarryPair q W a)
    (BlockValue (fun i => CarryPair q W (i+1)) a n) mixed
  have whole := interval_telescope q H (CarryPair q W) (CarryCharge q W)
    0 k (fun j hj => rows (0+j) (by omega))
  have wholeMod := balance_mod
    (BlockValue H 0 k) (BlockValue q 0 k) (10^k) (CarryPair q W (0+k))
    (BlockValue (CarryCharge q W) 0 k) (CarryPair q W 0)
    (BlockValue (fun i => CarryPair q W (i+1)) 0 k) whole
  have fullMod : (value H k+10^k*(1+bit))%11=(2*value q k)%11 := by
    simpa [BlockValue,firstPair,centerPair] using wholeMod
  have oriented := orient_center_transfer (value H k) (value q k) k bit fullMod
  change (CenterElevenResidue H k+1+bit)%11=
    (2*CenterElevenResidue q k)%11 at oriented
  have hBound : CenterElevenResidue H k<11 := Nat.mod_lt _ (by decide)
  have qBound : CenterElevenResidue q k<11 := Nat.mod_lt _ (by decide)
  have test := transfer_test_iff (CenterElevenResidue H k)
    (CenterElevenResidue q k) bit hBound qBound bitBound oriented
  rw [split] at oriented test
  have hResidue : CenterElevenResidue H k=2 := by
    apply test.mpr
    rcases modes with ⟨b,_c,residue⟩ | ⟨b,_c,residue⟩
    · exact Or.inl ⟨b,residue⟩
    · exact Or.inr ⟨b,residue⟩
  obtain ⟨_cw,_centers,_hc,_gc,_fc,_ec,_dc,hCenter,_rest⟩ := given.center
  have hDigit : h k=9 := by
    change h k+h (W-1-k)=18 at hCenter
    rw [reflectedCenter] at hCenter
    omega
  have late : 100≤t-5 := old.1.2.2.1
  have hMod := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 (t-4) (by decide) (by omega)
  exact ⟨old,hMod,hDigit,rows,centerPair,mixed,mixedMod,oriented,test,hResidue⟩

end Direct196Overflow.AZeroMixedCarryTelescoping
