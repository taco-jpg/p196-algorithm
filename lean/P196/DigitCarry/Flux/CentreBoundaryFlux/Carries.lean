import P196.DigitCarry.Flux.CentreBoundaryFlux.Decimal

/-! Finite physical carry comparison. These lemmas relate actual
schoolbook prefix carries to a prescribed coefficient segment; a nonnine
coefficient resets the comparison independently of the incoming bit. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux Agent120.Neutral LatticeBand

theorem physical_low_bit (P : List Nat) (hP : ∀ x∈P,x≤18) (i : Nat) (hi : i≤P.length) :
    lowCarryField 10 P i=0 ∨ lowCarryField 10 P i=1 := by
  have hh := MovingWall.NineWire.carryAt_le_one P hP i hi
  change carryAt 10 P 0 i≤1 at hh
  unfold lowCarryField
  omega

theorem physical_descending_bit (P : List Nat) (hP : ∀ x∈P,x≤18) (i : Nat) :
    descendingCarry 10 P i=0 ∨ descendingCarry 10 P i=1 := by
  exact physical_low_bit P hP (P.length-1-i) (by omega)

theorem physical_low_quotient (P : List Nat) (i : Nat) (hi : i<P.length) :
    lowCarryField 10 P (i+1)=(coeffField P i+lowCarryField 10 P i)/10 := by
  have hh := congrArg (fun n : Nat => (n : Int)) (MovingWall.NineWire.carryAt_succ P i hi)
  change (carryAt 10 P 0 (i+1) : Int)=((P[i]+carryAt 10 P 0 i)/10 : Nat) at hh
  simp only [Int.ofNat_ediv, Int.natCast_add] at hh
  simpa only [lowCarryField, coeffField, gv, List.getElem?_eq_getElem hi, Option.getD_some] using hh

theorem physical_descending_quotient (P : List Nat) (hsym : P.reverse=P)
    (i : Nat) (hi0 : 0<i) (hi : i<P.length) :
    descendingCarry 10 P (i-1)=(coeffField P i+descendingCarry 10 P i)/10 := by
  have hindex : P.length-1-i+1=P.length-1-(i-1) := by omega
  have hh := physical_low_quotient P (P.length-1-i) (by omega)
  have hp := gv_reverse P i hi
  rw [hsym] at hp
  have hcoeff : coeffField P (P.length-1-i)=coeffField P i := by
    unfold coeffField
    rw [←hp]
  rw [hcoeff, hindex] at hh
  exact hh

theorem reset_quotient (p x y : Int) (hp : 0≤p ∧ p≤18) (hn : p≠9)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) : (p+x)/10=(p+y)/10 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega

theorem forward_agreement (c d : Nat → Int) (f : Nat → Int → Int) (a n : Nat)
    (hc : ∀ i,a≤i → i<a+n → c (i+1)=f i (c i))
    (hd : ∀ i,a≤i → i<a+n → d (i+1)=f i (d i))
    (h0 : c a=d a) : c (a+n)=d (a+n) := by
  have hh : ∀ k,k≤n → c (a+k)=d (a+k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, hc (a+k) (by omega) (by omega), hd (a+k) (by omega) (by omega), ih (by omega)]
  exact hh n (Nat.le_refl _)

theorem backward_agreement (c d : Nat → Int) (f : Nat → Int → Int) (a n : Nat)
    (hc : ∀ i,a<i → i≤a+n → c (i-1)=f i (c i))
    (hd : ∀ i,a<i → i≤a+n → d (i-1)=f i (d i))
    (h0 : c (a+n)=d (a+n)) : c a=d a := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have ht : c (a+n)=d (a+n) := by
      have he : a+n+1-1=a+n := by omega
      have hc' := hc (a+n+1) (by omega) (by omega)
      have hd' := hd (a+n+1) (by omega) (by omega)
      rw [he] at hc' hd'
      rw [hc', hd', show a+n+1=a+(n+1) by omega, h0]
    exact ih (fun i hil hih => hc i hil (by omega))
      (fun i hil hih => hd i hil (by omega)) ht

theorem physical_outer_overflow (P : List Nat) (hsym : P.reverse=P)
    (hP : ∀ x∈P,x≤18) (hn : 0<P.length) (t : Nat)
    (h0 : coeffField P 0=if t%2=0 then 17 else 8) :
    overflow 10 P=if t%2=0 then 1 else 0 := by
  have hi : P.length-1<P.length := by omega
  have hrec := physical_low_quotient P (P.length-1) hi
  have hbit := physical_low_bit P hP (P.length-1) (by omega)
  have hm := gv_reverse P 0 hn
  rw [hsym] at hm
  have hidx : P.length-1+1=P.length := by omega
  have hc : coeffField P (P.length-1)=coeffField P 0 := by simpa only [Nat.sub_zero, coeffField] using congrArg Int.ofNat hm.symm
  rw [hidx, hc, h0] at hrec
  have hend : lowCarryField 10 P P.length=(overflow 10 P : Int) := by
    simp only [lowCarryField, carryAt, List.take_length, overflow]
  rw [hend] at hrec
  by_cases ht : t%2=0
  · simp only [ht, if_true] at hrec ⊢
    omega
  · simp only [ht, if_false] at hrec ⊢
    omega

end PaperCentreBoundaryFlux
