import P196.DigitCarry.Flux.CentreBoundaryFlux.Main

/-! Actual normalization and the shared central digit for short words
as well as arbitrarily wide centres. No exterior cut is required. -/

namespace PaperFourStepCentreSource

open PaperCentreBoundaryFlux MovingCorridorFlux Agent120.Neutral LatticeBand PaperBulkLinearCharges

theorem next_pair (seed t : Nat) (hn : orbitPairs 10 seed t≠[]) :
    orbitPairs 10 seed (t+1)=pairs (normalizedDigits 10 (orbitPairs 10 seed t)) := by
  have hc := MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hd : orbitDigits 10 seed t≠[] := by
    intro he
    apply hn
    rw [orbitPairs,he]
    rfl
  have hh := normalized_pair_digits 10 (by decide) (orbitDigits 10 seed t) hd hc
  have hv : val 10 (orbitDigits 10 seed t)=orbit 10 seed t := val_digits 10 (by decide) _
  rw [hv] at hh
  change orbitDigits 10 seed (t+1)=normalizedDigits 10 (orbitPairs 10 seed t) at hh
  rw [orbitPairs,hh]

theorem next_length (seed t : Nat) (hn : orbitPairs 10 seed t≠[]) :
    (orbitPairs 10 seed (t+1)).length=(orbitPairs 10 seed t).length+overflow 10 (orbitPairs 10 seed t) := by
  have hc := MovingWall.NineWire.digits_canonical 10 (by decide) (orbit 10 seed t)
  have hg : overflow 10 (orbitPairs 10 seed t)≤1 := pair_carry_le_one 10 (by decide) _ hc
  rw [next_pair seed t hn,length_pairs,normalizedDigits_length 10 _ hg]
  rfl

theorem next_nonempty (seed t : Nat) (hn : orbitPairs 10 seed t≠[]) :
    orbitPairs 10 seed (t+1)≠[] := by
  have hl := next_length seed t hn
  have hp := List.length_pos_iff.mpr hn
  apply List.length_pos_iff.mp
  omega

theorem overflow_nonempty (P : List Nat) (hg : overflow 10 P=1) : P≠[] := by
  intro hz
  subst P
  contradiction

theorem output_balance (P : List Nat) (i : Nat) (hi : i<P.length) :
    outputDigit 10 P i=coeffField P i+lowCarryField 10 P i-10*lowCarryField 10 P (i+1) := by
  unfold outputDigit
  rw [normalizedDigits_get 10 P i hi,norm_digit_balance_int 10 P 0 i hi]
  rfl

theorem odd_zero_middle (P : List Nat) (he : P.length%2≠0) (hg : overflow 10 P=0) :
    nextCoeffField 10 P (halfLength P-1)=2*outputDigit 10 P (halfLength P-1) := by
  have hn := half_odd P he
  have hb : overflow 10 P≤1 := by omega
  have hlen := normalizedDigits_length 10 P hb
  change (normalizedDigits 10 P).length=P.length+overflow 10 P at hlen
  rw [hg,Nat.add_zero] at hlen
  have hi : halfLength P-1<(normalizedDigits 10 P).length := by omega
  have hm : (normalizedDigits 10 P).length-1-(halfLength P-1)=halfLength P-1 := by omega
  have hp := getElem?_pairs_gv (normalizedDigits 10 P) (halfLength P-1) hi
  unfold nextCoeffField outputDigit gv
  rw [hp,hm]
  simp only [Option.getD_some,Int.natCast_add,gv]
  omega

end PaperFourStepCentreSource
