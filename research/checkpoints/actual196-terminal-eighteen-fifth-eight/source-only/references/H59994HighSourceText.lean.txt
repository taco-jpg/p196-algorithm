import Lean
import P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming

/-! SOURCE_ONLY_UNCOMPILED.
The two original-five rows are copied from the saved cache. The accepted
seven-six theorem selects its actual growing predecessor. No inverse is
regenerated, and the supplied H predecessor is never replaced. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TwoFourteenPZeroAOne
open P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

macro "h59994[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem pred_14_13_5_4_0 :
    prefixPredecessors [14,13,5,4,0]=[[7,6,12,11,9]] := by decide

private theorem pred_7_6_12_11_9 :
    prefixPredecessors [7,6,12,11,9]=
      [[3,13,5,15,14],[16,9,2,9,0],[16,9,2,18,0],[16,9,2,18,9]] := by decide

private theorem growing_sixth
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q)
    (hK : 6≤K) (one : DecimalDigits.carry q K=1) :
    nextColumns q K 5 =
      (q 5+DecimalDigits.carry q 5)%10+
      (q 4+DecimalDigits.carry q (K-5))%10 := by
  have emission := folded_emission_overflow q K 5 (by omega) one
  have delay := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 from by omega] at delay
  rw [delay] at emission
  exact emission

private theorem growing_fifth
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q)
    (hK : 5≤K) (one : DecimalDigits.carry q K=1) :
    nextColumns q K 4 =
      (q 4+DecimalDigits.carry q 4)%10+
      (q 3+DecimalDigits.carry q (K-4))%10 := by
  have emission := folded_emission_overflow q K 4 (by omega) one
  have delay := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 from by omega] at delay
  rw [delay] at emission
  exact emission

private theorem zero_fifth_growing_sixth_le_ten
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q)
    (hK : 6≤K) (one : DecimalDigits.carry q K=1) (fifth : q 4=0) :
    nextColumns q K 5≤10 := by
  have emission := growing_sixth q K ad hK one
  have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  rw [fifth] at emission
  omega

private theorem sixteen_nine_two_eighteen_nine_sixth_le_nine
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q)
    (hK : 6≤K) (one : DecimalDigits.carry q K=1)
    (word : wordPrefix q 5=[16,9,2,18,9])
    (image4 : nextColumns q K 4=9) :
    nextColumns q K 5≤9 := by
  have q0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have q1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have q2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have q3 := congrArg (fun s : List Nat => s.getD 3 0) word
  have q4 := congrArg (fun s : List Nat => s.getD 4 0) word
  change q 0=16 at q0
  change q 1=9 at q1
  change q 2=2 at q2
  change q 3=18 at q3
  change q 4=9 at q4
  have low4 : DecimalDigits.carry q 4=1 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=1
    rw [q0,q1,q2,q3]
  have emit4 := growing_fifth q K ad (by omega) one
  rw [image4,q4,low4,q3] at emit4
  have bit4 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have high4 : DecimalDigits.carry q (K-4)=1 := by omega
  have reverse5 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 from by omega,high4,q4] at reverse5
  have bit5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have high5 : DecimalDigits.carry q (K-5)=1 := by omega
  have emit5 := growing_sixth q K ad hK one
  rw [q4,high5] at emit5
  omega

private theorem actual_seven_six_twelve_eleven_nine_sixth_le_ten
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[7,6,12,11,9]) :
    columnSum d W 5≤10 := by
  have first4 := congrArg (fun s : List Nat => s.take 4) word
  change wordPrefix (columnSum d W) 4=[7,6,12,11] at first4
  obtain ⟨e,K,he,hw,hm,one,extra,head,tail⟩ :=
    actual_seven_six_growing_predecessor t W 12 11 d (by omega) can first4
  have ad := canonical_admissible _ _ _ he
  have hK : 6≤K := by omega
  have image := (h59994[image_five] K W e d (by omega) hm).trans word
  have member := actual_mem_prefixPredecessors (columnSum e K) K 5 ad
    (by decide) (by omega)
  rw [image,pred_7_6_12_11_9] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have d4 := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d W 4=9 at d4
  have image4 : nextColumns (columnSum e K) K 4=9 :=
    (hm 4 (by omega)).trans d4
  rcases member with bad|first|second|third
  · have other := congrArg (fun s : List Nat => s.getD 0 0) bad
    change columnSum e K 0=3 at other
    omega
  · have fifth := congrArg (fun s : List Nat => s.getD 4 0) first
    change columnSum e K 4=0 at fifth
    have bound := zero_fifth_growing_sixth_le_ten (columnSum e K) K ad hK one fifth
    rw [hm 5 (by omega)] at bound
    exact bound
  · have fifth := congrArg (fun s : List Nat => s.getD 4 0) second
    change columnSum e K 4=0 at fifth
    have bound := zero_fifth_growing_sixth_le_ten (columnSum e K) K ad hK one fifth
    rw [hm 5 (by omega)] at bound
    exact bound
  · have bound := sixteen_nine_two_eighteen_nine_sixth_le_nine
      (columnSum e K) K ad hK one third image4
    rw [hm 5 (by omega)] at bound
    omega

private theorem nongrowing_sixth_scalar
    (x z y : Nat) (hx : x≤10) (hz : z≤1)
    (cut : 1=(x+z)/10)
    (emission : y=(x+1)%10+(x+z)%10) : y≤2 := by
  omega

theorem actual_fourteen_thirteen_five_four_zero_sixth_le_two
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,5,4,0]) :
    columnSum d W 5≤2 := by
  obtain ⟨f,K,hf,ad,room,hw,hm,member⟩ :=
    h59994[previous_five] t W d (by omega) can
  rw [word,pred_14_13_5_4_0] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have q0 := congrArg (fun s : List Nat => s.getD 0 0) member
  have q1 := congrArg (fun s : List Nat => s.getD 1 0) member
  have q2 := congrArg (fun s : List Nat => s.getD 2 0) member
  have q3 := congrArg (fun s : List Nat => s.getD 3 0) member
  have q4 := congrArg (fun s : List Nat => s.getD 4 0) member
  change columnSum f K 0=7 at q0
  change columnSum f K 1=6 at q1
  change columnSum f K 2=12 at q2
  change columnSum f K 3=11 at q3
  change columnSum f K 4=9 at q4
  have zero := NormalizationBridge.outer_small_no_overflow
    (columnSum f K) K ad (by omega)
  have same : K=W := by simpa [nextWidth,zero] using hw
  have hK : 7≤K := by omega
  have bound := actual_seven_six_twelve_eleven_nine_sixth_le_ten
    (t-1) K f hK hf member
  have low4 : DecimalDigits.carry (columnSum f K) 4=1 := by
    change (columnSum f K 3+(columnSum f K 2+
      (columnSum f K 1+(columnSum f K 0+0)/10)/10)/10)/10=1
    rw [q0,q1,q2,q3]
  have low5 : DecimalDigits.carry (columnSum f K) 5=1 := by
    change (columnSum f K 4+DecimalDigits.carry (columnSum f K) 4)/10=1
    rw [q4,low4]
  have d4 := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d W 4=0 at d4
  have emit4 := folded_emission_no_overflow (columnSum f K) K 4
    (by omega) ad.2.2.2.1 zero
  rw [show K-1-4=K-5 from by omega,hm 4 (by omega),d4,q4,low4] at emit4
  have bit5 := DecimalDigits.carry_bounded (columnSum f K) K ad.2.2.1 (K-5) (by omega)
  have high5 : DecimalDigits.carry (columnSum f K) (K-5)=1 := by omega
  have reverse6 := (folded_carry_transition (columnSum f K) K 5
    (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 from by omega,high5] at reverse6
  have bit6 := DecimalDigits.carry_bounded (columnSum f K) K ad.2.2.1 (K-6) (by omega)
  have emit5 := folded_emission_no_overflow (columnSum f K) K 5
    (by omega) ad.2.2.2.1 zero
  rw [show K-1-5=K-6 from by omega,hm 5 (by omega),low5] at emit5
  exact nongrowing_sixth_scalar (columnSum f K 5)
    (DecimalDigits.carry (columnSum f K) (K-6)) (columnSum d W 5)
    bound bit6 reverse6 emit5

def NongrowingIncomingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
    7≤K ∧ 1≤t ∧ nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧ K=W ∧
    wordPrefix (columnSum e K) 5∈NongrowingSources ∧
    NoOverflow [5,9,9,9,4] (wordPrefix (columnSum e K) 5) 0 0

theorem refine_supplied_high_fifth_incoming
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (history : IncomingHistory t W d)
    (high5 : DecimalDigits.carry (columnSum d W) (W-5)=1) :
    IncomingHistory t W d ∧ NongrowingIncomingHistory t W d := by
  have keep := history
  obtain ⟨e,K,he,ad,hK,ht,hw,hm,mode⟩ := history
  refine ⟨keep,?_⟩
  rcases mode with nongrowing|growing
  · obtain ⟨zero,same,words,cells⟩ := nongrowing
    exact ⟨e,K,he,ad,hK,ht,hw,hm,zero,same,words,cells⟩
  · obtain ⟨one,extra,word,tail⟩ := growing
    exfalso
    have sourceBound := actual_fourteen_thirteen_five_four_zero_sixth_le_two
      (t-1) K e hK he word
    have source4 := congrArg (fun s : List Nat => s.getD 4 0) word
    change columnSum e K 4=0 at source4
    have low4Bound := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 4 (by omega)
    have low5 : DecimalDigits.carry (columnSum e K) 5=0 := by
      change (columnSum e K 4+DecimalDigits.carry (columnSum e K) 4)/10=0
      rw [source4]
      omega
    have reverse6 := (folded_carry_transition (columnSum e K) K 5
      (by omega) ad.2.2.2.1).2
    rw [show K-1-5=K-6 from by omega] at reverse6
    have bit6 := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 (K-6) (by omega)
    have sourceHigh5 : DecimalDigits.carry (columnSum e K) (K-5)=0 := by omega
    have emission := growing_sixth (columnSum e K) K ad (by omega) one
    rw [hm 5 (by omega),source4,sourceHigh5,low5] at emission
    have currentSmall : columnSum d W 5≤2 := by omega
    have currentAd := canonical_admissible _ _ _ can
    have currentReverse6 := (folded_carry_transition (columnSum d W) W 5
      (by omega) currentAd.2.2.2.1).2
    rw [show W-1-5=W-6 from by omega,high5] at currentReverse6
    have currentBit6 := DecimalDigits.carry_bounded (columnSum d W) W
      currentAd.2.2.1 (W-6) (by omega)
    omega

#print axioms actual_fourteen_thirteen_five_four_zero_sixth_le_two
#print axioms refine_supplied_high_fifth_incoming

end P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth
