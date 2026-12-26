import P196.Boundaries.V3Junctions.RefillDomain.GaugeInverse
import P196.DigitCarry.Charges.FoldedWordsMod11.Words

/-! Necessary actual phase4-to5-to0 production constraints for the entire
refill fibre. The normalization congruence is reused from the published
alternating-charge API. This supplies no recurrent source or LEFT closure. -/
namespace V3RefillCompatibility.ProducerGate
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources Agent2Exterior
open V3RefillDomain.GaugeInverse
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem norm_alias (R : List Nat) (e : Nat) :
    norm 10 R e=Agent2Exterior.normalize R e := by
  induction R generalizing e with
  | nil => rfl
  | cons x R ih => simp only [norm,Agent2Exterior.normalize,ih]

private theorem norm_charge (R : List Nat) (e : Nat) :
    (alternatingSum (norm 10 R e).1+paritySign R.length*((norm 10 R e).2 : Int))%11=
      (alternatingSum R+(e : Int))%11 := by
  simpa only [norm_alias] using normalize_alternating_mod11 R e

private theorem even_charge (t x : Nat) (S : List Nat)
    (ht : t%6=4) (hs : S.length=8) (hb : ∀ v ∈ S++[x], v≤18)
    (hp : capPort t (S++[x])=V (t+1)) :
    alternatingSum (capNext t (S++[x]))%11=0 := by
  have heven : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let e := capIn t (S++[x])
  let d := highCarry t (S++[x])
  let u := x/10
  have opposed := actual_opposed_inlet t (S++[x]) hb
  have he : e≤1 := opposed.2.1
  have hd1 : d≤1 := opposed.1
  have hed : e+d=1 := opposed.2.2
  have hx := hb x (by simp)
  have hS : ∀ v ∈ S, v≤18 := by intro v hv; exact hb v (by simp [hv])
  have hc := norm_carry_le_one 10 (by decide) S e hS he
  have hp' : evenRightPort t x (norm 10 S e).2=V (t+1) := by
    simpa [capPort,ho,List.reverse_append,e] using hp
  have ht0 := (even_right_port t x (norm 10 S e).2 heven hx hc).mp hp'
  have hcases : x=1 ∨ x=10 := by simpa [tailAllowed,ht] using ht0
  have hu : u≤1 := by dsimp [u]; omega
  have hxval : x=1+9*u := by rcases hcases with h | h <;> simp [u,h]
  have htail : (x+(norm 10 S e).2)/10=u := by
    change (x+(norm 10 S e).2)/10=x/10
    rcases hcases with h | h <;> rw [h] <;> omega
  have hlow : (norm 10 (S++[x]) e).2=u := by simp [norm_append,norm_cons,htail]
  have hhigh : (norm 10 S.reverse u).2=d := by
    simp [d,highCarry,List.reverse_append,norm_cons,hd,u]
  have hR : (S++[x]).length=9 := by simp [hs]
  have hL := norm_charge (S++[x]) e
  have hH := norm_charge S.reverse u
  simp only [hR,hlow,paritySign,Int.neg_neg,Int.neg_one_mul] at hL
  simp only [List.length_reverse,hs,hhigh,paritySign,Int.neg_neg,Int.one_mul] at hH
  have hSR : alternatingSum S.reverse = -alternatingSum S := by
    simp [alternatingSum_reverse,hs,paritySign]
  have hSX : alternatingSum (S++[x])=alternatingSum S+(x : Int) := by
    simp [alternatingSum_append,hs,paritySign,alternatingSum]
  rw [hSR] at hH
  rw [hSX] at hL
  have hcap : capNext t (S++[x])=capEven t S x e d := by
    simp [capNext,ho,List.reverse_append,e,d]
  have halt : alternatingSum (capNext t (S++[x]))=
      alternatingSum (norm 10 (S++[x]) e).1+9*(e : Int)+
        alternatingSum (norm 10 S.reverse u).1 := by
    rw [hcap]
    unfold capEven
    rw [alternatingSum_zip_add _ _ (by simp [norm_length])]
    simp only [alternatingSum,alternatingSum_reverse,norm_length,List.length_reverse,
      hs,paritySign,Int.neg_neg,Int.one_mul,hd,Nat.add_zero]
    have heq : 1-d=e := by omega
    rw [heq]
    dsimp only [u]
    simp only [Int.natCast_mul,Int.neg_one_mul,Int.neg_neg]
    omega
  rw [halt]
  omega

private theorem odd_charge (t : Nat) (R : List Nat)
    (ht : t%6=5) (hlen : R.length=9) (hb : ∀ v ∈ R, v≤18)
    (hp : capPort t R=V (t+1)) (hz : alternatingSum R%11=0) :
    alternatingSum (capNext t R)%11=1 := by
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  let e := capIn t R
  let d := highCarry t R
  have opposed := actual_opposed_inlet t R hb
  have he : e≤1 := opposed.2.1
  have hed : e+d=1 := opposed.2.2
  have hlo := norm_carry_le_one 10 (by decide) R e hb he
  have hp' : rightPort t (norm 10 R e).2=V (t+1) := by
    simpa only [capPort,ho,if_pos rfl] using hp
  have hl := (odd_port_arithmetic t _ 0 ho hlo (by decide)).2.mp hp'
  have hh : (norm 10 R.reverse 0).2=d := by simp [d,highCarry,hd]
  have hL := norm_charge R e
  have hH := norm_charge R.reverse 0
  simp only [hlen,hl,paritySign,Int.neg_neg,Int.natCast_zero,Int.mul_zero,Int.add_zero] at hL
  simp only [List.length_reverse,hlen,hh,paritySign,Int.neg_neg,Int.neg_one_mul,
    Int.natCast_zero,Int.add_zero] at hH
  have hR : alternatingSum R.reverse=alternatingSum R := by
    simp [alternatingSum_reverse,hlen,paritySign]
  rw [hR] at hH
  have halt : alternatingSum (capNext t R)=
      alternatingSum (norm 10 R e).1+alternatingSum (norm 10 R.reverse 0).1 := by
    simp only [capNext,if_pos ho,capOdd,e,hd]
    rw [alternatingSum_zip_add _ _ (by simp [norm_length])]
    simp [alternatingSum_reverse,norm_length,hlen,paritySign]
  rw [halt]
  omega

private theorem even_bounded (t : Nat) (R : List Nat) (he : t%2=0) :
    ∀ v ∈ capNext t R, v≤18 := by
  rw [even_cap_whole t R he]
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) R (capIn t R) v hv
    omega
  · intro v hv
    simp only [List.mem_cons,List.mem_reverse] at hv
    rcases hv with rfl | hv
    · have h : capIn t R≤1 := by unfold capIn; omega
      change 9*(1-highCarry t R)≤9
      omega
    · have h := norm_digit_lt 10 (by decide) R.reverse (rightCarry t) v hv
      omega

/-- An actual two-step producer with both original RIGHT ports must satisfy
this exact fibre charge gate. The previous generic normalization congruence
is the only modular input; no source return is postulated. -/
theorem two_step_fibre_residue (t a : Nat) (R : List Nat) (m : RefillGauge)
    (ht : t%6=4) (hR : ∀ v ∈ R, v≤18)
    (h0 : capPort t R=V (t+1))
    (h1 : capPort (t+1) (capNext t R)=V (t+2))
    (hret : capNext (t+1) (capNext t R)=gaugeRefillSource a m) :
    alternatingSum (gaugeRefillSource a m)%11=1 := by
  have he : t%2=0 := by omega
  have ht1 : (t+1)%6=5 := by omega
  have hlen : R.length=9 := by
    have h := congrArg List.length hret
    simpa [cap_length,gaugeRefillSource] using h
  have hlen1 : (capNext t R).length=9 := by rw [cap_length,hlen]
  have hb1 := even_bounded t R he
  have hz : alternatingSum (capNext t R)%11=0 := by
    cases hr : R.reverse with
    | nil => have hh : R=[] := by simpa using congrArg List.reverse hr
             simp [hh] at hlen
    | cons x S =>
      have hR0 : R=S.reverse++[x] := by simpa using congrArg List.reverse hr
      have hs : S.reverse.length=8 := by rw [hR0] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
      simpa only [hR0] using even_charge t x S.reverse ht hs (by simpa [←hR0] using hR)
        (by simpa [←hR0] using h0)
  rw [←hret]
  exact odd_charge (t+1) (capNext t R) ht1 hlen1 hb1 h1 hz

private theorem gauge_parity (m : RefillGauge) :
    1-g0 m=(m.k1.val+m.k3.val+m.k5.val+m.k7.val)%2 ∧
    g1 m=(m.k2.val+m.k4.val+m.k6.val+m.k8.val)%2 := by
  constructor
  · unfold g0 g2 g4 g6
    omega
  · unfold g1 g3 g5 g7
    omega

private theorem scalar_gate (a r E O : Nat)
    (ha : a≤7) (hr : r≤3) (hE : E≤4) (hO : O≤4)
    (hhead : a=2*r+O%2+E%2)
    (hmod : ((a : Int)+5+9*(E : Int)-9*(O : Int))%11=1) :
    (a=0 ∨ a=1 ∨ a=4 ∨ a=5) ∧ (r=0 ∨ r=2) := by
  let Z : Int := (a : Int)+5+9*(E : Int)-9*(O : Int)
  have hp : Z%2=1 := by dsimp [Z]; omega
  have hz : Z%22=1 := by change Z%11=1 at hmod; omega
  have hb : -31≤Z ∧ Z≤48 := by dsimp [Z]; omega
  have casesZ : Z= -21 ∨ Z=1 ∨ Z=23 ∨ Z=45 := by omega
  rcases casesZ with h | h | h | h
  all_goals dsimp [Z] at h; omega

/-- The entire two-step source family has only these entry-parameter and
leading-remainder possibilities. This is a necessary guard, not an existence
claim for any listed branch. Actual complete cap images and ports are retained. -/
theorem two_step_parameter_gate (t a : Nat) (R : List Nat) (m : RefillGauge)
    (ht : t%6=4) (ha : a≤7) (hR : ∀ v ∈ R, v≤18)
    (h0 : capPort t R=V (t+1))
    (h1 : capPort (t+1) (capNext t R)=V (t+2))
    (hret : capNext (t+1) (capNext t R)=gaugeRefillSource a m) :
    (a=0 ∨ a=1 ∨ a=4 ∨ a=5) ∧
    ∃ r, (r=0 ∨ r=2) ∧ a=2*r+(1-g0 m)+g1 m ∧ capNext t R=oddPreimage m r := by
  have he : t%2=0 := by omega
  have ht1 : (t+1)%6=5 := by omega
  obtain ⟨r,hr,har,hpre⟩ := odd_preimage_classification (t+1) a (capNext t R) m
    ht1 ha (even_bounded t R he) hret h1
  have hmod := two_step_fibre_residue t a R m ht hR h0 h1 hret
  have hpar := gauge_parity m
  let E := m.k2.val+m.k4.val+m.k6.val+m.k8.val
  let O := m.k1.val+m.k3.val+m.k5.val+m.k7.val
  have hE : E≤4 := by dsimp [E]; omega
  have hO : O≤4 := by dsimp [O]; omega
  have hh : a=2*r+O%2+E%2 := by simpa only [hpar.1,hpar.2] using har
  have hm : ((a : Int)+5+9*(E : Int)-9*(O : Int))%11=1 := by
    simp only [gaugeRefillSource,alternatingSum,Int.natCast_add,Int.natCast_mul,
      Int.sub_zero] at hmod
    dsimp only [E,O]
    simp only [Int.natCast_add]
    omega
  have hg := scalar_gate a r E O ha hr hE hO hh hm
  exact ⟨hg.1,r,hg.2,har,hpre⟩

#print axioms two_step_fibre_residue
#print axioms two_step_parameter_gate
end V3RefillCompatibility.ProducerGate
