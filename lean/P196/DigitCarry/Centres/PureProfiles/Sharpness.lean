import P196.DigitCarry.Centres.PureProfiles.FirstExit

namespace PaperPureProfiles

open Agent422BaseDigits

def sharpLow (b : Nat) : Nat := if b=2^ceilingLog2 b then 2 else 1

theorem ceiling_at_least_two (b : Nat) (hb : 3≤b) : 2≤ceilingLog2 b := by
  have h := (ceilingLog2_spec b (by omega)).1
  by_cases he : ceilingLog2 b≤1
  · have hp := Nat.pow_le_pow_right (by decide : 0<2) he
    simp only [Nat.pow_one] at hp
    omega
  · omega

/-- The paper's two explicit choices attain a strict final threshold:
c=1 outside powers of two, c=2 at powers of two. -/
theorem sharp_parameters (b : Nat) (hb : 3≤b) :
    0<sharpLow b ∧ sharpLow b<b-1 ∧
      (∀ t, t<ceilingLog2 b-1 → 2^t*(sharpLow b+1)<b) ∧
      b<2^(ceilingLog2 b-1)*(sharpLow b+1) := by
  let K:=ceilingLog2 b
  have hK : 2≤K := ceiling_at_least_two b hb
  obtain ⟨hupper,hminimum⟩ := ceilingLog2_spec b (by omega)
  change b≤2^K at hupper
  have hind : K-1+1=K := by omega
  have hpow : 2^(K-1)*2=2^K := by
    rw [←Nat.pow_succ]
    exact congrArg (fun n : Nat => 2^n) (by omega)
  by_cases hp : b=2^K
  · have hc : sharpLow b=2 := by
      change (if b=2^K then 2 else 1)=2
      simp only [hp,if_true]
    have hfour : b=2^(K-2)*4 := by
      calc
        b=2^K := hp
        _=2^(K-2+2) := by congr 1; omega
        _=2^(K-2)*4 := by rw [Nat.pow_add]
    have hpositive : 0<2^(K-2) := Nat.pow_pos (by decide)
    rw [hc]
    simp only [Nat.reduceAdd]
    refine ⟨by omega,by omega,?_,?_⟩
    · intro t ht
      have hle : t≤K-2 := by change t<K-1 at ht; omega
      have he := Nat.pow_le_pow_right (by decide : 0<2) hle
      have hmul := Nat.mul_le_mul_right 3 he
      omega
    · change b<2^(K-1)*3
      have he : 0<2^(K-1) := Nat.pow_pos (by decide)
      omega
  · have hc : sharpLow b=1 := by
      change (if b=2^K then 2 else 1)=1
      simp only [hp,if_false]
    rw [hc]
    simp only [Nat.reduceAdd]
    refine ⟨by decide,by omega,?_,?_⟩
    · intro t ht
      have he := hminimum (t+1) (by change t<K-1 at ht; dsimp [K] at *; omega)
      simpa only [Nat.pow_succ] using he
    · change b<2^(K-1)*2
      omega

/-- Units-first digits of the paper's four-digit witness [c,B,B-c,0]. -/
def witnessDigits (b c : Nat) : Nat → Nat
  | 0 => 0
  | 1 => b-1-c
  | 2 => b-1
  | _ => c

theorem witness_canonical (b c : Nat) (hb : 3≤b) (hc : 0<c) (hclow : c<b-1) :
    Canonical b (value b (witnessDigits b c) 4) (witnessDigits b c) 4 := by
  refine ⟨by decide,?_,?_,rfl⟩
  · intro i hi
    have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases he with rfl | rfl | rfl | rfl <;> simp only [witnessDigits] <;> omega
  · simpa only [Nat.reduceSub,witnessDigits] using hc

theorem witness_profile (b c : Nat) (hc : c<b-1) :
    ∀ i, i<4 → columnSum (witnessDigits b c) 4 i=pattern c (2*(b-1)-c) i := by
  intro i hi
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [columnSum,reflected,witnessDigits,pattern] <;> omega

def sharpSeed (b : Nat) : Nat := value b (witnessDigits b (sharpLow b)) 4

theorem sharp_seed_positive (b : Nat) (hb : 3≤b) : 0<sharpSeed b := by
  have hc := (sharp_parameters b hb).1
  unfold sharpSeed
  apply value_positive b (by omega) (witnessDigits b (sharpLow b)) 4 (by decide)
  simpa only [Nat.reduceSub,witnessDigits] using hc

theorem sharp_seed_canonical (b : Nat) (hb : 3≤b) :
    Canonical b (sharpSeed b) (witnessDigits b (sharpLow b)) 4 :=
  witness_canonical b (sharpLow b) hb (sharp_parameters b hb).1 (sharp_parameters b hb).2.1

/-- The universal upper bound is attained by a concrete canonical four-digit
seed in every base b≥3, on the actual full-word pair dynamics. -/
theorem sharp_first_exit (b : Nat) (hb : 3≤b) :
    FirstExit b (columnSum (witnessDigits b (sharpLow b)) 4) 4 (ceilingLog2 b) := by
  obtain ⟨hc,hclow,hbefore,hcut⟩ := sharp_parameters b hb
  have hp := pureWith_of_low_pattern b 4 (sharpLow b)
    (columnSum (witnessDigits b (sharpLow b)) 4) (by decide) (by decide) hc hclow
    (witness_profile b (sharpLow b) hclow)
  have hK := ceiling_at_least_two b hb
  have h := first_exit_formula b 4 (sharpLow b) (ceilingLog2 b-1)
    (columnSum (witnessDigits b (sharpLow b)) 4) (by omega) hp (by decide)
    (witness_profile b (sharpLow b) hclow) (by omega) hbefore (by omega)
  have hne : ¬2^(ceilingLog2 b-1)*(sharpLow b+1)=b := by omega
  have he : ceilingLog2 b-1+1=ceilingLog2 b := by omega
  simpa only [hne,if_false,he] using h

/-- Sharpness is an ordinary integer-orbit assertion, not merely a symbolic
word path: every pre-exit state has its canonical pure profile, and the exact
threshold state has its canonical nonpure profile. -/
theorem ordinary_sharpness (b : Nat) (hb : 3≤b) :
    (∀ t, t<ceilingLog2 b → ∃ d L,
      Canonical b (orbit b (by omega) (sharpSeed b) t) d L ∧ Pure b L (columnSum d L)) ∧
    (∃ d L, Canonical b (orbit b (by omega) (sharpSeed b) (ceilingLog2 b)) d L ∧
      ¬ Pure b L (columnSum d L)) := by
  have hfirst := sharp_first_exit b hb
  have hcan := sharp_seed_canonical b hb
  let q:=columnSum (witnessDigits b (sharpLow b)) 4
  constructor
  · intro t ht
    have hp := hfirst.1 t ht
    obtain ⟨e,he,hr⟩ := iter_representation b (by omega) (sharpSeed b)
      (witnessDigits b (sharpLow b)) q 4 t hcan (fun _ _ => rfl)
    refine ⟨e,(iterPairs b q 4 t).1,he,?_⟩
    exact pure_congr b _ (iterPairs b q 4 t).2 (columnSum e _) hp
      (fun i hi => (hr i hi).symm)
  · obtain ⟨e,he,hr⟩ := iter_representation b (by omega) (sharpSeed b)
      (witnessDigits b (sharpLow b)) q 4 (ceilingLog2 b) hcan (fun _ _ => rfl)
    refine ⟨e,(iterPairs b q 4 (ceilingLog2 b)).1,he,?_⟩
    intro hp
    exact hfirst.2 (pure_congr b _ (columnSum e _) (iterPairs b q 4 (ceilingLog2 b)).2 hp hr)

theorem decimal_sharp_seed : sharpSeed 10=1980 := by
  have hc : sharpLow 10=1 := by
    unfold sharpLow
    rw [decimal_ceiling]
    decide
  unfold sharpSeed
  rw [hc]
  decide

end PaperPureProfiles
