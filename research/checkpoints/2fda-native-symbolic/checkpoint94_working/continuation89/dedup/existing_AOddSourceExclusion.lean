import P196.Direct196Overflow.AOddSourceHistory
import P196.Direct196Overflow.AFourthColumnObstruction
import P196.Direct196Overflow.ReflectedANineEntrance

/-! Same-trajectory fourth-column exclusion; no free ports or completion. -/
namespace Direct196Overflow.AOddSourceExclusion
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open OverflowCarryNormalization NormalizationBridge
open AOddSourceHistory
set_option Elab.async false

private theorem prefix_congr (q r : Nat → Nat) (L : Nat)
    (hL : 3 ≤ L) (h : ∀ i, i < L → q i = r i) :
    wordPrefix q 3 = wordPrefix r 3 := by
  have he := Agent124.PrefixK.projectK_congr 3 q r L h
  simpa only [Agent124.PrefixK.projectK_long 3 q L hL,
    Agent124.PrefixK.projectK_long 3 r L hL] using he

/-- Five actual prior images exclude this prefix; parity is unrestricted. -/
theorem actual_16913_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,9,13]) : False := by
  obtain ⟨e1,e2,e3,e4,he1,he2,he3,he4,hg1,hg2,hg3,hg4,
      hp1,hp2,hp3,hp4,hs1,hs2,hs3,hs4⟩ :=
    previous_four_prefixes t L d (by omega) (by omega) hcan hp
  obtain ⟨e5,he5,hg5,hp5,hs5⟩ :=
    previous_tail_overflow (t - 4) L e4 (by omega) (by omega) he4 hp4
  rw [show (t - 4) - 1 = t - 5 by omega] at he5
  let q2 := columnSum e2 L
  let q3 := columnSum e3 L
  let q4 := columnSum e4 L
  let K := L - 1
  let q5 := columnSum e5 K
  have hK : 4 ≤ K := by dsimp only [K]; omega
  have ha2 : Admissible L q2 := canonical_admissible _ _ _ he2
  have ha3 : Admissible L q3 := canonical_admissible _ _ _ he3
  have ha4 : Admissible L q4 := canonical_admissible _ _ _ he4
  have ha5 : Admissible K q5 := canonical_admissible _ _ _ he5
  change DecimalDigits.carry q2 L = 0 at hg2
  change DecimalDigits.carry q3 L = 0 at hg3
  change DecimalDigits.carry q4 L = 0 at hg4
  change DecimalDigits.carry q5 K = 1 at hg5
  change (∀ i, i < L → nextColumns q2 L i = columnSum e1 L i) at hs2
  change (∀ i, i < L → nextColumns q3 L i = q2 i) at hs3
  change (∀ i, i < L → nextColumns q4 L i = q3 i) at hs4
  change (∀ i, i < L → nextColumns q5 K i = q4 i) at hs5
  have hnext4 : wordPrefix (nextColumns q4 L) 3 = front 3 :=
    (prefix_congr _ _ L (by omega) hs4).trans hp3
  have hnext3 : wordPrefix (nextColumns q3 L) 3 = front 2 :=
    (prefix_congr _ _ L (by omega) hs3).trans hp2
  have hnext2 : wordPrefix (nextColumns q2 L) 3 = front 1 :=
    (prefix_congr _ _ L (by omega) hs2).trans hp1
  have hports4 := forced_front_ports q4 L 3 ha4 (by omega) (by decide) hnext4
  have hports3 := forced_front_ports q3 L 2 ha3 (by omega) (by decide) hnext3
  have hports2 := forced_front_ports q2 L 1 ha2 (by omega) (by decide) hnext2
  have hlo4 : DecimalDigits.carry q4 3 = 1 := congrArg Prod.fst hports4
  have hhi4 : DecimalDigits.carry q4 (L - 3) = 0 := congrArg Prod.snd hports4
  have hlo3 : DecimalDigits.carry q3 3 = 0 := congrArg Prod.fst hports3
  have hhi3 : DecimalDigits.carry q3 (L - 3) = 0 := congrArg Prod.snd hports3
  have hhi2 : DecimalDigits.carry q2 (L - 3) = 0 := congrArg Prod.snd hports2
  change wordPrefix q5 3 = [10,9,2] at hp5
  have hq52 : q5 2 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q5 3 [10,9,2] hp5 2 (by decide)
  have heO := folded_emission_overflow q5 K 3 (by omega) hg5
  have hd := folded_delay_update q5 K 2 (by omega) ha5.2.2.2.1
  simp only [Nat.reduceAdd,show K - 1 - 2 = K - 3 by omega] at hd
  rw [hd,hq52] at heO
  have hb := DecimalDigits.carry_bounded q5 K ha5.2.2.1 (K - 3) (by omega)
  have hm : (2 + DecimalDigits.carry q5 (K - 3)) % 10 =
      2 + DecimalDigits.carry q5 (K - 3) := Nat.mod_eq_of_lt (by omega)
  have hx : 2 ≤ q4 3 := by
    calc
      2 ≤ (q5 3 + DecimalDigits.carry q5 3) % 10 +
          (2 + DecimalDigits.carry q5 (K - 3)) % 10 := by
        rw [hm]
        omega
      _ = nextColumns q5 K 3 := heO.symm
      _ = q4 3 := hs5 3 (by omega)
  have hind : L - 1 - 3 = L - 4 := by omega
  have hc4 := (folded_carry_transition q4 L 3 (by omega) ha4.2.2.2.1).2
  have hc3 := (folded_carry_transition q3 L 3 (by omega) ha3.2.2.2.1).2
  have hc2 := (folded_carry_transition q2 L 3 (by omega) ha2.2.2.2.1).2
  rw [hhi4,hind] at hc4
  rw [hhi3,hind] at hc3
  rw [hhi2,hind] at hc2
  have he4 := folded_emission_no_overflow q4 L 3 (by omega) ha4.2.2.2.1 hg4
  have he3 := folded_emission_no_overflow q3 L 3 (by omega) ha3.2.2.2.1 hg3
  rw [hlo4,hind] at he4
  rw [hlo3,hind,Nat.add_zero] at he3
  exact AFourthColumnObstruction.three_zero_high_stages_impossible
    (q4 3) (q3 3) (q2 3)
    (DecimalDigits.carry q4 (L - 4))
    (DecimalDigits.carry q3 (L - 4))
    (DecimalDigits.carry q2 (L - 4))
    hx hc4.symm ((hs4 3 (by omega)).symm.trans he4)
    hc3.symm ((hs3 3 (by omega)).symm.trans he3) hc2.symm

/-- Exclude the complete-A first-hit contract in its explicit late guarded
range; coverage of other palindrome cases is not asserted. -/
theorem first_hit_full_A_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) : False := by
  obtain ⟨hodd,e,u,f,he,hce,hu,hup,haccept,hword,hf,hW,hg,hprod,hprefix⟩ :=
    ReflectedANineEntrance.first_hit_full_A_guarded_prefix t m d ht hm hcan hp hfirst
  exact actual_16913_impossible (t - 4) (m + 4) f (by omega) (by omega) hf hprefix

#print axioms actual_16913_impossible
#print axioms first_hit_full_A_impossible
end Direct196Overflow.AOddSourceExclusion
