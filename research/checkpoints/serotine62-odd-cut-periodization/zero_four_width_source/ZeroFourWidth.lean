import P196.Actual196NongrowthAdjacency.ZeroFourFifth

/-! Source only. Short physical widths in the same zero-four history. -/
namespace P196.Actual196NongrowthAdjacency.ZeroFourWidth
open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem small_carry (x c : Nat) (hx : x ≤ 7) (hc : c ≤ 1) :
    (x+c)/10 = 0 := by omega
private theorem middle_carry (x c : Nat) (hlo : 10 ≤ x) (hhi : x ≤ 17)
    (hc : c ≤ 1) : (x+c)/10 = 1 := by omega

private theorem width_nine
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K)
    (p0 : P 0 = 10) (p2 : P 2 = 13) (p3 : P 3 = 9)
    (p4 : P 4 ∈ [5,6,7]) : 9 ≤ K := by
  have hb : 5 ≤ P 4 ∧ P 4 ≤ 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p4
    rcases p4 with h | h | h <;> omega
  have hk : K=4 ∨ K=5 ∨ K=6 ∨ K=7 ∨ K=8 ∨ 9≤K := by omega
  rcases hk with h | h | h | h | h | h
  · have hs := hP.2.2.2.1 0 (by omega : 0<K)
    have he : P 0 = P 3 := by simpa only [h] using hs
    omega
  · have hs := hP.2.2.2.1 0 (by omega : 0<K)
    have he : P 0 = P 4 := by simpa only [h] using hs
    omega
  · have hs := hP.2.2.2.1 2 (by omega : 2<K)
    have he : P 2 = P 3 := by simpa only [h] using hs
    omega
  · have hs := hP.2.2.2.1 2 (by omega : 2<K)
    have he : P 2 = P 4 := by simpa only [h] using hs
    omega
  · have hs := hP.2.2.2.1 3 (by omega : 3<K)
    have he : P 3 = P 4 := by simpa only [h] using hs
    omega
  · exact h

private theorem predecessor_center
    (P : Nat → Nat) (hP : Admissible 10 P) (hg : carry P 10=1)
    (hp4 : P 4 ≤ 7) : nextColumns P 10 5 = P 4+P 4 := by
  have hp5 : P 5=P 4 := by
    have hs := hP.2.2.2.1 4 (by decide : 4<10)
    exact hs.symm
  have low5 : carry P 5=0 := by
    change (P 4+carry P 4)/10=0
    exact small_carry _ _ hp4 (carry_bounded P 10 hP.2.2.1 4 (by decide))
  have hpmod : P 4%10=P 4 := Nat.mod_eq_of_lt (by omega)
  have hd := folded_delay_update P 10 4 (by decide) hP.2.2.2.1
  change extended P 10 5 = (P 4+carry P 5)%10 at hd
  rw [low5, Nat.add_zero, hpmod] at hd
  have he := folded_emission_overflow P 10 5 (by decide) hg
  change nextColumns P 10 5 = (P 5+carry P 5)%10+extended P 10 5 at he
  simpa only [hp5, low5, Nat.add_zero, hpmod, hd] using he

private theorem width_ten_row_impossible
    (U : Nat → Nat) (hU : Admissible 10 U)
    (hcU : carry U 10=0) (u3 : U 3=3) :
    ((U 4,carry U 5,carry (T U 10) 5,carry (R U 10) 5)=(15,0,1,1) ∨
     (U 4,carry U 5,carry (T U 10) 5,carry (R U 10) 5)=(16,1,0,0) ∨
     (U 4,carry U 5,carry (T U 10) 5,carry (R U 10) 5)=(17,0,0,1)) → False := by
  intro hCases
  have hT : Admissible 10 (T U 10) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U 10 hU
  have low4 : carry U 4=0 := by
    change (U 3+carry U 3)/10=0
    exact small_carry _ _ (by omega) (carry_bounded U 10 hU.2.2.1 3 (by decide))
  have ub4 := carry_bounded U 10 hU.2.2.1 4 (by decide : 4≤10)
  have tb4 := carry_bounded (T U 10) 10 hT.2.2.1 4 (by decide : 4≤10)
  rcases hCases with h | h | h
  · have hp : U 4=15 ∧ carry U 5=0 ∧ carry (T U 10) 5=1 ∧ carry (R U 10) 5=1 := by
      simpa only [Prod.mk.injEq] using h
    have hc : carry U 5=1 := by
      change (U 4+carry U 4)/10=1
      exact middle_carry _ _ (by omega) (by omega) ub4
    omega
  · have hp : U 4=16 ∧ carry U 5=1 ∧ carry (T U 10) 5=0 ∧ carry (R U 10) 5=0 := by
      simpa only [Prod.mk.injEq] using h
    have he := folded_emission_no_overflow U 10 4 (by decide) hU.2.2.2.1 hcU
    change T U 10 4 = (U 4+carry U 4)%10+(U 4+carry U 5)%10 at he
    rw [hp.1, low4, hp.2.1] at he
    have t4 : T U 10 4=13 := he
    have hc : carry (T U 10) 5=1 := by
      change (T U 10 4+carry (T U 10) 4)/10=1
      exact middle_carry _ _ (by omega) (by omega) tb4
    omega
  · have hp : U 4=17 ∧ carry U 5=0 ∧ carry (T U 10) 5=0 ∧ carry (R U 10) 5=1 := by
      simpa only [Prod.mk.injEq] using h
    have hc : carry U 5=1 := by
      change (U 4+carry U 4)/10=1
      exact middle_carry _ _ (by omega) (by omega) ub4
    omega

private theorem width_eleven_row_impossible
    (P : Nat → Nat) (hP : Admissible 10 P) (hg : carry P 10=1) :
    let U := nextColumns P 10
    carry U 11=0 → carry (T U 11) 11=0 → U 3=3 →
    ((P 4,U 4,carry U 6,carry (T U 11) 6,carry (R U 11) 6)=(5,15,0,1,1) ∨
     (P 4,U 4,carry U 6,carry (T U 11) 6,carry (R U 11) 6)=(6,16,1,0,0) ∨
     (P 4,U 4,carry U 6,carry (T U 11) 6,carry (R U 11) 6)=(7,17,0,0,1)) → False := by
  dsimp only
  intro hcU hcT u3 hCases
  let U := nextColumns P 10
  have hU : Admissible 11 U := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next P 10 hP
  have hT : Admissible 11 (T U 11) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U 11 hU
  have hR : Admissible 11 (R U 11) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U 11) 11 hT
  have ub3 := carry_bounded U 11 hU.2.2.1 3 (by decide : 3≤11)
  have ub5 := carry_bounded U 11 hU.2.2.1 5 (by decide : 5≤11)
  have tb4 := carry_bounded (T U 11) 11 hT.2.2.1 4 (by decide : 4≤11)
  have rb5 := carry_bounded (R U 11) 11 hR.2.2.1 5 (by decide : 5≤11)
  have low4 : carry U 4=0 := by
    change (U 3+carry U 3)/10=0
    exact small_carry _ _ (by omega) ub3
  rcases hCases with h | h | h
  · have hp : P 4=5 ∧ U 4=15 ∧ carry U 6=0 ∧ carry (T U 11) 6=1 ∧ carry (R U 11) 6=1 := by
      simpa only [Prod.mk.injEq] using h
    have u5 : U 5=10 := by
      have he := predecessor_center P hP hg (by omega)
      simpa only [hp.1] using he
    have hc : carry U 6=1 := by
      change (U 5+carry U 5)/10=1
      exact middle_carry _ _ (by omega) (by omega) ub5
    omega
  · have hp : P 4=6 ∧ U 4=16 ∧ carry U 6=1 ∧ carry (T U 11) 6=0 ∧ carry (R U 11) 6=0 := by
      simpa only [Prod.mk.injEq] using h
    have u5 : U 5=12 := by
      have he := predecessor_center P hP hg (by omega)
      simpa only [hp.1] using he
    have low5 : carry U 5=1 := by
      change (U 4+carry U 4)/10=1
      rw [hp.2.1, low4]
    have et4 := folded_emission_no_overflow U 11 4 (by decide) hU.2.2.2.1 hcU
    change T U 11 4 = (U 4+carry U 4)%10+(U 4+carry U 6)%10 at et4
    rw [hp.2.1, low4, hp.2.2.1] at et4
    have t4 : T U 11 4=13 := et4
    have tLow5 : carry (T U 11) 5=1 := by
      change (T U 11 4+carry (T U 11) 4)/10=1
      exact middle_carry _ _ (by omega) (by omega) tb4
    have et5 := folded_emission_no_overflow U 11 5 (by decide) hU.2.2.2.1 hcU
    change T U 11 5 = (U 5+carry U 5)%10+(U 5+carry U 5)%10 at et5
    rw [u5, low5] at et5
    have t5 : T U 11 5=6 := et5
    have er5 := folded_emission_no_overflow (T U 11) 11 5 (by decide) hT.2.2.2.1 hcT
    change R U 11 5 = (T U 11 5+carry (T U 11) 5)%10+(T U 11 5+carry (T U 11) 5)%10 at er5
    rw [t5, tLow5] at er5
    have r5 : R U 11 5=14 := er5
    have hc : carry (R U 11) 6=1 := by
      change (R U 11 5+carry (R U 11) 5)/10=1
      exact middle_carry _ _ (by omega) (by omega) rb5
    omega
  · have hp : P 4=7 ∧ U 4=17 ∧ carry U 6=0 ∧ carry (T U 11) 6=0 ∧ carry (R U 11) 6=1 := by
      simpa only [Prod.mk.injEq] using h
    have u5 : U 5=14 := by
      have he := predecessor_center P hP hg (by omega)
      simpa only [hp.1] using he
    have hc : carry U 6=1 := by
      change (U 5+carry U 5)/10=1
      exact middle_carry _ _ (by omega) (by omega) ub5
    omega

theorem same_history_width_ge_eleven
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K) :
    let U := nextColumns P K
    let L := nextWidth P K
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    11 ≤ K := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  let U := nextColumns P K
  let L := nextWidth P K
  have hcu : carry U L=0 := hcU
  have hct : carry (T U L) L=0 := hcT
  have hUd : Admissible L U := NormalizationBridge.admissible_next P K hP
  obtain ⟨hg, p0, _, p2, p3, _, hOld⟩ :=
    ZeroFourWithPredecessor.same_history_with_predecessor P K hP hK
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have u3 : U 3=3 := congrArg Prod.fst hOld
  obtain ⟨_, hcases⟩ := ZeroFourFifth.same_history_fifth P K hP hK
    hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  change
    (P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))=(5,15,4,0,1,1) ∨
    (P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))=(6,16,13,1,0,0) ∨
    (P 4,U 4,Q U L 4,carry U (L-5),carry (T U L) (L-5),carry (R U L) (L-5))=(7,17,18,0,0,1) at hcases
  have hp4 : P 4 ∈ [5,6,7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hcases with h | h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (Or.inl (congrArg Prod.fst h))
    · exact Or.inr (Or.inr (congrArg Prod.fst h))
  have hk9 := width_nine P K hP hK p0 p2 p3 hp4
  have hw : L=K+1 := by
    simp only [L, nextWidth, hg, Nat.one_ne_zero, if_false]
  have hk : K=9 ∨ K=10 ∨ 11≤K := by omega
  rcases hk with h9 | h10 | h11
  · have hl : L=10 := by omega
    have hs :
        (U 4,carry U 5,carry (T U 10) 5,carry (R U 10) 5)=(15,0,1,1) ∨
        (U 4,carry U 5,carry (T U 10) 5,carry (R U 10) 5)=(16,1,0,0) ∨
        (U 4,carry U 5,carry (T U 10) 5,carry (R U 10) 5)=(17,0,0,1) := by
      rcases hcases with h | h | h
      · left
        have he := congrArg (fun v : Nat×Nat×Nat×Nat×Nat×Nat =>
          (v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2)) h
        simpa only [hl] using he
      · right; left
        have he := congrArg (fun v : Nat×Nat×Nat×Nat×Nat×Nat =>
          (v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2)) h
        simpa only [hl] using he
      · right; right
        have he := congrArg (fun v : Nat×Nat×Nat×Nat×Nat×Nat =>
          (v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2)) h
        simpa only [hl] using he
    exact False.elim (width_ten_row_impossible U
      (by simpa only [hl] using hUd) (by simpa only [hl] using hcu) u3 hs)
  · have hl : L=11 := by omega
    have hs :
        (P 4,U 4,carry U 6,carry (T U 11) 6,carry (R U 11) 6)=(5,15,0,1,1) ∨
        (P 4,U 4,carry U 6,carry (T U 11) 6,carry (R U 11) 6)=(6,16,1,0,0) ∨
        (P 4,U 4,carry U 6,carry (T U 11) 6,carry (R U 11) 6)=(7,17,0,0,1) := by
      rcases hcases with h | h | h
      · left
        have he := congrArg (fun v : Nat×Nat×Nat×Nat×Nat×Nat =>
          (v.1,v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2)) h
        simpa only [hl] using he
      · right; left
        have he := congrArg (fun v : Nat×Nat×Nat×Nat×Nat×Nat =>
          (v.1,v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2)) h
        simpa only [hl] using he
      · right; right
        have he := congrArg (fun v : Nat×Nat×Nat×Nat×Nat×Nat =>
          (v.1,v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2)) h
        simpa only [hl] using he
    have hb := width_eleven_row_impossible P
      (by simpa only [h10] using hP) (by simpa only [h10] using hg)
      (by simpa only [U, h10, hl] using hcu)
      (by simpa only [U, h10, hl] using hct)
      (by simpa only [U, h10] using u3)
      (by simpa only [U, h10] using hs)
    exact False.elim hb
  · exact h11

#print axioms same_history_width_ge_eleven
end P196.Actual196NongrowthAdjacency.ZeroFourWidth
