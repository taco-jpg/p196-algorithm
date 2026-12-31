import P196.Agent104P620Witness.PrefixInverse

/-!
Local scalar consequences for the existing positive I16/I7=9 frame and an
explicit SAME-C successor chain. These implications do not supply an
original first-hit attachment. All reflected-port bounds remain explicit.
-/
namespace Actual196C2BOneJZeroPositiveBoundaryScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by
  omega

private theorem carry_large (x b : Nat)
    (hx : 10≤x) (hx' : x≤18) (hb : b≤1) :
    SevenColumn.carry x b=1 := by
  unfold SevenColumn.carry
  omega

private theorem carry_small (x b : Nat) (hx : x≤8) (hb : b≤1) :
    SevenColumn.carry x b=0 := by
  unfold SevenColumn.carry
  omega

private theorem carry_nine_one (b : Nat) (hb : b≤1)
    (h : SevenColumn.carry 9 b=1) : b=1 := by
  unfold SevenColumn.carry at h
  omega

private theorem ten_emission_bound (r y : Nat) (hr : r≤1)
    (hy : y=SevenColumn.lowDigit 10 0+SevenColumn.lowDigit 10 r) :
    y≤1 := by
  simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at hy
  omega

private theorem ten_eleven_emission_bound (x r y : Nat)
    (hx : x=10 ∨ x=11) (hr : r≤1)
    (hy : y=SevenColumn.lowDigit x 0+SevenColumn.lowDigit x r) :
    y≤3 := by
  rcases hx with hx | hx
  · subst x
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at hy
    omega
  · subst x
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at hy
    omega

private theorem small_emission_bound (x l r y : Nat)
    (hx : x≤3) (hl : l≤1) (hr : r≤1)
    (hy : y=SevenColumn.lowDigit x l+SevenColumn.lowDigit x r) :
    y≤8 := by
  unfold SevenColumn.lowDigit at hy
  omega

theorem positive_terminal_seventh_cases
    (delta e6 a6 p6 c6 e7 a7 p7 c7 er6 ar6 pr6 er7 ar7 pr7 ar8 pr8 : Nat)
    (hd : delta≤1) (her7 : er7≤1) (har7 : ar7≤1)
    (hpr7 : pr7≤1) (har8 : ar8≤1) (hpr8 : pr8≤1)
    (hE6 : e6=SevenColumn.lowDigit 16 0+SevenColumn.lowDigit 16 delta)
    (hEr6 : SevenColumn.carry e6 er7=er6)
    (hA6 : a6=SevenColumn.lowDigit e6 1+SevenColumn.lowDigit 16 er6)
    (hAr6 : SevenColumn.carry a6 ar7=ar6)
    (hP6 : p6=SevenColumn.lowDigit a6 0+SevenColumn.lowDigit 6 ar6)
    (hPr6 : SevenColumn.carry p6 pr7=pr6)
    (hC6 : c6=SevenColumn.lowDigit p6 1+SevenColumn.lowDigit 11 pr6)
    (hE7 : e7=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 delta)
    (hA7 : a7=SevenColumn.lowDigit e7 (SevenColumn.carry e6 1)+
      SevenColumn.lowDigit e6 er7)
    (hAr7 : SevenColumn.carry a7 ar8=ar7)
    (hP7 : p7=SevenColumn.lowDigit a7 (SevenColumn.carry a6 0)+
      SevenColumn.lowDigit a6 ar7)
    (hPr7 : SevenColumn.carry p7 pr8=pr7)
    (hC7 : c7=SevenColumn.lowDigit p7 (SevenColumn.carry p6 1)+
      SevenColumn.lowDigit p6 pr7) :
    (c6=9 ∧ (c7=10 ∨ c7=11)) ∨ c6=10 := by
  rcases bit_cases delta hd with hd0 | hd1
  · have he6 : e6=12 := by
      simpa only [hd0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE6
    have her6 : er6=1 := by
      rw [he6,carry_large 12 er7 (by decide) (by decide) her7] at hEr6
      exact hEr6.symm
    have ha6 : a6=10 := by
      simpa only [he6,her6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA6
    have har6 : ar6=1 := by
      rw [ha6,carry_large 10 ar7 (by decide) (by decide) har7] at hAr6
      exact hAr6.symm
    have hp6 : p6=7 := by
      simpa only [ha6,har6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP6
    have hpr6 : pr6=0 := by
      rw [hp6,carry_small 7 pr7 (by decide) hpr7] at hPr6
      exact hPr6.symm
    have hc6 : c6=9 := by
      simpa only [hp6,hpr6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC6
    have he7 : e7=9 := by
      simpa only [hd0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE7
    refine Or.inl ⟨hc6,?_⟩
    rcases bit_cases er7 her7 with he0 | he1
    · have ha7 : a7=2 := by
        simpa only [he7,he6,he0,SevenColumn.lowDigit,SevenColumn.carry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hA7
      have har0 : ar7=0 := by
        rw [ha7,carry_small 2 ar8 (by decide) har8] at hAr7
        exact hAr7.symm
      have hp7 : p7=3 := by
        simpa only [ha7,ha6,har0,SevenColumn.lowDigit,SevenColumn.carry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hP7
      have hpr0 : pr7=0 := by
        rw [hp7,carry_small 3 pr8 (by decide) hpr8] at hPr7
        exact hPr7.symm
      exact Or.inl (by
        simpa only [hp7,hp6,hpr0,SevenColumn.lowDigit,SevenColumn.carry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hC7)
    · have ha7 : a7=3 := by
        simpa only [he7,he6,he1,SevenColumn.lowDigit,SevenColumn.carry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hA7
      have har0 : ar7=0 := by
        rw [ha7,carry_small 3 ar8 (by decide) har8] at hAr7
        exact hAr7.symm
      have hp7 : p7=4 := by
        simpa only [ha7,ha6,har0,SevenColumn.lowDigit,SevenColumn.carry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hP7
      have hpr0 : pr7=0 := by
        rw [hp7,carry_small 4 pr8 (by decide) hpr8] at hPr7
        exact hPr7.symm
      exact Or.inr (by
        simpa only [hp7,hp6,hpr0,SevenColumn.lowDigit,SevenColumn.carry,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hC7)
  · have he6 : e6=13 := by
      simpa only [hd1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hE6
    have her6 : er6=1 := by
      rw [he6,carry_large 13 er7 (by decide) (by decide) her7] at hEr6
      exact hEr6.symm
    have ha6 : a6=11 := by
      simpa only [he6,her6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hA6
    have har6 : ar6=1 := by
      rw [ha6,carry_large 11 ar7 (by decide) (by decide) har7] at hAr6
      exact hAr6.symm
    have hp6 : p6=8 := by
      simpa only [ha6,har6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hP6
    have hpr6 : pr6=0 := by
      rw [hp6,carry_small 8 pr7 (by decide) hpr7] at hPr6
      exact hPr6.symm
    exact Or.inr (by
      simpa only [hp6,hpr6,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hC6)

theorem original_jzero_successor_sixth
    (c6 c7 b6 b7 d5 d6 d7 r5 s5 rc7 rc8 rb6 rb7 rb8 rd6 rd7 rd8 rr5 rr6 : Nat)
    (hc : (c6=9 ∧ (c7=10 ∨ c7=11)) ∨ c6=10)
    (hrc7 : rc7≤1) (hrc8 : rc8≤1) (hrb7 : rb7≤1) (hrb8 : rb8≤1)
    (hrd7 : rd7≤1) (hrd8 : rd8≤1) (hrr6 : rr6≤1)
    (hCr6 : SevenColumn.carry c6 rc7=1)
    (hB6 : b6=SevenColumn.lowDigit c6 0+SevenColumn.lowDigit c6 rc7)
    (hB7 : b7=SevenColumn.lowDigit c7 (SevenColumn.carry c6 0)+
      SevenColumn.lowDigit c7 rc8)
    (hBr6 : SevenColumn.carry b6 rb7=rb6)
    (hBr7 : SevenColumn.carry b7 rb8=rb7)
    (hD5 : d5=SevenColumn.lowDigit 15 1+SevenColumn.lowDigit 15 rb6)
    (hD6 : d6=SevenColumn.lowDigit b6 1+SevenColumn.lowDigit b6 rb7)
    (hD7 : d7=SevenColumn.lowDigit b7 (SevenColumn.carry b6 1)+
      SevenColumn.lowDigit b7 rb8)
    (hDr6 : SevenColumn.carry d6 rd7=rd6)
    (hDr7 : SevenColumn.carry d7 rd8=rd7)
    (hR5 : r5=SevenColumn.lowDigit d5 0+SevenColumn.lowDigit d5 rd6)
    (hRr5 : SevenColumn.carry r5 rr6=rr5)
    (hS5 : s5=SevenColumn.lowDigit r5 0+SevenColumn.lowDigit 4 rr5) :
    s5=6 := by
  have hports : rb6=0 ∧ rd6=0 := by
    rcases hc with ⟨hc6,hc7⟩ | hc6
    · have hrc1 : rc7=1 := carry_nine_one rc7 hrc7 (by simpa only [hc6] using hCr6)
      have hb6 : b6=9 := by
        simpa only [hc6,hrc1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB6
      have hb7 : b7≤3 := ten_eleven_emission_bound c7 rc8 b7 hc7 hrc8 (by
        simpa only [hc6,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hB7)
      have hrb0 : rb7=0 := by
        rw [carry_small b7 rb8 (by omega) hrb8] at hBr7
        exact hBr7.symm
      have hrb6 : rb6=0 := by
        simpa only [hb6,hrb0,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hBr6.symm
      have hd6 : d6=9 := by
        simpa only [hb6,hrb0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD6
      have hd7 : d7≤8 := small_emission_bound b7 1 rb8 d7 hb7 (by decide) hrb8 (by
        simpa only [hb6,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hD7)
      have hrd0 : rd7=0 := by
        rw [carry_small d7 rd8 hd7 hrd8] at hDr7
        exact hDr7.symm
      have hrd6 : rd6=0 := by
        simpa only [hd6,hrd0,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hDr6.symm
      exact ⟨hrb6,hrd6⟩
    · have hb6 : b6≤1 := ten_emission_bound rc7 b6 hrc7 (by simpa only [hc6] using hB6)
      have hrb6 : rb6=0 := by
        rw [carry_small b6 rb7 (by omega) hrb7] at hBr6
        exact hBr6.symm
      have hd6 : d6≤8 := small_emission_bound b6 1 rb7 d6 (by omega) (by decide) hrb7 hD6
      have hrd6 : rd6=0 := by
        rw [carry_small d6 rd7 hd6 hrd7] at hDr6
        exact hDr6.symm
      exact ⟨hrb6,hrd6⟩
  have hd5 : d5=11 := by
    simpa only [hports.1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD5
  have hr5 : r5=2 := by
    simpa only [hd5,hports.2,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hR5
  have hrr5 : rr5=0 := by
    rw [hr5,carry_small 2 rr6 (by decide) hrr6] at hRr5
    exact hRr5.symm
  simpa only [hr5,hrr5,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hS5

#print axioms positive_terminal_seventh_cases
#print axioms original_jzero_successor_sixth

end Actual196C2BOneJZeroPositiveBoundaryScalar
