import P196.NeutralNineCap.AlternatingOverflowElevenDescent

/-! Fifty-one original alternating clocks exclude initial second11:
the actual third coefficient would undergo nineteen strict decreases. -/
namespace NeutralNineCap.AlternatingOverflowFiniteElevenExclusion
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow
open NeutralNineCap.AlternatingOverflowSecondCoefficient
open NeutralNineCap.AlternatingOverflowElevenDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem iterPairs_shift (L : Nat) (q : Nat→Nat) (s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t=iterPairs q L (s+t) := by
  induction t with
  | zero => simp only [iterPairs,Nat.add_zero]
  | succ t ih =>
    rw [Nat.add_succ]
    exact congrArg (fun z : Nat×(Nat→Nat) =>
      (nextWidth z.2 z.1,nextColumns z.2 z.1)) ih

theorem fifty_one_clocks_exclude_second_eleven
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<51→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    q 1≠11 := by
  intro hstart
  let b : Nat→Nat := fun n => (iterPairs q L (2*n)).2 1
  let a : Nat→Nat := fun n => (iterPairs q L (2*n)).2 2
  have shifted (n i : Nat) (hn : n≤20) (hi : i<11) :
      carry (iterPairs (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1 i).2
        (iterPairs (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1 i).1=i%2 := by
    rw [iterPairs_shift]
    have h := hclock (2*n+i) (by omega)
    simpa [Nat.add_mod,Nat.mul_mod] using h
  have edgeAt (n : Nat) (hn : n≤20) : SecondEdge (b n) (b (n+1)) := by
    have he := eleven_clocks_force_second_edge
      (iterPairs q L (2*n)).1 (iterPairs q L (2*n)).2
      (CarryHistory.iterPairs_admissible q L (2*n) hAd)
      (fun i hi => shifted n i hn hi)
    have ht : 2*n+2=2*(n+1) := by omega
    simpa only [iterPairs_shift,ht] using he
  have ten_le (n : Nat) (hn : n≤20) : 10≤b n := by
    have he := edgeAt n hn
    unfold SecondEdge at he
    omega
  have fixed (n : Nat) : n≤19→b n=11 := by
    induction n with
    | zero =>
      intro _
      simpa only [Nat.mul_zero,iterPairs] using hstart
    | succ n ih =>
      intro hn
      have hn0 : n≤19 := by omega
      have hprev := ih hn0
      have e0 := edgeAt n (by omega)
      have e1 : SecondEdge (b (n+1)) (b (n+2)) := edgeAt (n+1) (by omega)
      have e2 := ten_le (n+2) (by omega)
      unfold SecondEdge at e0 e1
      omega
  have hhead0 := nine_clock_values_force_initial_pair L q hAd
    (hclock 0 (by decide)) (hclock 1 (by decide)) (hclock 2 (by decide))
    (hclock 3 (by decide)) (hclock 4 (by decide)) (hclock 5 (by decide))
    (hclock 6 (by decide)) (hclock 7 (by decide)) (hclock 8 (by decide))
  have hL : 3≤L := by
    by_cases h : 3≤L
    · exact h
    · have hpos := hAd.1
      have hcases : L=1 ∨ L=2 := by omega
      rcases hcases with h1|h2
      · have hz : carry q (L-1)=0 := by rw [h1]; rfl
        have hh := hhead0.2.2
        omega
      · have hs := hAd.2.2.2.1 0 hpos
        have he : q 0=q 1 := by
          simpa only [h2,Nat.sub_zero,Nat.reduceSub] using hs
        have hh := hhead0.1
        omega
  have ha0 : a 0≤18 := by
    simpa only [Nat.mul_zero,iterPairs] using hAd.2.2.1 2 (by omega)
  have decrease (n : Nat) (hn : n<19) : a (n+1)<a n := by
    let S := iterPairs q L (2*n)
    have hS : Admissible S.1 S.2 := CarryHistory.iterPairs_admissible q L (2*n) hAd
    have hp := nine_clock_values_force_initial_pair S.1 S.2 hS
      (shifted n 0 (by omega) (by decide)) (shifted n 1 (by omega) (by decide))
      (shifted n 2 (by omega) (by decide)) (shifted n 3 (by omega) (by decide))
      (shifted n 4 (by omega) (by decide)) (shifted n 5 (by omega) (by decide))
      (shifted n 6 (by omega) (by decide)) (shifted n 7 (by omega) (by decide))
      (shifted n 8 (by omega) (by decide))
    have hf : carry S.2 S.1=0 := shifted n 0 (by omega) (by decide)
    have hw : nextWidth S.2 S.1=S.1 := by simp only [nextWidth,hf,ite_true]
    have hg : carry (nextColumns S.2 S.1) S.1=1 := by
      have h1 := shifted n 1 (by omega) (by decide)
      change carry (nextColumns S.2 S.1) (nextWidth S.2 S.1)=1 at h1
      simpa only [hw] using h1
    have ht : 2*n+2=2*(n+1) := by omega
    have hi : iterPairs S.2 S.1 2=iterPairs q L (2*(n+1)) := by
      simpa only [ht] using iterPairs_shift L q (2*n) 2
    have hnext1 : nextColumns (nextColumns S.2 S.1) S.1 1=11 := by
      have he := congrArg (fun z : Nat×(Nat→Nat) => z.2 1) hi
      have hh := he.trans (fixed (n+1) (by omega))
      simpa only [iterPairs,hw] using hh
    have hd := actual_eleven_pair_third_descent S.1 S.2 hS hp.1
      (fixed n (by omega)) hp.2.2 hf hg hnext1
    have he := congrArg (fun z : Nat×(Nat→Nat) => z.2 2) hi
    have he' : nextColumns (nextColumns S.2 S.1) S.1 2=a (n+1) := by
      simpa only [iterPairs,hw] using he
    change a (n+1)<S.2 2
    rw [←he']
    exact hd
  have bound (n : Nat) : n≤19→a n+n≤a 0 := by
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have hb := ih (by omega)
      have hd := decrease n (by omega)
      omega
  have hb := bound 19 (by decide)
  omega

theorem infinite_alternation_second_ne_eleven
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    q 1≠11 :=
  fifty_one_clocks_exclude_second_eleven L q hAd (fun i _ => hclock i)

#print axioms fifty_one_clocks_exclude_second_eleven
#print axioms infinite_alternation_second_ne_eleven
end NeutralNineCap.AlternatingOverflowFiniteElevenExclusion
