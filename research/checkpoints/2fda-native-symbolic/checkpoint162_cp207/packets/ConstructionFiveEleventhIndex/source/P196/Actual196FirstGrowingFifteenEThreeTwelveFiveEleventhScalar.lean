import P196.Agent104P620Witness.PrefixInverse

/-!
Correlated eleventh-column alternatives after the selected ninth value five.
The upper reverse-one alternative remains explicit. The separate low edge
records the exact source-nine ports needed by the complete-word obstruction.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem one_then_zero_reverse_bounds
    (i h ir hn : Nat) (hir : ir<2)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHr : carry h hn=0) :
    9≤i ∧ i≤14 ∧ h≤9 := by
  have hi : 9≤i ∧ i≤19 := by
    unfold carry at hIr
    omega
  have hh : h≤9 := by
    unfold carry at hHr
    omega
  by_cases hi9 : i=9
  · exact ⟨hi.1,by omega,hh⟩
  · have hi10 : 10≤i := by omega
    have hdiv : i/10=1 := by omega
    have hdivnext : (i+ir)/10=1 := hIr
    have hdecomp := Nat.mod_add_div i 10
    have hdecompnext := Nat.mod_add_div (i+ir) 10
    rw [hdiv] at hdecomp
    rw [hdivnext] at hdecompnext
    unfold lowDigit at hIH
    simp only [Nat.add_zero] at hIH
    exact ⟨hi.1,by omega,hh⟩

theorem five_upper_reverse_eleventh_cases
    (j i h jr jn ir hn : Nat)
    (hjlo : 2≤j) (hjhi : j≤13)
    (hjn : jn<2) (hir : ir<2)
    (hJr : carry j jn=jr)
    (hJI : i=lowDigit j 0+lowDigit 8 jr)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHr : carry h hn=0) :
    9≤i ∧ i≤14 ∧ h≤9 ∧
    ((2≤j ∧ j≤6 ∧ jr=0 ∧ i=j+8) ∨
     (10≤j ∧ j≤13 ∧ jr=1 ∧ i=j-1)) := by
  obtain ⟨hi9,hi14,hh9⟩ :=
    one_then_zero_reverse_bounds i h ir hn hir hIr hIH hHr
  have hjr : jr=0 ∨ jr=1 := by
    unfold carry at hJr
    omega
  refine ⟨hi9,hi14,hh9,?_⟩
  rcases hjr with hjr0 | hjr1
  · have hj10 : j<10 := by
      rw [hjr0] at hJr
      unfold carry at hJr
      omega
    have hmod : lowDigit j 0=j := by
      simpa only [lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt hj10
    have hi : i=j+8 := by
      rw [hmod,hjr0] at hJI
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hJI
    exact Or.inl ⟨hjlo,by omega,hjr0,hi⟩
  · have hj9 : 9≤j := by
      rw [hjr1] at hJr
      unfold carry at hJr
      omega
    have hj10 : 10≤j := by
      by_cases heq : j=9
      · have hi18 : i=18 := by
          simpa only [heq,hjr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hJI
        omega
      · omega
    have hdiv : j/10=1 := by omega
    have hdecomp := Nat.mod_add_div j 10
    rw [hdiv] at hdecomp
    have hmod : lowDigit j 0=j-10 := by
      unfold lowDigit
      simp only [Nat.add_zero]
      omega
    have hi : i=j-1 := by
      rw [hmod,hjr1] at hJI
      have hsum : i=(j-10)+9 := by
        simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hJI
      omega
    exact Or.inr ⟨hj10,hjhi,hjr1,hi⟩

theorem three_delay_low_edge_ports
    (q p z r : Nat) (hq : q<19) (hp : p<2) (hz : z<2)
    (hemit : 2=lowDigit q p+lowDigit (3+9*p) z)
    (hreverse : carry q r=z) :
    p=1 ∧ q=9 ∧ z=0 ∧ r=0 := by
  have hpCases : p=0 ∨ p=1 := by omega
  rcases hpCases with hp0 | hp1
  · have hdelay : lowDigit (3+9*p) z=3+z := by
      rw [hp0]
      unfold lowDigit
      omega
    rw [hdelay] at hemit
    omega
  · have hdelay : lowDigit (3+9*p) z=2+z := by
      rw [hp1]
      unfold lowDigit
      omega
    rw [hdelay] at hemit
    have hz0 : z=0 := by omega
    have hlow : lowDigit q 1=0 := by
      rw [hp1] at hemit
      omega
    have hq9 : q=9 := by
      unfold lowDigit at hlow
      omega
    have hr0 : r=0 := by
      rw [hq9,hz0] at hreverse
      unfold carry at hreverse
      omega
    exact ⟨hp1,hq9,hz0,hr0⟩

theorem three_delay_high_edge_ports
    (q p z r : Nat) (hq : q<19) (hp : p<2) (hz : z<2) (hr : r<2)
    (hemit : 13=lowDigit q p+lowDigit (3+9*p) z)
    (hreverse : carry q r=z) :
    p=0 ∧ q=9 ∧ z=1 ∧ r=1 := by
  have hpCases : p=0 ∨ p=1 := by omega
  have hlowBound : lowDigit q p<10 := Nat.mod_lt (q+p) (by decide)
  rcases hpCases with hp0 | hp1
  · have hdelay : lowDigit (3+9*p) z=3+z := by
      rw [hp0]
      unfold lowDigit
      omega
    rw [hdelay] at hemit
    have hz1 : z=1 := by omega
    have hlow : lowDigit q 0=9 := by
      rw [hp0] at hemit
      omega
    have hq9 : q=9 := by
      unfold lowDigit at hlow
      simp only [Nat.add_zero] at hlow
      omega
    have hr1 : r=1 := by
      rw [hq9,hz1] at hreverse
      unfold carry at hreverse
      omega
    exact ⟨hp0,hq9,hz1,hr1⟩
  · have hdelay : lowDigit (3+9*p) z=2+z := by
      rw [hp1]
      unfold lowDigit
      omega
    rw [hdelay] at hemit
    omega

#print axioms five_upper_reverse_eleventh_cases
#print axioms three_delay_low_edge_ports
#print axioms three_delay_high_edge_ports
end Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar
