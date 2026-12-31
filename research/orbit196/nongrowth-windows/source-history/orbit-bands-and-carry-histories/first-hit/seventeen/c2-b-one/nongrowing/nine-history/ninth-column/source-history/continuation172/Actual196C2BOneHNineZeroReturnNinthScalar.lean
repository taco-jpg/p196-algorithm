import Std

/-!
The ninth-column interval forced by the retained H9 zero-return ports.
This is a scalar implication for the SAME R -> H -> U -> Q -> P frames.
All reverse ports remain independent. No inverse table or actual entrance.
-/
namespace Actual196C2BOneHNineZeroReturnNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem two_nongrowing_ninth_interval
    (u q p un qn pn : Nat)
    (hun : un<2) (hqn : qn<2)
    (hu : (u+un)/10=0)
    (hq : (q+qn)/10=1)
    (hp : (p+pn)/10=0)
    (huq : q=u%10+(u+un)%10)
    (hqp : p=(q+1)%10+(q+qn)%10) :
    4≤u ∧ u≤7 ∧ 9≤q ∧ q≤14 ∧ p≤9 := by
  have hu10 : u<10 := by omega
  have hun10 : u+un<10 := by omega
  have hqvalue : q=2*u+un := by
    rw [Nat.mod_eq_of_lt hu10,Nat.mod_eq_of_lt hun10] at huq
    omega
  have hq9 : 9≤q := by omega
  have hq19 : q<19 := by omega
  have hp9 : p≤9 := by omega
  have hq14 : q≤14 := by
    by_cases hq10 : 10≤q
    · have hm1 : (q+1)%10=q+1-10 := by omega
      have hmn : (q+qn)%10=q+qn-10 := by omega
      rw [hm1,hmn] at hqp
      omega
    · omega
  exact ⟨by omega,by omega,hq9,hq14,hp9⟩

private theorem two_growing_ninth_interval
    (r h u rr rn hr hn : Nat)
    (hrange : r<19)
    (hrr : rr<2) (hrn : rn<2) (hhr : hr<2) (hhn : hn<2)
    (hrrule : (r+rn)/10=rr)
    (hhrule : (h+hn)/10=hr)
    (hrh : h=(r+1)%10+(11+rr)%10)
    (hhu : u=h%10+(1+hr)%10)
    (hul : 4≤u) (huh : u≤7) :
    hr=0 ∧ 3≤h ∧ h≤6 ∧ u=h+1 ∧
      ((1≤r ∧ r≤4) ∨ (10≤r ∧ r≤13)) := by
  have hdR : (11+rr)%10=1+rr := by omega
  have hdH : (1+hr)%10=1+hr := by omega
  rw [hdR] at hrh
  rw [hdH] at hhu
  have hh11 : h≤11 := by omega
  have hh8 : h≤8 := by
    by_cases hsmall : h≤8
    · exact hsmall
    · have hc : h=9 ∨ h=10 ∨ h=11 := by omega
      rcases hc with rfl | rfl | rfl <;>
        simp only [Nat.reduceMod] at hhu <;> omega
  have hhr0 : hr=0 := by omega
  have hh10 : h<10 := by omega
  rw [Nat.mod_eq_of_lt hh10,hhr0] at hhu
  have hhl : 3≤h := by omega
  have hhh : h≤6 := by omega
  have hrcases : (1≤r ∧ r≤4) ∨ (10≤r ∧ r≤13) := by
    by_cases hr8 : r≤8
    · have hrr0 : rr=0 := by omega
      have hr10 : r+1<10 := by omega
      rw [Nat.mod_eq_of_lt hr10,hrr0] at hrh
      exact Or.inl ⟨by omega,by omega⟩
    · have hr10 : 10≤r := by
        by_cases hr9 : r=9
        · rw [hr9] at hrh
          simp only [Nat.reduceAdd,Nat.reduceMod] at hrh
          omega
        · omega
      have hrr1 : rr=1 := by omega
      have hm : (r+1)%10=r+1-10 := by omega
      rw [hm,hrr1] at hrh
      exact Or.inr ⟨hr10,by omega⟩
  exact ⟨hhr0,hhl,hhh,by omega,hrcases⟩

theorem hnine_zero_return_ninth_ranges
    (r h u q p rr rn hr hn un qn pn : Nat)
    (hrange : r<19)
    (hrr : rr<2) (hrn : rn<2) (hhr : hr<2) (hhn : hn<2)
    (hun : un<2) (hqn : qn<2)
    (hrrule : (r+rn)/10=rr)
    (hhrule : (h+hn)/10=hr)
    (hurule : (u+un)/10=0)
    (hqrule : (q+qn)/10=1)
    (hprule : (p+pn)/10=0)
    (hrh : h=(r+1)%10+(11+rr)%10)
    (hhu : u=h%10+(1+hr)%10)
    (huq : q=u%10+(u+un)%10)
    (hqp : p=(q+1)%10+(q+qn)%10) :
    hr=0 ∧ 3≤h ∧ h≤6 ∧ u=h+1 ∧ 4≤u ∧ u≤7 ∧
      9≤q ∧ q≤14 ∧ p≤9 ∧
      ((1≤r ∧ r≤4) ∨ (10≤r ∧ r≤13)) := by
  obtain ⟨hul,huh,hql,hqh,hph⟩ :=
    two_nongrowing_ninth_interval u q p un qn pn
      hun hqn hurule hqrule hprule huq hqp
  obtain ⟨hhr0,hhl,hhh,huh1,hrcases⟩ :=
    two_growing_ninth_interval r h u rr rn hr hn
      hrange hrr hrn hhr hhn hrrule hhrule hrh hhu hul huh
  exact ⟨hhr0,hhl,hhh,huh1,hul,huh,hql,hqh,hph,hrcases⟩

#print axioms hnine_zero_return_ninth_ranges

end Actual196C2BOneHNineZeroReturnNinthScalar
