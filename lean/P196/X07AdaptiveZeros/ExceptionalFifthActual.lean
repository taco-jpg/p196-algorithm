import P196.X07AdaptiveZeros.ExceptionalFifthTrace
import P196.X07AdaptiveZeros.ExceptionalFifthBoundary

/-! Actual physical centre and whole-word positivity for the exceptional
fifth-predecessor Route branch. No closing carry is freely supplied. -/
namespace X07AdaptiveZeros.ExceptionalFifth
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open RegularInverseLanguage N152CarrySeparation.NeutralRunInverse
set_option Elab.async false

private theorem odd_pair_data (q u : Nat → Nat) (s : Nat)
    (ha : Admissible (2*s+3) q)
    (he : u=nextColumns q (2*s+3)) (hg : carry q (2*s+3)=0) :
    let a := q s
    let m := q (s+1)
    let l := carry q s
    let j := (m+(a+l)/10)/10
    carry q (2*s+3-s)=(a+j)/10 ∧
      u s=(a+l)%10+(a+j)%10 ∧
      u (s+1)=2*((m+(a+l)/10)%10) := by
  have hs : q (s+2)=q s := by
    have h := ha.2.2.2.1 (s+2) (by omega)
    simpa only [show 2*s+3-1-(s+2)=s by omega] using h
  refine ⟨?_,?_,?_⟩
  · dsimp only
    rw [show 2*s+3-s=(s+2)+1 by omega,carry,hs]
    rfl
  · dsimp only
    rw [he,folded_emission_no_overflow q (2*s+3) s (by omega) ha.2.2.2.1 hg,
      show 2*s+3-1-s=s+2 by omega]
    rfl
  · dsimp only
    have hm := odd_center_no_overflow q (s+1)
      (by simpa only [show 2*(s+1)+1=2*s+3 by omega] using hg)
    rw [show 2*(s+1)+1=2*s+3 by omega,←he] at hm
    exact hm

theorem actual_centre
    (q5 q4 q3 q2 : Nat → Nat) (L M s phase : Nat)
    (hs : 2≤s) (hL : L=2*s+2) (hM : M=2*s+3)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (hg5 : carry q5 L=1) (hg4 : carry q4 M=0) (hg3 : carry q3 M=0)
    (hend : (phase=1 ∧ q2 s=14 ∧ q2 (s+1)=8) ∨
      (phase=2 ∧ q2 s=13 ∧ q2 (s+1)=18)) :
    Centre (stateAt q5 q4 q3 L M s phase) (q5 s) := by
  subst L
  subst M
  let z := stateAt q5 q4 q3 (2*s+2) (2*s+3) s phase
  have hc := actual_cell q5 q4 q3 q2 (2*s+2) (2*s+3) s phase
    (by omega) ha5 ha4 ha3 he4 he3 he2 hg5 hg4 hg3 (by omega) (by omega)
  have ha4value : fourth z (q5 s)=q4 s := hc.1
  have hmirror : q5 (s+1)=q5 s := by
    have h := ha5.2.2.2.1 (s+1) (by omega)
    simpa only [show 2*s+2-1-(s+1)=s by omega] using h
  have hmid4 : middle4 z (q5 s)=q4 (s+1) := by
    have hm := even_center_overflow q5 (s+1)
      (by simpa only [show 2*(s+1)=2*s+2 by omega] using hg5)
    rw [show 2*(s+1)=2*s+2 by omega,←he4] at hm
    have hext : extended q5 (2*s+2) (s+1)=
        (q5 s+(q5 s+carry q5 s)/10)%10 := by
      rw [extended,if_pos (by omega),output,hmirror]
      rfl
    rw [hext] at hm
    exact hm.symm
  have hhigh5 : z.high5=(q5 s+(q5 s+z.low5)/10)/10 := by
    change carry q5 (2*s+2-s)=(q5 s+(q5 s+carry q5 s)/10)/10
    rw [show 2*s+2-s=(s+1)+1 by omega,carry,hmirror]
    rfl
  have h4 := odd_pair_data q4 q3 s ha4 he3 hg4
  have hj4 : inner4 z (q5 s)=
      (q4 (s+1)+(q4 s+carry q4 s)/10)/10 := by
    unfold inner4
    rw [hmid4,ha4value]
    rfl
  have ha3value : near3 z (q5 s)=q3 s := by
    unfold near3 third
    rw [ha4value,hj4]
    exact h4.2.1.symm
  have hmid3 : middle3 z (q5 s)=q3 (s+1) := by
    unfold middle3
    rw [hmid4,ha4value]
    exact h4.2.2.symm
  have h3 := odd_pair_data q3 q2 s ha3 he2 hg3
  have hj3 : inner3 z (q5 s)=
      (q3 (s+1)+(q3 s+carry q3 s)/10)/10 := by
    unfold inner3
    rw [hmid3,ha3value]
    rfl
  have ha2value : near2 z (q5 s)=q2 s := by
    unfold near2
    rw [ha3value,hj3]
    exact h3.2.1.symm
  have hmid2 : middle2 z (q5 s)=q2 (s+1) := by
    unfold middle2
    rw [hmid3,ha3value]
    exact h3.2.2.symm
  change Centre z (q5 s)
  refine ⟨hhigh5,?_,?_,?_⟩
  · rw [ha4value,hj4]
    exact h4.1
  · rw [ha3value,hj3]
    exact h3.1
  · change (phase=1 ∧ near2 z (q5 s)=14 ∧ middle2 z (q5 s)=8) ∨
      (phase=2 ∧ near2 z (q5 s)=13 ∧ middle2 z (q5 s)=18)
    rw [ha2value,hmid2]
    exact hend

theorem actual_route_positive
    (q5 q4 q3 q2 : Nat → Nat) (L M s phase : Nat)
    (hs : 2≤s) (hL : L=2*s+2) (hM : M=2*s+3)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (hg5 : carry q5 L=1) (hg4 : carry q4 M=0) (hg3 : carry q3 M=0)
    (hsecond : 0<q5 1)
    (hstart : Reach (stateAt q5 q4 q3 L M 2 1))
    (hr : Route 1 (interval q2 2 (s-2)) phase)
    (hend : (phase=1 ∧ q2 s=14 ∧ q2 (s+1)=8) ∨
      (phase=2 ∧ q2 s=13 ∧ q2 (s+1)=18)) :
    Good (stateAt q5 q4 q3 L M 2 1) ∧
      ∀ i, i<L → 0<q5 i := by
  have ht := actual_route_trace q5 q4 q3 q2 L M 2 (s-2) 1 phase
    (by omega) ha5 ha4 ha3 he4 he3 he2 hg5 hg4 hg3
    (by decide) (by omega) hr hstart
  rw [show 2+(s-2)=s by omega] at ht
  have hc := actual_centre q5 q4 q3 q2 L M s phase hs hL hM
    ha5 ha4 ha3 he4 he3 he2 hg5 hg4 hg3 hend
  have hm := ExceptionalFifth.centre (stateAt q5 q4 q3 L M s phase)
    (q5 s) ht.1 (ha5.2.2.1 s (by omega)) hc
  have hback := ht.2 hm.1
  have hhalf : ∀ i, i≤s → 0<q5 i := by
    intro i hi
    by_cases hi0 : i=0
    · simpa only [hi0] using ha5.2.1
    by_cases hi1 : i=1
    · simpa only [hi1] using hsecond
    by_cases hic : i=s
    · simpa only [hic] using hm.2
    exact hback.2 i (by omega) (by omega)
  refine ⟨hback.1,?_⟩
  intro i hi
  by_cases hlo : i≤s
  · exact hhalf i hlo
  · rw [ha5.2.2.2.1 i hi]
    exact hhalf (L-1-i) (by omega)

/-- Actual prefixes supply the initial ports. Productive completion also
refines the fifth predecessor's prefix to exactly [10,14]. -/
theorem source_data_of_exceptional_route
    (q5 q4 q3 q2 : Nat → Nat) (L M s phase : Nat)
    (hs : 2≤s) (hL : L=2*s+2) (hM : M=2*s+3)
    (ha5 : Admissible L q5) (ha4 : Admissible M q4) (ha3 : Admissible M q3)
    (he4 : q4=nextColumns q5 L) (he3 : q3=nextColumns q4 M)
    (he2 : q2=nextColumns q3 M)
    (h40 : q4 0=1) (h41 : q4 1=6)
    (h30 : q3 0=2) (h31 : q3 1=12)
    (h20 : q2 0=5) (h21 : q2 1=4)
    (hr : Route 1 (interval q2 2 (s-2)) phase)
    (hend : (phase=1 ∧ q2 s=14 ∧ q2 (s+1)=8) ∨
      (phase=2 ∧ q2 s=13 ∧ q2 (s+1)=18)) :
    q5 0=10 ∧ q5 1=14 ∧ carry q5 (L-2)=0 ∧
      ∀ i, i<L → 0<q5 i := by
  obtain ⟨h50,h51,hg5,hl5⟩ :=
    ExceptionalFifthBoundary.actual_fifth_boundary q5 L ha5 (by omega)
      (by rw [←he4]; exact h40) (by rw [←he4]; exact h41)
  obtain ⟨hl4,hh4,hg4⟩ :=
    ExceptionalFifthBoundary.actual_one_six_to_two_twelve_ports q4 M ha4
      (by omega) h40 h41
      (by rw [←he3]; exact h30) (by rw [←he3]; exact h31)
  obtain ⟨hl3,hh3,hg3⟩ :=
    ExceptionalFifthBoundary.actual_two_twelve_to_five_four_ports q3 M ha3
      (by omega) h30 h31
      (by rw [←he2]; exact h20) (by rw [←he2]; exact h21)
  have hh5 := carry_bounded q5 L ha5.2.2.1 (L-2) (by omega)
  have hstate : stateAt q5 q4 q3 L M 2 1=
      ⟨1,1,0,0,0,q5 1,(q5 1+1)/10,carry q5 (L-2)⟩ := by
    simp only [stateAt,hl3,hh3,hl4,hh4,hl5,Nat.reduceSub]
  have hstart : Reach (stateAt q5 q4 q3 L M 2 1) := by
    rw [hstate]
    exact start_reach (q5 1) (carry q5 (L-2)) h51 hh5
  have hp := actual_route_positive q5 q4 q3 q2 L M s phase hs hL hM
    ha5 ha4 ha3 he4 he3 he2 hg5 hg4 hg3 (by omega) hstart hr hend
  have hgood := hp.1
  rw [hstate] at hgood
  have hexact := start_good (q5 1) (carry q5 (L-2)) h51 hh5 hgood
  exact ⟨h50,hexact.1,hexact.2,hp.2⟩

#print axioms actual_centre
#print axioms actual_route_positive
#print axioms source_data_of_exceptional_route
end X07AdaptiveZeros.ExceptionalFifth
