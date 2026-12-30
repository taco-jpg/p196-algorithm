import P196.Actual196C2BZeroEmittedWindow

/-!
The SAME seventh-column maps exclude the remaining simultaneous-one pair.
The old ordinary-word restriction is retained in its complete frame.
All four other original carry tuples remain. The four frame utilities are
exact renamed private copies from accepted BZeroSixths source 2b3290.
No earlier actual entrance, width, age or independent source bit is chosen.
-/
namespace Actual196C2BZeroComplementaryPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196C2BZeroEmittedWindowScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem cp_prefix_four
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩

private theorem cp_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem cp_growing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem cp_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem seventh_one_one_forces_upper
    (v u q r h a nu nq nr nh na rho alpha : Nat)
    (hnu : nu<2) (hnq : nq<2) (hnr : nr<2)
    (hnh : nh<2) (hna : na<2)
    (hvu : u=SevenColumn.lowDigit v 1+SevenColumn.lowDigit 9 1)
    (hu : SevenColumn.carry u nu=1)
    (huq : q=SevenColumn.lowDigit u 0+SevenColumn.lowDigit u nu)
    (hq : SevenColumn.carry q nq=1)
    (hqr : r=SevenColumn.lowDigit q 0+SevenColumn.lowDigit q nq)
    (hr : SevenColumn.carry r nr=0)
    (hrh : h=SevenColumn.lowDigit r 0+SevenColumn.lowDigit r nr)
    (hh : SevenColumn.carry h nh=rho)
    (hha : a=SevenColumn.lowDigit h 1+SevenColumn.lowDigit 15 rho)
    (ha : SevenColumn.carry a na=alpha) : alpha=1 := by
  have hu9 : u=9 := by
    simp only [SevenColumn.lowDigit,SevenColumn.carry] at hvu hu
    omega
  have hnu1 : nu=1 := by
    simp only [hu9,SevenColumn.carry] at hu
    omega
  have hq9 : q=9 := by
    simpa only [hu9,hnu1,SevenColumn.lowDigit] using huq
  have hnq1 : nq=1 := by
    simp only [hq9,SevenColumn.carry] at hq
    omega
  have hr9 : r=9 := by
    simpa only [hq9,hnq1,SevenColumn.lowDigit] using hqr
  have hnr0 : nr=0 := by
    simp only [hr9,SevenColumn.carry] at hr
    omega
  have hh18 : h=18 := by
    simpa only [hr9,hnr0,SevenColumn.lowDigit] using hrh
  have hrho1 : rho=1 := by
    simp only [hh18,SevenColumn.carry] at hh
    omega
  have ha15 : a=15 := by
    simpa only [hh18,hrho1,SevenColumn.lowDigit] using hha
  simp only [ha15,SevenColumn.carry] at ha
  omega

theorem emitted_one_one_impossible
    (K V J L : Nat) (hV : 7≤V) (hJ : 7≤J)
    (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (hv : Admissible V v) (hu : Admissible J u)
    (hq : Admissible J q) (hr : Admissible J r)
    (hh : Admissible J h) (ha : Admissible L a) (hf : Admissible L f)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hone : u 5=1) (hupper : DecimalDigits.carry u (J-6)=1) : False := by
  have _retained_hVJ := hVJ
  have _retained_hJ := hJ
  have hnext : DecimalDigits.carry q (J-6)=1 ∧
      DecimalDigits.carry r (J-6)=0 := by
    rcases word.ports with ⟨hd0,_he1,_hk0,_hl1⟩ |
      ⟨_hd1,he0,_⟩ | ⟨_hd1,_he1,hk1,hl0⟩
    · omega
    · omega
    · exact ⟨hk1,hl0⟩
  obtain ⟨delta,epsilon,kappa,lam,_hd,_he,_hk,_hl,_hpositive,hu5,hur6,hqr6,hrr6,
    hq5,hr5,hh5,ha5⟩ := word.previous.residual
  have hd1 : delta=1 := by omega
  have he1 : epsilon=1 := by omega
  have hk1 : kappa=1 := by omega
  have hl0 : lam=0 := by omega
  have hq5exact : q 5=3 := by omega
  have hr5exact : r 5=7 := by omega
  have hh5exact : h 5=15 := by omega
  have hhr6 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-6) (by omega)
  have hht5 := cp_reverse h J 5 hh (by omega)
  rw [hh5exact] at hht5
  have hhrev5 : DecimalDigits.carry h (J-5)=1 := by
    simp only [SevenColumn.carry,Nat.reduceAdd] at hht5
    omega
  have ha5exact : a 5=14 := by
    rw [hh5exact,hhrev5] at ha5
    omega
  have hfrev5 : DecimalDigits.carry f (L-5)=0 := by
    rcases word.fifth_cases with ⟨_halpha,ha9,_⟩ |
      ⟨_halpha,hbeta,_heta,_hp3,_hp4,_hcases⟩
    · omega
    · exact hbeta
  obtain ⟨_ha2,_ha3,_hac3,hac4⟩ := cp_prefix_four a 1 4 12 15 hap
  change DecimalDigits.carry a 4=1 at hac4
  have hac5 : DecimalDigits.carry a 5=1 := by
    change (a 4+DecimalDigits.carry a 4)/10=1
    rw [word.previous.fourth_fifth,hac4]
  have har6 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-6) (by omega)
  have hfr6 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-6) (by omega)
  have hao5 := cp_nongrowing a L 5 ha (by omega) han
  change nextColumns a L 5=SevenColumn.lowDigit (a 5) (DecimalDigits.carry a 5)+
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a (L-6)) at hao5
  rw [haf 5 (by omega),ha5exact,hac5] at hao5
  have hft5 := cp_reverse f L 5 hf (by omega)
  rw [hfrev5] at hft5
  have harev6zero : DecimalDigits.carry a (L-6)=0 := by
    simp only [SevenColumn.lowDigit] at hao5
    simp only [SevenColumn.carry] at hft5
    omega
  obtain ⟨d0,_e0,_hd0,_he0,hup,_hvr5,hvr6,_hur5,_hur6,_hports⟩ := frame.residual
  have hu5d := congrArg (fun xs : List Nat => xs.getD 5 0) hup
  change u 5=d0 at hu5d
  have hvrev6 : DecimalDigits.carry v (V-6)=1 := by omega
  have hu4 := congrArg (fun xs : List Nat => xs.getD 4 0) hup
  change u 4=3 at hu4
  have hup4 : wordPrefix u 4=[1,6,14,11] := by
    have h0 := congrArg (fun xs : List Nat => xs.take 4) hup
    change wordPrefix u 4=[1,6,14,11] at h0
    exact h0
  obtain ⟨_hu2,_hu3,_huc3,huc4⟩ := cp_prefix_four u 1 6 14 11 hup4
  obtain ⟨_hq2,_hq3,_hqc3,hqc4⟩ := cp_prefix_four q 2 13 9 3 hqp
  obtain ⟨_hr2,_hr3,_hrc3,hrc4⟩ := cp_prefix_four r 5 6 9 7 hrp
  obtain ⟨_hh2,_hh3,_hhc3,hhc4⟩ := cp_prefix_four h 10 12 18 15 hhp
  change DecimalDigits.carry u 4=1 at huc4
  change DecimalDigits.carry q 4=0 at hqc4
  change DecimalDigits.carry r 4=0 at hrc4
  change DecimalDigits.carry h 4=1 at hhc4
  have huc6 : DecimalDigits.carry u 6=0 := by
    change SevenColumn.carry (u 5) (SevenColumn.carry (u 4)
      (DecimalDigits.carry u 4))=0
    rw [hone,hu4,huc4]
    decide
  have hqc6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (SevenColumn.carry (q 4)
      (DecimalDigits.carry q 4))=0
    rw [hq5exact,word.previous.first_fifth,hqc4]
    decide
  have hrc6 : DecimalDigits.carry r 6=0 := by
    change SevenColumn.carry (r 5) (SevenColumn.carry (r 4)
      (DecimalDigits.carry r 4))=0
    rw [hr5exact,word.previous.second_fifth,hrc4]
    decide
  have hhc6 : DecimalDigits.carry h 6=1 := by
    change SevenColumn.carry (h 5) (SevenColumn.carry (h 4)
      (DecimalDigits.carry h 4))=1
    rw [hh5exact,word.previous.third_fifth,hhc4]
    decide
  have hv5 := congrArg (fun xs : List Nat => xs.getD 5 0) frame.growing_prefix
  change v 5=9 at hv5
  have hvo6 := cp_growing v V 6 hv (by omega) (by decide) hvg
  change nextColumns v V 6=SevenColumn.lowDigit (v 6) (DecimalDigits.carry v 6)+
    SevenColumn.lowDigit (v 5) (DecimalDigits.carry v (V-6)) at hvo6
  rw [hvu 6 (by omega),frame.growing_lower_six,hv5,hvrev6] at hvo6
  have huo6 := cp_nongrowing u J 6 hu (by omega) hun
  change nextColumns u J 6=SevenColumn.lowDigit (u 6) (DecimalDigits.carry u 6)+
    SevenColumn.lowDigit (u 6) (DecimalDigits.carry u (J-7)) at huo6
  rw [huq 6 (by omega),huc6] at huo6
  have hqo6 := cp_nongrowing q J 6 hq (by omega) hqn
  change nextColumns q J 6=SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q (J-7)) at hqo6
  rw [hqr 6 (by omega),hqc6] at hqo6
  have hro6 := cp_nongrowing r J 6 hr (by omega) hrn
  change nextColumns r J 6=SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 6) (DecimalDigits.carry r (J-7)) at hro6
  rw [hrh 6 (by omega),hrc6] at hro6
  have hho6 := cp_growing h J 6 hh (by omega) (by decide) hhg
  change nextColumns h J 6=SevenColumn.lowDigit (h 6) (DecimalDigits.carry h 6)+
    SevenColumn.lowDigit (h 5) (DecimalDigits.carry h (J-6)) at hho6
  rw [hha 6 (by omega),hhc6,hh5exact] at hho6
  have hut6 := cp_reverse u J 6 hu (by omega)
  have hqt6 := cp_reverse q J 6 hq (by omega)
  have hrt6 := cp_reverse r J 6 hr (by omega)
  have hht6 := cp_reverse h J 6 hh (by omega)
  have hat6 := cp_reverse a L 6 ha (by omega)
  rw [hupper] at hut6
  rw [hnext.1] at hqt6
  rw [hnext.2] at hrt6
  have hur7 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-7) (by omega)
  have hqr7 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-7) (by omega)
  have hrr7 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-7) (by omega)
  have hhr7 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-7) (by omega)
  have har7 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-7) (by omega)
  have honeupper := seventh_one_one_forces_upper (v 6) (u 6) (q 6) (r 6) (h 6) (a 6)
    (DecimalDigits.carry u (J-7)) (DecimalDigits.carry q (J-7))
    (DecimalDigits.carry r (J-7)) (DecimalDigits.carry h (J-7))
    (DecimalDigits.carry a (L-7)) (DecimalDigits.carry h (J-6))
    (DecimalDigits.carry a (L-6))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hvo6 hut6 huo6 hqt6 hqo6 hrt6 hro6 hht6 hho6 hat6
  omega

def EmittedComplementaryPortCases (delta epsilon kappa lam : Nat) : Prop :=
  (delta=0 ∧ epsilon=1 ∧ kappa=0 ∧ lam=1) ∨
  (delta=1 ∧ epsilon=0 ∧
    ((kappa=0 ∧ lam=1) ∨ (kappa=1 ∧ (lam=0 ∨ lam=1))))

theorem emitted_four_port_cases
    (K V J L : Nat) (hV : 7≤V) (hJ : 7≤J)
    (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (hv : Admissible V v) (hu : Admissible J u)
    (hq : Admissible J q) (hr : Admissible J r)
    (hh : Admissible J h) (ha : Admissible L a) (hf : Admissible L f)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i) :
    EmittedComplementaryPortCases (u 5) (DecimalDigits.carry u (J-6))
      (DecimalDigits.carry q (J-6)) (DecimalDigits.carry r (J-6)) := by
  rcases word.ports with hzero | honezero | honeone
  · exact Or.inl hzero
  · exact Or.inr honezero
  · exact False.elim (emitted_one_one_impossible K V J L hV hJ hVJ hJL
      w z y bd v u q r h a f e p frame word hv hu hq hr hh ha hf hqp hrp hhp hap
      hvg hun hqn hrn hhg han hvu huq hqr hrh hha haf honeone.1 honeone.2.1)

#print axioms emitted_one_one_impossible
#print axioms emitted_four_port_cases

end Actual196C2BZeroComplementaryPorts
