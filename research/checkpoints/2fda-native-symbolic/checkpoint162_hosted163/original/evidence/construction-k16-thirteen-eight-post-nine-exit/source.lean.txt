import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction

/-!
The SAME k=16/contact13/I17=8 arm contains the real I18=4 source-nine
continuation. Its next common-nine interval is finite and exits at 10 or14.
The complete old word and actual histories are retained. This does not
exclude the whole k=16 arm.

The prior common-nine finite-induction/terminal-reflection pattern, the
unchanged incoming J setup, and accepted growing balance/bounds are reused
with no independent arithmetic credit. The post-contact ports differ from
the original common-nine ports, so the new port transport is checked here.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def PostContactNinePorts (L k : Nat) (I H G F E : Nat → Nat) : Prop :=
  DecimalDigits.carry I k=0 ∧ DecimalDigits.carry H k=1 ∧
  DecimalDigits.carry G k=1 ∧ DecimalDigits.carry F k=1 ∧
  DecimalDigits.carry I (L-k)=1 ∧ DecimalDigits.carry H (L-k)=0 ∧
  DecimalDigits.carry G (L-k)=0 ∧ DecimalDigits.carry F (L-k)=0 ∧
  DecimalDigits.carry E (L-k)=0

private def MiddleBase (k : Nat) (j : Nat → Nat) : Prop :=
  ∃ A p, (A=1 ∨ A=8) ∧ p<2 ∧
    j (k-1)=A+9*p ∧ DecimalDigits.carry j k=p

private theorem middle_base_reverse
    (A p z : Nat) (hA : A=1 ∨ A=8) (hp : p<2) (hz : z<2) :
    SevenColumn.carry (A+9*p) z=p := by
  have hp' : p=0 ∨ p=1 := by omega
  rcases hA with rfl | rfl <;> rcases hp' with rfl | rfl
  all_goals
    unfold SevenColumn.carry
    omega

private theorem post_values_scalar
    (i h g f bi bh bg bf : Nat)
    (hi : i<19) (hbi : bi<2) (hbh : bh<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg) :
    i=9 ∨ i=10 ∨ i=12 ∨ i=14 := by
  have hi9 : 9≤i := by unfold SevenColumn.carry at ri; omega
  by_cases hiNine : i=9
  · exact Or.inl hiNine
  · have hi10 : 10≤i := by omega
    have hi20 : i+bi<20 := by omega
    have him0 : SevenColumn.lowDigit i 0=i-10 := by
      unfold SevenColumn.lowDigit
      omega
    have himb : SevenColumn.lowDigit i bi=i-10+bi := by
      unfold SevenColumn.lowDigit
      omega
    rw [him0,himb] at ih
    have hh10 : h+bh<10 := by unfold SevenColumn.carry at rh; omega
    have hg10 : g+bg<10 := by unfold SevenColumn.carry at rg; omega
    have hf10 : f+bf<10 := by unfold SevenColumn.carry at rf; omega
    by_cases hh9 : h=9
    · have hi14 : i=14 := by omega
      exact Or.inr (Or.inr (Or.inr hi14))
    · have hh1 : h+1<10 := by omega
      have hhm1 : SevenColumn.lowDigit h 1=h+1 := Nat.mod_eq_of_lt hh1
      have hhmb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hh10
      rw [hhm1,hhmb] at hg
      by_cases hg9 : g=9
      · have hi12 : i=12 := by omega
        exact Or.inr (Or.inr (Or.inl hi12))
      · have hg1 : g+1<10 := by omega
        have hgm1 : SevenColumn.lowDigit g 1=g+1 := Nat.mod_eq_of_lt hg1
        have hgmb : SevenColumn.lowDigit g bg=g+bg := Nat.mod_eq_of_lt hg10
        rw [hgm1,hgmb] at gf
        have hiTen : i=10 := by omega
        exact Or.inr (Or.inl hiTen)

private theorem post_twelve_scalar
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 12 0+SevenColumn.lowDigit 12 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    h=4 ∧ g=9 ∧ f=9 ∧ e=9 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0 ∧ be=0 := by
  have h12b : SevenColumn.lowDigit 12 bi=2+bi := by
    unfold SevenColumn.lowDigit
    omega
  have h12z : SevenColumn.lowDigit 12 0=2 := by decide
  rw [h12z,h12b] at ih
  have hh1 : h+1<10 := by omega
  have hh10 : h+bh<10 := by unfold SevenColumn.carry at rh; omega
  have hg10 : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  have hhm1 : SevenColumn.lowDigit h 1=h+1 := Nat.mod_eq_of_lt hh1
  have hhmb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hh10
  rw [hhm1,hhmb] at hg
  have hh4 : h=4 := by omega
  have hi0 : bi=0 := by omega
  have hh0 : bh=0 := by omega
  have hg9 : g=9 := by omega
  have hg0 : bg=0 := by omega
  have hf9 : f=9 := by simpa only [hg9,hg0,SevenColumn.lowDigit] using gf
  have hf0 : bf=0 := by
    rw [hf9] at rf
    unfold SevenColumn.carry at rf
    omega
  have he9 : e=9 := by simpa only [hf9,hf0,SevenColumn.lowDigit] using fe
  have he0 : be=0 := by
    rw [he9] at re
    unfold SevenColumn.carry at re
    omega
  exact ⟨hh4,hg9,hf9,he9,hi0,hh0,hg0,hf0,he0⟩

private theorem after_twelve_small
    (i h g bi bh bg : Nat)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh) :
    i≤1 := by
  have hi10 : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hh10 : h+bh<10 := by unfold SevenColumn.carry at rh; omega
  have hg10 : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  by_cases hi9 : i=9
  · have hbi0 : bi=0 := by omega
    have hh9 : h=9 := by simpa only [hi9,hbi0,SevenColumn.lowDigit] using ih
    have hbh0 : bh=0 := by omega
    have hg18 : g=18 := by simpa only [hh9,hbh0,SevenColumn.lowDigit] using hg
    omega
  · have hi1 : i+1<10 := by omega
    have him1 : SevenColumn.lowDigit i 1=i+1 := Nat.mod_eq_of_lt hi1
    have himb : SevenColumn.lowDigit i bi=i+bi := Nat.mod_eq_of_lt hi10
    have hhz : h<10 := by omega
    have hhm0 : SevenColumn.lowDigit h 0=h := by
      simpa only [SevenColumn.lowDigit,Nat.add_zero] using (Nat.mod_eq_of_lt hhz)
    have hhmb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hh10
    rw [him1,himb] at ih
    rw [hhm0,hhmb] at hg
    omega


private theorem post_values
    {L N M V v : Nat} {I H G F E A P C : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (k : Nat) (hk : k<L) (ports : PostContactNinePorts L k I H G F E) :
    I k=9 ∨ I k=10 ∨ I k=12 ∨ I k=14 := by
  obtain ⟨hil,hhl,hgl,_hfl,hir,hhr,hgr,hfr,_her⟩ := ports
  have ri := (eThreeSevenFolded% reverse_frame) I L k base.admissible_I hk
  rw [hir] at ri
  have rh := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hk
  rw [hhr] at rh
  have rg := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hk
  rw [hgr] at rg
  have rf := (eThreeSevenFolded% reverse_frame) F L k base.admissible_F hk
  rw [hfr] at rf
  have ih := (eThreeSevenFolded% nongrowing_emission) I L k
    base.admissible_I hk base.mode_I
  rw [base.map_IH k hk,hil] at ih
  have hg := (eThreeSevenFolded% nongrowing_emission) H L k
    base.admissible_H hk base.mode_H
  rw [base.map_HG k hk,hhl] at hg
  have gf := (eThreeSevenFolded% nongrowing_emission) G L k
    base.admissible_G hk base.mode_G
  rw [base.map_GF k hk,hgl] at gf
  exact post_values_scalar (I k) (H k) (G k) (F k)
    (DecimalDigits.carry I (L-(k+1))) (DecimalDigits.carry H (L-(k+1)))
    (DecimalDigits.carry G (L-(k+1))) (DecimalDigits.carry F (L-(k+1)))
    (by have h := base.admissible_I.2.2.1 k hk; omega)
    ((eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H)
    ri rh rg rf ih hg gf

private theorem post_step
    {L N M V v : Nat} {I H G F E A P C : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (k : Nat) (hk : k<L) (ports : PostContactNinePorts L k I H G F E)
    (hi : I k=9) :
    H k=9 ∧ G k=9 ∧ F k=9 ∧ E k=9 ∧ PostContactNinePorts L (k+1) I H G F E := by
  obtain ⟨hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her⟩ := ports
  have hin : DecimalDigits.carry I (L-(k+1))=1 := by
    have hr := (eThreeSevenFolded% reverse_frame) I L k base.admissible_I hk
    rw [hi,hir] at hr
    have hb := (eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I
    unfold SevenColumn.carry at hr
    omega
  have hh : H k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) I L k
      base.admissible_I hk base.mode_I
    rw [base.map_IH k hk,hi,hil,hin] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hhn : DecimalDigits.carry H (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hk
    rw [hh,hhr] at hr
    have hb := (eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H
    unfold SevenColumn.carry at hr
    omega
  have hg : G k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) H L k
      base.admissible_H hk base.mode_H
    rw [base.map_HG k hk,hh,hhl,hhn] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hgn : DecimalDigits.carry G (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hk
    rw [hg,hgr] at hr
    have hb := (eThreeSevenFolded% port_bit) G L (k+1) base.admissible_G
    unfold SevenColumn.carry at hr
    omega
  have hf : F k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) G L k
      base.admissible_G hk base.mode_G
    rw [base.map_GF k hk,hg,hgl,hgn] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hfn : DecimalDigits.carry F (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) F L k base.admissible_F hk
    rw [hf,hfr] at hr
    have hb := (eThreeSevenFolded% port_bit) F L (k+1) base.admissible_F
    unfold SevenColumn.carry at hr
    omega
  have he : E k=9 := by
    have hm := (eThreeSevenFolded% nongrowing_emission) F L k
      base.admissible_F hk base.mode_F
    rw [base.map_FE k hk,hf,hfl,hfn] at hm
    unfold SevenColumn.lowDigit at hm
    omega
  have hen : DecimalDigits.carry E (L-(k+1))=0 := by
    have hr := (eThreeSevenFolded% reverse_frame) E L k base.admissible_E hk
    rw [he,her] at hr
    have hb := (eThreeSevenFolded% port_bit) E L (k+1) base.admissible_E
    unfold SevenColumn.carry at hr
    omega
  refine ⟨hh,hg,hf,he,?_,?_,?_,?_,hin,hhn,hgn,hfn,hen⟩
  · change SevenColumn.carry (I k) (DecimalDigits.carry I k)=0
    rw [hi,hil]
    all_goals rfl
  · change SevenColumn.carry (H k) (DecimalDigits.carry H k)=1
    rw [hh,hhl]
    all_goals rfl
  · change SevenColumn.carry (G k) (DecimalDigits.carry G k)=1
    rw [hg,hgl]
    all_goals rfl
  · change SevenColumn.carry (F k) (DecimalDigits.carry F k)=1
    rw [hf,hfl]
    all_goals rfl

private theorem middle_step
    {S L : Nat} {j I : Nat → Nat}
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ i, i<L → nextColumns j S i=I i)
    (hmode : DecimalDigits.carry j S=1)
    (k : Nat) (hk0 : 0<k) (hk : k<S)
    (middle : MiddleBase k j) (hi : I k=9) :
    MiddleBase (k+1) j := by
  obtain ⟨A,p,hA,hp,hprevious,hlower⟩ := middle
  have hbk := (eThreeSevenFolded% port_bit) j S k hj
  have hbnext := (eThreeSevenFolded% port_bit) j S (k+1) hj
  have hreverse := (eThreeSevenFolded% reverse_frame) j S k hj hk
  have he := (eThreeSevenFolded% growing_emission) j S k hj hk hk0 hmode
  rw [hmap k (by omega),hi,hlower,hprevious] at he
  have hbound : j k<19 := by have h := hj.2.2.1 k hk; omega
  have hprev := middle_base_reverse A p (DecimalDigits.carry j (S-k)) hA hp hbk
  rcases hA with rfl | rfl
  · obtain ⟨hsource,hcarry⟩ := growing_source_balance
      1 8 p (j k) (DecimalDigits.carry j (S-k))
      (DecimalDigits.carry j (S-(k+1)))
      (by decide) (by decide) hp hbound hbk hbnext hprev he hreverse
    refine ⟨8,DecimalDigits.carry j (S-k),Or.inr rfl,hbk,?_,?_⟩
    · simpa only [Nat.add_sub_cancel] using hsource
    · change SevenColumn.carry (j k) (DecimalDigits.carry j k)=_
      rw [hlower]
      exact hcarry
  · obtain ⟨hsource,hcarry⟩ := growing_source_balance
      8 1 p (j k) (DecimalDigits.carry j (S-k))
      (DecimalDigits.carry j (S-(k+1)))
      (by decide) (by decide) hp hbound hbk hbnext hprev he hreverse
    refine ⟨1,DecimalDigits.carry j (S-k),Or.inl rfl,hbk,?_,?_⟩
    · simpa only [Nat.add_sub_cancel] using hsource
    · change SevenColumn.carry (j k) (DecimalDigits.carry j k)=_
      rw [hlower]
      exact hcarry

private theorem finite_post_exit
    {L N M V v S : Nat} {I H G F E A P C j : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ i, i<L → nextColumns j S i=I i)
    (hmode : DecimalDigits.carry j S=1) (n : Nat) :
    ∀ k, 0<k → k+n<L → PostContactNinePorts L k I H G F E →
      MiddleBase k j → I (k+n)≠9 →
      ∃ m, k≤m ∧ m≤k+n ∧ (I m=10 ∨ I m=12 ∨ I m=14) ∧
        PostContactNinePorts L m I H G F E ∧ MiddleBase m j ∧
        (∀ a, k≤a → a<m → I a=9 ∧ H a=9 ∧ G a=9 ∧ F a=9 ∧ E a=9 ∧
          DecimalDigits.carry E (L-a)=0) := by
  induction n with
  | zero =>
      intro k _hk0 hk ports middle ht
      simp only [Nat.add_zero] at hk ht ⊢
      have values : I k=10 ∨ I k=12 ∨ I k=14 := by
        have all := post_values base k hk ports
        rcases all with h9|h10|h12|h14 <;> omega
      refine ⟨k,by omega,by omega,values,ports,middle,?_⟩
      intro a ha0 ha1
      omega
  | succ n ih =>
      intro k hk0 hk ports middle ht
      have hkL : k<L := by omega
      by_cases hi : I k=9
      · obtain ⟨hh,hg,hf,he,nextPorts⟩ := post_step base k hkL ports hi
        have nextMiddle := middle_step hj hSL hmap hmode k hk0 (by omega) middle hi
        have hindex : k+1+n=k+Nat.succ n := by omega
        have hterminal : I (k+1+n)≠9 := by
          rw [hindex]
          exact ht
        obtain ⟨m,hm0,hm1,values,atM,middleM,all⟩ :=
          ih (k+1) (by omega) (by omega) nextPorts nextMiddle hterminal
        refine ⟨m,by omega,by omega,values,atM,middleM,?_⟩
        intro a ha0 ham
        by_cases ha : a=k
        · rw [ha]
          exact ⟨hi,hh,hg,hf,he,ports.2.2.2.2.2.2.2.2⟩
        · exact all a (by omega) ham
      · have values : I k=10 ∨ I k=12 ∨ I k=14 := by
          have all := post_values base k hkL ports
          rcases all with h9|h10|h12|h14 <;> omega
        refine ⟨k,by omega,by omega,values,ports,middle,?_⟩
        intro a ha0 ha1
        omega


private theorem post_twelve_impossible
    {L N M V v S : Nat} {I H G F E A P C j : Nat → Nat}
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ i, i<L → nextColumns j S i=I i)
    (hmode : DecimalDigits.carry j S=1) (hj0 : j 0=10)
    (k : Nat) (hk0 : 0<k) (hkL : k+1<L)
    (ports : PostContactNinePorts L k I H G F E)
    (middle : MiddleBase k j) (hi : I k=12) : False := by
  obtain ⟨hil,hhl,hgl,hfl,_hir,hhr,hgr,hfr,her⟩ := ports
  have hk : k<L := by omega
  have hkS : k<S := by omega
  have rh := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hk
  rw [hhr] at rh
  have rg := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hk
  rw [hgr] at rg
  have rf := (eThreeSevenFolded% reverse_frame) F L k base.admissible_F hk
  rw [hfr] at rf
  have re := (eThreeSevenFolded% reverse_frame) E L k base.admissible_E hk
  rw [her] at re
  have ih := (eThreeSevenFolded% nongrowing_emission) I L k
    base.admissible_I hk base.mode_I
  rw [base.map_IH k hk,hi,hil] at ih
  have hg := (eThreeSevenFolded% nongrowing_emission) H L k
    base.admissible_H hk base.mode_H
  rw [base.map_HG k hk,hhl] at hg
  have gf := (eThreeSevenFolded% nongrowing_emission) G L k
    base.admissible_G hk base.mode_G
  rw [base.map_GF k hk,hgl] at gf
  have fe := (eThreeSevenFolded% nongrowing_emission) F L k
    base.admissible_F hk base.mode_F
  rw [base.map_FE k hk,hfl] at fe
  obtain ⟨hh4,_hg9,_hf9,_he9,hiR0,hhR0,hgR0,_hfR0,_heR0⟩ :=
    post_twelve_scalar (H k) (G k) (F k) (E k)
      (DecimalDigits.carry I (L-(k+1))) (DecimalDigits.carry H (L-(k+1)))
      (DecimalDigits.carry G (L-(k+1))) (DecimalDigits.carry F (L-(k+1)))
      (DecimalDigits.carry E (L-(k+1)))
      ((eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I)
      rh rg rf re ih hg gf fe
  obtain ⟨B,p,hB,hp,hprevious,hlower⟩ := middle
  have hbk := (eThreeSevenFolded% port_bit) j S k hj
  have hbnext := (eThreeSevenFolded% port_bit) j S (k+1) hj
  have hreverse := (eThreeSevenFolded% reverse_frame) j S k hj hkS
  have he := (eThreeSevenFolded% growing_emission) j S k hj hkS hk0 hmode
  rw [hmap k hk,hi,hlower,hprevious] at he
  have hprev := middle_base_reverse B p (DecimalDigits.carry j (S-k)) hB hp hbk
  have hB8 : B=8 := by
    have hbound := (growing_output_bounds B p 12 (j k)
      (DecimalDigits.carry j (S-k)) hp hbk hprev he).2
    rcases hB with h1 | h8
    · omega
    · exact h8
  rw [hB8] at hprev he
  have hjbound : j k<19 := by have h := hj.2.2.1 k hkS; omega
  obtain ⟨hjvalue,hjcarry⟩ := growing_source_balance
    8 4 p (j k) (DecimalDigits.carry j (S-k))
    (DecimalDigits.carry j (S-(k+1)))
    (by decide) (by decide) hp hjbound hbk hbnext hprev he hreverse
  have hkNextS : k+1<S := by
    by_cases hs : k+1=S
    · have href := hj.2.2.2.1 0 hj.1
      simp only [Nat.sub_zero] at href
      have hindex : S-1=k := by omega
      rw [hindex,hj0,hjvalue] at href
      omega
    · omega
  have hjlowerNext : DecimalDigits.carry j (k+1)=DecimalDigits.carry j (S-k) := by
    change SevenColumn.carry (j k) (DecimalDigits.carry j k)=_
    rw [hlower]
    exact hjcarry
  have hnext := (eThreeSevenFolded% growing_emission) j S (k+1)
    hj hkNextS (by omega) hmode
  simp only [Nat.add_sub_cancel] at hnext
  rw [hmap (k+1) hkL,hjlowerNext,hjvalue] at hnext
  have hprevNext :
      SevenColumn.carry (4+9*DecimalDigits.carry j (S-k))
        (DecimalDigits.carry j (S-(k+1)))=DecimalDigits.carry j (S-k) := by
    simpa only [hjvalue] using hreverse
  have hI3 : 3≤I (k+1) := by
    have hbound := (growing_output_bounds
      4 (DecimalDigits.carry j (S-k)) (I (k+1)) (j (k+1))
      (DecimalDigits.carry j (S-(k+1))) hbk hbnext hprevNext hnext).1
    omega
  have hilNext : DecimalDigits.carry I (k+1)=1 := by
    change SevenColumn.carry (I k) (DecimalDigits.carry I k)=1
    rw [hi,hil]
    all_goals decide +kernel
  have hhlNext : DecimalDigits.carry H (k+1)=0 := by
    change SevenColumn.carry (H k) (DecimalDigits.carry H k)=0
    rw [hh4,hhl]
    all_goals decide +kernel
  have riNext := (eThreeSevenFolded% reverse_frame) I L (k+1)
    base.admissible_I hkL
  rw [hiR0] at riNext
  have rhNext := (eThreeSevenFolded% reverse_frame) H L (k+1)
    base.admissible_H hkL
  rw [hhR0] at rhNext
  have rgNext := (eThreeSevenFolded% reverse_frame) G L (k+1)
    base.admissible_G hkL
  rw [hgR0] at rgNext
  have ihNext := (eThreeSevenFolded% nongrowing_emission) I L (k+1)
    base.admissible_I hkL base.mode_I
  rw [base.map_IH (k+1) hkL,hilNext] at ihNext
  have hgNext := (eThreeSevenFolded% nongrowing_emission) H L (k+1)
    base.admissible_H hkL base.mode_H
  rw [base.map_HG (k+1) hkL,hhlNext] at hgNext
  have hsmall := after_twelve_small (I (k+1)) (H (k+1)) (G (k+1))
    (DecimalDigits.carry I (L-((k+1)+1)))
    (DecimalDigits.carry H (L-((k+1)+1)))
    (DecimalDigits.carry G (L-((k+1)+1)))
    riNext rhNext rgNext ihNext hgNext
  omega


theorem refine_sixteen_thirteen_eight_nine_exit
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) (hi17 : I 17=8) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    E 16=9 ∧ E 17=9 ∧ E 18=9 ∧
    ∃ k, 19≤k ∧ k+1<L ∧ (I k=10 ∨ I k=14) ∧
      DecimalDigits.carry I k=0 ∧ DecimalDigits.carry H k=1 ∧
      DecimalDigits.carry G k=1 ∧ DecimalDigits.carry F k=1 ∧
      DecimalDigits.carry I (L-k)=1 ∧ DecimalDigits.carry H (L-k)=0 ∧
      DecimalDigits.carry G (L-k)=0 ∧ DecimalDigits.carry F (L-k)=0 ∧
      DecimalDigits.carry E (L-k)=0 ∧
      (∃ B p, (B=1 ∨ B=8) ∧ p<2 ∧ j (k-1)=B+9*p ∧ DecimalDigits.carry j k=p) ∧
      (∀ m, 19≤m → m<k → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9 ∧
        DecimalDigits.carry E (L-m)=0) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have result := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,
    hi15,_hh15,_hg15,_hf15,_he15,_hir16,_hhr16,_hgr16,_hfr16,_her16,
    h16L,_hcases,k,hk16,hkL,_hkcases,hilk,hhlk,hglk,hflk,
    _hirk,_hhrk,_hgrk,_hfrk,_herk,run,_even,contact13,_contact14,_contact12⟩ := result
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have h16k : 16<k := by omega
      have hnine := (run 16 (by omega) h16k).1
      omega
  subst k
  obtain ⟨hh16,hg16,hf16,he16,_hiR17,_hhR17,_hgR17,_hfR17,_heR17⟩ :=
    contact13 hi16
  have h17L : 17<L := hkL
  have hil17 : DecimalDigits.carry I 17=1 := by
    change SevenColumn.carry (I 16) (DecimalDigits.carry I 16)=1
    rw [hi16,hilk]
    all_goals decide +kernel
  have hhl17 : DecimalDigits.carry H 17=0 := by
    change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
    rw [hh16,hhlk]
    all_goals decide +kernel
  have hgl17 : DecimalDigits.carry G 17=1 := by
    change SevenColumn.carry (G 16) (DecimalDigits.carry G 16)=1
    rw [hg16,hglk]
    all_goals decide +kernel
  have hfl17 : DecimalDigits.carry F 17=1 := by
    change SevenColumn.carry (F 16) (DecimalDigits.carry F 16)=1
    rw [hf16,hflk]
    all_goals decide +kernel
  have previous := refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨hh17,hg17,hf17,he17,_hiR18,_hhR18,_hgR18,_hfR18,_heR18,
    hi18,hh18,hg18,hf18,he18,hiR19,hhR19,hgR19,hfR19,heR19⟩ :=
    previous.2.2 hi17
  have hSL := incoming.width_ji
  have h18S := (sixteenSixWidth% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h17S : 17<S := by omega
  have h16S : 16<S := by omega
  have h15S : 15<S := by omega
  have h15L : 15<L := by omega
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 14 (by omega)
    unfold SevenColumn.carry
    omega
  have hJI15 := (eThreeSevenFolded% growing_emission) j S 15
    incoming.j_admissible h15S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI15
  rw [incoming.map_ji 15 h15L,hjl15,hj14,hi15] at hJI15
  have hJr15 := (eThreeSevenFolded% reverse_frame) j S 15
    incoming.j_admissible h15S
  simp only [Nat.reduceAdd] at hJr15
  have hbJ15 := (eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible
  have hbJ16 := (eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible
  have hbJ17 := (eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible
  have hbJ18 := (eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible
  have hj15bound : j 15<19 := by
    have hb := incoming.j_admissible.2.2.1 15 h15S
    omega
  have hten : SevenColumn.carry (1+9*1) (DecimalDigits.carry j (S-15))=1 := by
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hj15carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 8 1 (j 15) (DecimalDigits.carry j (S-15)) (DecimalDigits.carry j (S-16))
      (by decide) (by decide) (by decide) hj15bound hbJ15 hbJ16
      hten hJI15 hJr15
  have hjl16 : DecimalDigits.carry j 16=DecimalDigits.carry j (S-15) := by
    change SevenColumn.carry (j 15) (DecimalDigits.carry j 15)=_
    rw [hjl15]
    exact hj15carry
  have hJI16 := (eThreeSevenFolded% growing_emission) j S 16
    incoming.j_admissible h16S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI16
  rw [incoming.map_ji 16 h16L,hjl16,hj15,hi16] at hJI16
  have hJr16 := (eThreeSevenFolded% reverse_frame) j S 16
    incoming.j_admissible h16S
  simp only [Nat.reduceAdd] at hJr16
  have hj16bound : j 16<19 := by
    have hb := incoming.j_admissible.2.2.1 16 h16S
    omega
  have hprevreverse : SevenColumn.carry (8+9*DecimalDigits.carry j (S-15))
      (DecimalDigits.carry j (S-16))=DecimalDigits.carry j (S-15) := by
    simpa only [hj15] using hJr15
  obtain ⟨hj16,hj16carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      8 5 (DecimalDigits.carry j (S-15)) (j 16)
      (DecimalDigits.carry j (S-16)) (DecimalDigits.carry j (S-17))
      (by decide) (by decide) hbJ15 hj16bound hbJ16 hbJ17
      hprevreverse hJI16 hJr16
  have hjl17 : DecimalDigits.carry j 17=DecimalDigits.carry j (S-16) := by
    change SevenColumn.carry (j 16) (DecimalDigits.carry j 16)=_
    rw [hjl16]
    exact hj16carry
  have hJI17 := (eThreeSevenFolded% growing_emission) j S 17
    incoming.j_admissible h17S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI17
  rw [incoming.map_ji 17 h17L,hjl17,hj16,hi17] at hJI17
  have hJr17 := (eThreeSevenFolded% reverse_frame) j S 17
    incoming.j_admissible h17S
  simp only [Nat.reduceAdd] at hJr17
  have hj17bound : j 17<19 := by
    have hb := incoming.j_admissible.2.2.1 17 h17S
    omega
  have hprevreverse17 :
      SevenColumn.carry (5+9*DecimalDigits.carry j (S-16))
        (DecimalDigits.carry j (S-17))=DecimalDigits.carry j (S-16) := by
    simpa only [hj16] using hJr16
  obtain ⟨hj17,hj17carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 (DecimalDigits.carry j (S-16)) (j 17)
      (DecimalDigits.carry j (S-17)) (DecimalDigits.carry j (S-18))
      (by decide) (by decide) hbJ16 hj17bound hbJ17 hbJ18
      hprevreverse17 hJI17 hJr17
  have hjl18 : DecimalDigits.carry j 18=DecimalDigits.carry j (S-17) := by
    change SevenColumn.carry (j 17) (DecimalDigits.carry j 17)=_
    rw [hjl17]
    exact hj17carry
  have h18L : 18<L := by omega
  have h19L : 19<L := by omega
  have hJI18 := (eThreeSevenFolded% growing_emission) j S 18
    incoming.j_admissible h18S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI18
  rw [incoming.map_ji 18 h18L,hjl18,hj17,hi18] at hJI18
  have hJr18 := (eThreeSevenFolded% reverse_frame) j S 18
    incoming.j_admissible h18S
  simp only [Nat.reduceAdd] at hJr18
  have hbJ19 := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
  have hj18bound : j 18<19 := by
    have hb := incoming.j_admissible.2.2.1 18 h18S
    omega
  have hprevreverse18 :
      SevenColumn.carry (3+9*DecimalDigits.carry j (S-17))
        (DecimalDigits.carry j (S-18))=DecimalDigits.carry j (S-17) := by
    simpa only [hj17] using hJr17
  obtain ⟨hj18,hj18carry⟩ := growing_source_balance
    3 1 (DecimalDigits.carry j (S-17)) (j 18)
    (DecimalDigits.carry j (S-18)) (DecimalDigits.carry j (S-19))
    (by decide) (by decide) hbJ17 hj18bound hbJ18 hbJ19
    hprevreverse18 hJI18 hJr18
  have startMiddle : MiddleBase 19 j := by
    refine ⟨1,DecimalDigits.carry j (S-18),Or.inl rfl,hbJ18,?_,?_⟩
    · simpa only [Nat.reduceSub] using hj18
    · change SevenColumn.carry (j 18) (DecimalDigits.carry j 18)=_
      rw [hjl18]
      exact hj18carry
  have hil19 : DecimalDigits.carry I 19=0 := by
    change SevenColumn.carry (I 18) (SevenColumn.carry (I 17) (DecimalDigits.carry I 17))=0
    rw [hi18,hi17,hil17]
    all_goals decide +kernel
  have hhl19 : DecimalDigits.carry H 19=1 := by
    change SevenColumn.carry (H 18) (SevenColumn.carry (H 17) (DecimalDigits.carry H 17))=1
    rw [hh18,hh17,hhl17]
    all_goals decide +kernel
  have hgl19 : DecimalDigits.carry G 19=1 := by
    change SevenColumn.carry (G 18) (SevenColumn.carry (G 17) (DecimalDigits.carry G 17))=1
    rw [hg18,hg17,hgl17]
    all_goals decide +kernel
  have hfl19 : DecimalDigits.carry F 19=1 := by
    change SevenColumn.carry (F 18) (SevenColumn.carry (F 17) (DecimalDigits.carry F 17))=1
    rw [hf18,hf17,hfl17]
    all_goals decide +kernel
  have startPorts : PostContactNinePorts L 19 I H G F E :=
    ⟨hil19,hhl19,hgl19,hfl19,hiR19,hhR19,hgR19,hfR19,heR19⟩
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have htop : extended j S S=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,incoming.grow_j]
  have hhead := folded_emission_overflow j S 0
    incoming.j_admissible.1 incoming.grow_j
  rw [incoming.map_ji 0 (by omega),hj0,
    show DecimalDigits.carry j 0=0 from rfl] at hhead
  change I 0=(10+0)%10+extended j S S at hhead
  rw [htop] at hhead
  have hi0 : I 0=1 := hhead
  have reflection := base.admissible_I.2.2.2.1 0 base.admissible_I.1
  simp only [Nat.sub_zero] at reflection
  have hlast : I (L-1)=1 := by
    rw [←reflection,hi0]
  have hindex : 19+(L-1-19)=L-1 := by omega
  have hterminal : I (19+(L-1-19))≠9 := by
    rw [hindex,hlast]
    decide
  obtain ⟨k,hk0,hk1,hvalues,contactPorts,contactMiddle,all⟩ :=
    finite_post_exit base incoming.j_admissible hSL incoming.map_ji
      incoming.grow_j (L-1-19) 19 (by decide) (by omega)
      startPorts startMiddle hterminal
  have hnotlast : k≠L-1 := by
    intro heq
    rw [heq,hlast] at hvalues
    rcases hvalues with h10 | h12 | h14 <;> omega
  have hkL : k+1<L := by omega
  have hselected : I k=10 ∨ I k=14 := by
    rcases hvalues with h10 | h12 | h14
    · exact Or.inl h10
    · exact False.elim (post_twelve_impossible base incoming.j_admissible
        hSL incoming.map_ji incoming.grow_j hj0 k (by omega) hkL
        contactPorts contactMiddle h12)
    · exact Or.inr h14
  obtain ⟨kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker⟩ := contactPorts
  exact ⟨history,he16,he17,he18,k,hk0,hkL,hselected,kil,khl,kgl,kfl,kir,khr,kgr,kfr,ker,
    contactMiddle,all⟩


theorem actual_sixteen_thirteen_eight_nine_exit
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k+1<L ∧ (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0) := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have refined := refine_sixteen_thirteen_eight_nine_exit R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16 hi17
  obtain ⟨_kept,he16,he17,he18,k,hk19,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,_middle,run⟩ := refined
  exact ⟨saved,he16,he17,he18,k,hk19,hkL,hvalues,hil,hhl,hgl,hfl,
    hir,hhr,hgr,hfr,her,run⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.refine_sixteen_thirteen_eight_nine_exit
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.actual_sixteen_thirteen_eight_nine_exit
