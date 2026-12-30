import P196.Actual196C2BZeroEmittedWindowScalar
import P196.Actual196C2BZeroEmittedNine

/-!
Attach the ordinary original growing-word window to the SAME emitted-nine
continuation. The four frame utilities are exact renamed private copies
of accepted BZeroSixths source 2b3290b3666cc8465956eacbfddc98491baf2893.
Those utilities have zero new credit. The original whole-word guard and
all three nongrowing maps remain explicit; no new entrance is inferred.
-/
namespace Actual196C2BZeroEmittedWindow

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196OneGrowthFirstHitWord
open Actual196C2BZeroEmittedWindowScalar Actual196C2BZeroEmittedNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem ew_prefix_four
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

private theorem ew_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem ew_growing (q : Nat → Nat) (K i : Nat)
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

private theorem ew_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem ew_prefix_four_of_three
    (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) :
    wordPrefix q 4=[a,b,c,q 3] := by
  have h := congrArg (fun xs : List Nat => xs++[q 3]) hp
  change wordPrefix q 4=[a,b,c,q 3] at h
  exact h

theorem emitted_word_from_same_ng_maps
    (L : Nat) (hL : 7≤L) (p e f a : Nat → Nat)
    (hp : Admissible L p) (he : Admissible L e)
    (hf : Admissible L f) (ha : Admissible L a)
    (hpp : wordPrefix p 3=[9,17,3])
    (hep : wordPrefix e 3=[4,18,11])
    (hfp : wordPrefix f 3=[2,9,5])
    (hap : wordPrefix a 5=[1,4,12,15,14])
    (ha5 : 9≤a 5)
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (hpg : DecimalDigits.carry p L=1)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hword : LowGrowthWord (nextColumns p L) (L+1)) :
    EmittedWordFifthCases (a 5) (DecimalDigits.carry a (L-5))
      (DecimalDigits.carry f (L-5)) (DecimalDigits.carry e (L-5))
      (p 3) (p 4) := by
  have hap4 : wordPrefix a 4=[1,4,12,15] := by
    have h := congrArg (fun xs : List Nat => xs.take 4) hap
    change wordPrefix a 4=[1,4,12,15] at h
    exact h
  have ha4 := congrArg (fun xs : List Nat => xs.getD 4 0) hap
  change a 4=14 at ha4
  obtain ⟨_ha2,ha3,hac3,hac4⟩ := ew_prefix_four a 1 4 12 15 hap4
  change DecimalDigits.carry a 3=1 at hac3
  change DecimalDigits.carry a 4=1 at hac4
  have hac5 : DecimalDigits.carry a 5=1 := by
    change (a 4+DecimalDigits.carry a 4)/10=1
    rw [ha4,hac4]
  have hfp4 := ew_prefix_four_of_three f 2 9 5 hfp
  have hep4 := ew_prefix_four_of_three e 4 18 11 hep
  have hpp4 := ew_prefix_four_of_three p 9 17 3 hpp
  obtain ⟨_hf2,_hf3,hfc3,hfc4⟩ := ew_prefix_four f 2 9 5 (f 3) hfp4
  obtain ⟨_he2,_he3,hec3,hec4⟩ := ew_prefix_four e 4 18 11 (e 3) hep4
  obtain ⟨hp2,_hp3,hpc3,hpc4⟩ := ew_prefix_four p 9 17 3 (p 3) hpp4
  change DecimalDigits.carry f 3=0 at hfc3
  change DecimalDigits.carry f 4=SevenColumn.carry (f 3) 0 at hfc4
  change DecimalDigits.carry e 3=1 at hec3
  change DecimalDigits.carry e 4=SevenColumn.carry (e 3) 1 at hec4
  change DecimalDigits.carry p 3=0 at hpc3
  change DecimalDigits.carry p 4=SevenColumn.carry (p 3) 0 at hpc4
  have har5 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-5) (by omega)
  have har6 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-6) (by omega)
  have hfr4 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-4) (by omega)
  have hfr5 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-5) (by omega)
  have hfr6 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-6) (by omega)
  have her5 := DecimalDigits.carry_bounded e L he.2.2.1 (L-5) (by omega)
  have her6 := DecimalDigits.carry_bounded e L he.2.2.1 (L-6) (by omega)
  have hpr5 := DecimalDigits.carry_bounded p L hp.2.2.1 (L-5) (by omega)
  have hat4 := ew_reverse a L 4 ha (by omega)
  change SevenColumn.carry (a 4) (DecimalDigits.carry a (L-5))=
    DecimalDigits.carry a (L-4) at hat4
  rw [ha4] at hat4
  have harev4 : DecimalDigits.carry a (L-4)=1 := by
    simp only [SevenColumn.carry] at hat4
    omega
  have hao3 := ew_nongrowing a L 3 ha (by omega) han
  change nextColumns a L 3=SevenColumn.lowDigit (a 3) (DecimalDigits.carry a 3)+
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a (L-4)) at hao3
  rw [haf 3 (by omega),ha3,hac3,harev4] at hao3
  have hf3 : f 3=12 := by simpa only [SevenColumn.lowDigit] using hao3
  have hfc4one : DecimalDigits.carry f 4=1 := by
    simpa only [hf3,SevenColumn.carry] using hfc4
  have hao4 := ew_nongrowing a L 4 ha (by omega) han
  change nextColumns a L 4=SevenColumn.lowDigit (a 4) (DecimalDigits.carry a 4)+
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a (L-5)) at hao4
  rw [haf 4 (by omega),ha4,hac4] at hao4
  have hf4 : f 4=9+DecimalDigits.carry a (L-5) := by
    simp only [SevenColumn.lowDigit] at hao4
    omega
  have hao5 := ew_nongrowing a L 5 ha (by omega) han
  change nextColumns a L 5=SevenColumn.lowDigit (a 5) (DecimalDigits.carry a 5)+
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a (L-6)) at hao5
  rw [haf 5 (by omega),hac5] at hao5
  have hat5 := ew_reverse a L 5 ha (by omega)
  have hft4 := ew_reverse f L 4 hf (by omega)
  have hft5 := ew_reverse f L 5 hf (by omega)
  have hfo3 := ew_nongrowing f L 3 hf (by omega) hfn
  change nextColumns f L 3=SevenColumn.lowDigit (f 3) (DecimalDigits.carry f 3)+
    SevenColumn.lowDigit (f 3) (DecimalDigits.carry f (L-4)) at hfo3
  rw [hfe 3 (by omega),hf3,hfc3] at hfo3
  have he3 : e 3=4+SevenColumn.carry (f 4) (DecimalDigits.carry f (L-5)) := by
    rw [hft4]
    simp only [SevenColumn.lowDigit] at hfo3
    omega
  have he3upper : e 3≤5 := by
    rw [hft4] at he3
    omega
  have hec4zero : DecimalDigits.carry e 4=0 := by
    simp only [SevenColumn.carry] at hec4
    omega
  have hfo4 := ew_nongrowing f L 4 hf (by omega) hfn
  change nextColumns f L 4=SevenColumn.lowDigit (f 4) (DecimalDigits.carry f 4)+
    SevenColumn.lowDigit (f 4) (DecimalDigits.carry f (L-5)) at hfo4
  rw [hfe 4 (by omega),hfc4one] at hfo4
  have hfc5 : DecimalDigits.carry f 5=SevenColumn.carry (f 4) 1 := by
    change SevenColumn.carry (f 4) (DecimalDigits.carry f 4)=_
    rw [hfc4one]
  have hfo5 := ew_nongrowing f L 5 hf (by omega) hfn
  change nextColumns f L 5=SevenColumn.lowDigit (f 5) (DecimalDigits.carry f 5)+
    SevenColumn.lowDigit (f 5) (DecimalDigits.carry f (L-6)) at hfo5
  rw [hfe 5 (by omega),hfc5] at hfo5
  have het4 := ew_reverse e L 4 he (by omega)
  have het5 := ew_reverse e L 5 he (by omega)
  have heo3 := ew_nongrowing e L 3 he (by omega) hen
  change nextColumns e L 3=SevenColumn.lowDigit (e 3) (DecimalDigits.carry e 3)+
    SevenColumn.lowDigit (e 3) (DecimalDigits.carry e (L-4)) at heo3
  rw [hepmap 3 (by omega),hec3,←het4] at heo3
  have heo4 := ew_nongrowing e L 4 he (by omega) hen
  change nextColumns e L 4=SevenColumn.lowDigit (e 4) (DecimalDigits.carry e 4)+
    SevenColumn.lowDigit (e 4) (DecimalDigits.carry e (L-5)) at heo4
  rw [hepmap 4 (by omega),hec4zero] at heo4
  have hpt3 := ew_reverse p L 3 hp (by omega)
  have hpt4 := ew_reverse p L 4 hp (by omega)
  have hpo3 := ew_growing p L 3 hp (by omega) (by decide) hpg
  change nextColumns p L 3=SevenColumn.lowDigit (p 3) (DecimalDigits.carry p 3)+
    SevenColumn.lowDigit (p 2) (DecimalDigits.carry p (L-3)) at hpo3
  rw [hpc3,hp2,←hpt3] at hpo3
  have hpo4 := ew_growing p L 4 hp (by omega) (by decide) hpg
  change nextColumns p L 4=SevenColumn.lowDigit (p 4) (DecimalDigits.carry p 4)+
    SevenColumn.lowDigit (p 3) (DecimalDigits.carry p (L-4)) at hpo4
  rw [hpc4] at hpo4
  exact emitted_word_fifth_cases
    (a 5) (DecimalDigits.carry a (L-6)) (DecimalDigits.carry a (L-5))
    (f 4) (f 5) (DecimalDigits.carry f (L-6)) (DecimalDigits.carry f (L-5))
    (e 3) (e 4) (e 5) (DecimalDigits.carry e (L-6)) (DecimalDigits.carry e (L-5))
    (p 3) (p 4) (DecimalDigits.carry p (L-5)) (DecimalDigits.carry p (L-4))
    (nextColumns p L 3) (nextColumns p L 4)
    ha5 (ha.2.2.1 5 (by omega)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    hat5 hf4 hao5 hft5 he3 hfo4 hfo5 het5 heo3 heo4 hpt4 hpo3 hpo4
    (hword.2.1 3 (by omega))

structure EmittedNineWordFrame
    (L J : Nat) (p e f a h r q u : Nat → Nat) : Prop where
  previous : EmittedNineOuterFrame J u q r h a
  fifth_cases : EmittedWordFifthCases (a 5) (DecimalDigits.carry a (L-5))
    (DecimalDigits.carry f (L-5)) (DecimalDigits.carry e (L-5)) (p 3) (p 4)
  ports : EmittedOuterPortCases (u 5) (DecimalDigits.carry u (J-6))
    (DecimalDigits.carry q (J-6)) (DecimalDigits.carry r (J-6))

theorem emitted_word_from_outer_and_maps
    (L J : Nat) (hJ : 7≤J) (hJL : J+1=L)
    (p e f a h r q u : Nat → Nat)
    (hp : Admissible L p) (he : Admissible L e)
    (hf : Admissible L f) (ha : Admissible L a) (hh : Admissible J h)
    (hpp : wordPrefix p 3=[9,17,3])
    (hep : wordPrefix e 3=[4,18,11])
    (hfp : wordPrefix f 3=[2,9,5])
    (hap : wordPrefix a 4=[1,4,12,15])
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (hpg : DecimalDigits.carry p L=1)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hword : LowGrowthWord (nextColumns p L) (L+1))
    (old : EmittedNineOuterFrame J u q r h a) :
    EmittedNineWordFrame L J p e f a h r q u := by
  obtain ⟨delta,epsilon,kappa,lam,hd,heps,hk,hl,hports,hu5,hur6,hqr6,hrr6,
    _hq5,_hr5,hh5,ha5⟩ := old.residual
  have hhr6 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-6) (by omega)
  have hht5 := ew_reverse h J 5 hh (by omega)
  have hh5lower : 5≤h 5 := by omega
  have ha5lower : 9≤a 5 := by
    simp only [SevenColumn.carry] at hht5
    have hh5upper := old.third_sixth_bound
    omega
  have hap5 : wordPrefix a 5=[1,4,12,15,14] := by
    have hx := congrArg (fun xs : List Nat => xs++[a 4]) hap
    change wordPrefix a 5=[1,4,12,15,a 4] at hx
    simpa only [old.fourth_fifth] using hx
  have hcases := emitted_word_from_same_ng_maps L (by omega) p e f a
    hp he hf ha hpp hep hfp hap5 ha5lower han hfn hen hpg haf hfe hepmap hword
  have hportcases := emitted_outer_port_cases delta epsilon kappa lam (h 5)
    (DecimalDigits.carry h (J-6)) (DecimalDigits.carry h (J-5)) (a 5)
    (DecimalDigits.carry a (L-5)) (DecimalDigits.carry f (L-5))
    (DecimalDigits.carry e (L-5)) (p 3) (p 4)
    hd heps hk hl (by omega) hports hh5 hht5 ha5 hcases
  refine ⟨old,hcases,?_⟩
  simpa only [hu5,hur6,hqr6,hrr6] using hportcases

#print axioms emitted_word_from_same_ng_maps
#print axioms emitted_word_from_outer_and_maps

end Actual196C2BZeroEmittedWindow
