import P196.Actual196C2BZeroEighthScalar
import P196.Actual196C2BZeroOneZeroSevenths
import P196.Actual196C2BZeroEmittedWindow

/-!
The SAME eighth-column maps contradict the retained original b-zero word
frame. The source eighth bound is explicit in this conditional theorem
and is derived from the old actual predecessor by its original caller.
Every lower/reflected carry is taken from the supplied SAME word. The
full preceding seventh frame and original ordinary-word consequences
remain. No bare-prefix or new original entrance claim is made here.
-/
namespace Actual196C2BZeroEighthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196C2BZeroEmittedWindowScalar
open Actual196C2BZeroOneZeroSevenths Actual196C2BZeroEighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem eo_prefix_four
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

private theorem eo_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem eo_growing (q : Nat → Nat) (K i : Nat)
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

private theorem eo_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem eo_prefix_six_carry
    (q : Nat → Nat) (a b c d e f : Nat)
    (hp : wordPrefix q 6=[a,b,c,d,e,f]) :
    q 5=f ∧ DecimalDigits.carry q 6=
      SevenColumn.carry f (SevenColumn.carry e (SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))))) := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=d at h3
  change q 4=e at h4
  change q 5=f at h5
  refine ⟨h5,?_⟩
  change SevenColumn.carry (q 5) (SevenColumn.carry (q 4)
    (SevenColumn.carry (q 3) (SevenColumn.carry (q 2)
      (SevenColumn.carry (q 1) (SevenColumn.carry (q 0) 0)))))=_
  rw [h0,h1,h2,h3,h4,h5]

theorem emitted_bzero_eighth_impossible
    (K V J L : Nat) (hK : 8≤K)
    (hKV : K+1=V) (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (seventh : OneZeroSeventhFrame K V J w z y bd v u q r)
    (hw : Admissible K w)
    (hz : Admissible V z) (hy : Admissible V y)
    (hbd : Admissible V bd) (hv : Admissible V v)
    (hu : Admissible J u) (hq : Admissible J q)
    (hr : Admissible J r) (hh : Admissible J h)
    (ha : Admissible L a) (hf : Admissible L f) (he : Admissible L e)
    (hwp : wordPrefix w 6=[10,4,5,7,12,8]) (hw7bound : w 7≤16)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hfp : wordPrefix f 3=[2,9,5])
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0) (hyn : DecimalDigits.carry y V=0)
    (hbdn : DecimalDigits.carry bd V=0) (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0) (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0) (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0) (hfn : DecimalDigits.carry f L=0)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hybd : ∀ i, i<V → nextColumns y V i=bd i)
    (hbdv : ∀ i, i<V → nextColumns bd V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hone : u 5=1) (hupper : DecimalDigits.carry u (J-6)=0) : False := by
  have hV : 8≤V := by omega
  have hJ : 8≤J := by omega
  have hL : 8≤L := by omega
  obtain ⟨delta,_epsilon,_hd,_he,hup,_hvr5,_hvr6,_hur5,_hur6,_hpositive⟩ :=
    frame.residual
  have hu5d := congrArg (fun xs : List Nat => xs.getD 5 0) hup
  change u 5=delta at hu5d
  have hd1 : delta=1 := by omega
  have hup1 : wordPrefix u 6=[1,6,14,11,3,1] := by
    simpa only [hd1] using hup
  obtain ⟨d0,e0,kappa,lam,_hd0,_he0,_hk,_hl,_hpositive0,hu5,hur6,hqr6,hrr6,
    hq5,hr5,hh5,ha5⟩ := word.previous.residual
  have hd0 : d0=1 := by omega
  have he0 : e0=0 := by omega
  have hk0 : kappa=0 := by
    have h := seventh.first_reverse_six
    omega
  have hl1 : lam=1 := by
    have h := seventh.second_reverse_six
    omega
  have hq5exact : q 5=2 := by omega
  have hr5exact : r 5=4 := by omega
  have hh5exact : h 5=10 := by omega
  have hhr6 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-6) (by omega)
  have hht5 := eo_reverse h J 5 hh (by omega)
  rw [hh5exact] at hht5
  have hhRev5 : DecimalDigits.carry h (J-5)=1 := by
    simp only [SevenColumn.carry] at hht5
    omega
  have ha5exact : a 5=9 := by
    rw [hh5exact,hhRev5] at ha5
    omega
  obtain ⟨_hw5,hwc6⟩ := eo_prefix_six_carry w 10 4 5 7 12 8 hwp
  obtain ⟨_hz5,hzc6⟩ := eo_prefix_six_carry z 1 5 9 12 10 11 frame.terminal_prefix
  obtain ⟨_hy5,hyc6⟩ := eo_prefix_six_carry y 2 11 9 5 2 4 frame.middle_prefix
  obtain ⟨_hbd5,hbdc6⟩ := eo_prefix_six_carry bd 5 2 9 11 4 9 frame.earlier_prefix
  obtain ⟨_hu5,huc6⟩ := eo_prefix_six_carry u 1 6 14 11 3 1 hup1
  change DecimalDigits.carry w 6=0 at hwc6
  change DecimalDigits.carry z 6=1 at hzc6
  change DecimalDigits.carry y 6=0 at hyc6
  change DecimalDigits.carry bd 6=0 at hbdc6
  change DecimalDigits.carry u 6=0 at huc6
  obtain ⟨_hq2,_hq3,_hqc3,hqc4⟩ := eo_prefix_four q 2 13 9 3 hqp
  obtain ⟨_hr2,_hr3,_hrc3,hrc4⟩ := eo_prefix_four r 5 6 9 7 hrp
  obtain ⟨_hh2,_hh3,_hhc3,hhc4⟩ := eo_prefix_four h 10 12 18 15 hhp
  obtain ⟨_ha2,ha3,hac3,hac4⟩ := eo_prefix_four a 1 4 12 15 hap
  change DecimalDigits.carry q 4=0 at hqc4
  change DecimalDigits.carry r 4=0 at hrc4
  change DecimalDigits.carry h 4=1 at hhc4
  change DecimalDigits.carry a 3=1 at hac3
  change DecimalDigits.carry a 4=1 at hac4
  have hqc6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (SevenColumn.carry (q 4)
      (DecimalDigits.carry q 4))=0
    rw [hq5exact,word.previous.first_fifth,hqc4]
  have hrc6 : DecimalDigits.carry r 6=0 := by
    change SevenColumn.carry (r 5) (SevenColumn.carry (r 4)
      (DecimalDigits.carry r 4))=0
    rw [hr5exact,word.previous.second_fifth,hrc4]
  have hhc6 : DecimalDigits.carry h 6=1 := by
    change SevenColumn.carry (h 5) (SevenColumn.carry (h 4)
      (DecimalDigits.carry h 4))=1
    rw [hh5exact,word.previous.third_fifth,hhc4]
  have hac5 : DecimalDigits.carry a 5=1 := by
    change SevenColumn.carry (a 4) (DecimalDigits.carry a 4)=1
    rw [word.previous.fourth_fifth,hac4]
  have hac6 : DecimalDigits.carry a 6=1 := by
    change SevenColumn.carry (a 5) (DecimalDigits.carry a 5)=1
    rw [ha5exact,hac5]
  have hwc7 : DecimalDigits.carry w 7=0 := by
    change SevenColumn.carry (w 6) (DecimalDigits.carry w 6)=0
    rw [seventh.source_seventh,hwc6]
  have hzc7 : DecimalDigits.carry z 7=1 := by
    change SevenColumn.carry (z 6) (DecimalDigits.carry z 6)=1
    rw [seventh.terminal_seventh,hzc6]
  have hyc7 : DecimalDigits.carry y 7=1 := by
    change SevenColumn.carry (y 6) (DecimalDigits.carry y 6)=1
    rw [seventh.middle_seventh,hyc6]
  have hbdc7 : DecimalDigits.carry bd 7=1 := by
    change SevenColumn.carry (bd 6) (DecimalDigits.carry bd 6)=1
    rw [seventh.earlier_seventh,hbdc6]
  have hvc7 : DecimalDigits.carry v 7=1 := by
    change SevenColumn.carry (v 6) (DecimalDigits.carry v 6)=1
    rw [seventh.growing_seventh,frame.growing_lower_six]
  have huc7 : DecimalDigits.carry u 7=0 := by
    change SevenColumn.carry (u 6) (DecimalDigits.carry u 6)=0
    rw [seventh.upper_seventh,huc6]
  have hur7 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-7) (by omega)
  have hq6bound := seventh.first_seventh
  have hqc7 : DecimalDigits.carry q 7=0 := by
    change SevenColumn.carry (q 6) (DecimalDigits.carry q 6)=0
    rw [hq6bound,hqc6]
    simp only [SevenColumn.carry]
    omega
  have hwr8 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-8) (by omega)
  have hwt7 := eo_reverse w K 7 hw (by omega)
  have hzr8 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-8) (by omega)
  have hzt7 := eo_reverse z V 7 hz (by omega)
  have hyr8 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-8) (by omega)
  have hyt7 := eo_reverse y V 7 hy (by omega)
  have hbdr8 := DecimalDigits.carry_bounded bd V hbd.2.2.1 (V-8) (by omega)
  have hbdt7 := eo_reverse bd V 7 hbd (by omega)
  have hvr8 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-8) (by omega)
  have hvt7 := eo_reverse v V 7 hv (by omega)
  have hur8 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-8) (by omega)
  have hut7 := eo_reverse u J 7 hu (by omega)
  have hqr8 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-8) (by omega)
  have hqt7 := eo_reverse q J 7 hq (by omega)
  have hvr7 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-7) (by omega)
  have hqr7 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-7) (by omega)
  rw [seventh.source_reverse_seven] at hwt7
  rw [seventh.terminal_reverse_seven] at hzt7
  rw [seventh.middle_reverse_seven] at hyt7
  rw [seventh.earlier_reverse_seven] at hbdt7
  have hwo7 := eo_growing w K 7 hw (by omega) (by decide) hwg
  change nextColumns w K 7=SevenColumn.lowDigit (w 7) (DecimalDigits.carry w 7)+
    SevenColumn.lowDigit (w 6) (DecimalDigits.carry w (K-7)) at hwo7
  rw [hwz 7 (by omega),hwc7,seventh.source_seventh,seventh.source_reverse_seven] at hwo7
  have hzo7 := eo_nongrowing z V 7 hz (by omega) hzn
  change nextColumns z V 7=SevenColumn.lowDigit (z 7) (DecimalDigits.carry z 7)+
    SevenColumn.lowDigit (z 7) (DecimalDigits.carry z (V-8)) at hzo7
  rw [hzy 7 (by omega),hzc7] at hzo7
  have hyo7 := eo_nongrowing y V 7 hy (by omega) hyn
  change nextColumns y V 7=SevenColumn.lowDigit (y 7) (DecimalDigits.carry y 7)+
    SevenColumn.lowDigit (y 7) (DecimalDigits.carry y (V-8)) at hyo7
  rw [hybd 7 (by omega),hyc7] at hyo7
  have hbdo7 := eo_nongrowing bd V 7 hbd (by omega) hbdn
  change nextColumns bd V 7=SevenColumn.lowDigit (bd 7) (DecimalDigits.carry bd 7)+
    SevenColumn.lowDigit (bd 7) (DecimalDigits.carry bd (V-8)) at hbdo7
  rw [hbdv 7 (by omega),hbdc7] at hbdo7
  have hvo7 := eo_growing v V 7 hv (by omega) (by decide) hvg
  change nextColumns v V 7=SevenColumn.lowDigit (v 7) (DecimalDigits.carry v 7)+
    SevenColumn.lowDigit (v 6) (DecimalDigits.carry v (V-7)) at hvo7
  rw [hvu 7 (by omega),hvc7,seventh.growing_seventh] at hvo7
  have huo7 := eo_nongrowing u J 7 hu (by omega) hun
  change nextColumns u J 7=SevenColumn.lowDigit (u 7) (DecimalDigits.carry u 7)+
    SevenColumn.lowDigit (u 7) (DecimalDigits.carry u (J-8)) at huo7
  rw [huq 7 (by omega),huc7] at huo7
  have hcases := eighth_upstream_cases
    (w 7) (z 7) (y 7) (bd 7) (v 7) (u 7) (q 7)
    (DecimalDigits.carry v (V-7)) (DecimalDigits.carry u (J-7))
    (DecimalDigits.carry q (J-7))
    (DecimalDigits.carry w (K-8)) (DecimalDigits.carry z (V-8))
    (DecimalDigits.carry y (V-8)) (DecimalDigits.carry bd (V-8))
    (DecimalDigits.carry v (V-8)) (DecimalDigits.carry u (J-8))
    (DecimalDigits.carry q (J-8))
    hw7bound (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    seventh.following_ports hwt7 hwo7 hzt7 hzo7 hyt7 hyo7 hbdt7 hbdo7
    hvt7 hvo7 hut7 huo7 hqt7
  obtain ⟨_hw7,_hz7,_hzRev8,_hy7,_hyRev8,_hbd7,_hbdRev8,_hv7,_hvRev7,
    _hu7,huRev7,_huRev8,hq7,hqRev7,hqRev8⟩ := hcases
  have hr6 : r 6=9 := by
    have hr6eq := seventh.second_seventh
    rw [huRev7,hqRev7] at hr6eq
    exact hr6eq
  have hrr7 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-7) (by omega)
  have hrt6 := eo_reverse r J 6 hr (by omega)
  rw [hr6,seventh.second_reverse_six] at hrt6
  have hrRev7 : DecimalDigits.carry r (J-7)=1 := by
    simp only [SevenColumn.carry] at hrt6
    omega
  have hrc7 : DecimalDigits.carry r 7=0 := by
    change SevenColumn.carry (r 6) (DecimalDigits.carry r 6)=0
    rw [hr6,hrc6]
  have hqo7 := eo_nongrowing q J 7 hq (by omega) hqn
  change nextColumns q J 7=SevenColumn.lowDigit (q 7) (DecimalDigits.carry q 7)+
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q (J-8)) at hqo7
  rw [hqr 7 (by omega),hqc7,hq7,hqRev8] at hqo7
  have hr7 : r 7=9 := hqo7
  have hrr8 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-8) (by omega)
  have hrt7 := eo_reverse r J 7 hr (by omega)
  rw [hr7,hrRev7] at hrt7
  have hrRev8 : DecimalDigits.carry r (J-8)=1 := by
    simp only [SevenColumn.carry] at hrt7
    omega
  have hro6 := eo_nongrowing r J 6 hr (by omega) hrn
  change nextColumns r J 6=SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 6) (DecimalDigits.carry r (J-7)) at hro6
  rw [hrh 6 (by omega),hrc6,hr6,hrRev7] at hro6
  have hh6 : h 6=9 := hro6
  have hro7 := eo_nongrowing r J 7 hr (by omega) hrn
  change nextColumns r J 7=SevenColumn.lowDigit (r 7) (DecimalDigits.carry r 7)+
    SevenColumn.lowDigit (r 7) (DecimalDigits.carry r (J-8)) at hro7
  rw [hrh 7 (by omega),hrc7,hr7,hrRev8] at hro7
  have hh7 : h 7=9 := hro7
  have hhr7 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-7) (by omega)
  have hht6 := eo_reverse h J 6 hh (by omega)
  rw [hh6] at hht6
  have hhRev67 : DecimalDigits.carry h (J-6)=DecimalDigits.carry h (J-7) := by
    simp only [SevenColumn.carry] at hht6
    omega
  have hho6 := eo_growing h J 6 hh (by omega) (by decide) hhg
  change nextColumns h J 6=SevenColumn.lowDigit (h 6) (DecimalDigits.carry h 6)+
    SevenColumn.lowDigit (h 5) (DecimalDigits.carry h (J-6)) at hho6
  rw [hha 6 (by omega),hhc6,hh6,hh5exact,hhRev67] at hho6
  have ha6 : a 6=DecimalDigits.carry h (J-7) := by
    simp only [SevenColumn.lowDigit] at hho6
    omega
  have hhc7 : DecimalDigits.carry h 7=1 := by
    change SevenColumn.carry (h 6) (DecimalDigits.carry h 6)=1
    rw [hh6,hhc6]
  have hho7 := eo_growing h J 7 hh (by omega) (by decide) hhg
  change nextColumns h J 7=SevenColumn.lowDigit (h 7) (DecimalDigits.carry h 7)+
    SevenColumn.lowDigit (h 6) (DecimalDigits.carry h (J-7)) at hho7
  rw [hha 7 (by omega),hhc7,hh7,hh6] at hho7
  have ha7 : a 7=(9+DecimalDigits.carry h (J-7))%10 := by
    simp only [SevenColumn.lowDigit,Nat.zero_add] at hho7
    exact hho7
  have har7 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-7) (by omega)
  have har8 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-8) (by omega)
  have hat7 := eo_reverse a L 7 ha (by omega)
  have ha6sum : a 6+DecimalDigits.carry a (L-7)≤1 := by
    have hhcases : DecimalDigits.carry h (J-7)=0 ∨ DecimalDigits.carry h (J-7)=1 :=
      by omega
    rcases hhcases with hh0 | hh1
    · rw [hh0] at ha6
      omega
    · rw [hh1] at ha6 ha7
      have ha70 : a 7=0 := ha7
      rw [ha70] at hat7
      simp only [SevenColumn.carry] at hat7
      omega
  have hat6 := eo_reverse a L 6 ha (by omega)
  have haRev6 : DecimalDigits.carry a (L-6)=0 := by
    simp only [SevenColumn.carry] at hat6
    omega
  have hat5 := eo_reverse a L 5 ha (by omega)
  rw [ha5exact,haRev6] at hat5
  have haRev5 : DecimalDigits.carry a (L-5)=0 := by
    change 0=DecimalDigits.carry a (L-5) at hat5
    exact hat5.symm
  have hwordports :
      (DecimalDigits.carry f (L-5)=0 ∧ DecimalDigits.carry e (L-5)=1) ∨
      (DecimalDigits.carry f (L-5)=1 ∧ DecimalDigits.carry e (L-5)=0) := by
    rcases word.fifth_cases with hzero | honecase
    · rcases hzero.2.2 with hleft | hright
      · exact Or.inl ⟨hleft.1,hleft.2.1⟩
      · exact Or.inr ⟨hright.1,hright.2.1⟩
    · have hbad := honecase.1
      omega
  have hat4 := eo_reverse a L 4 ha (by omega)
  rw [word.previous.fourth_fifth,haRev5] at hat4
  have haRev4 : DecimalDigits.carry a (L-4)=1 := by
    change 1=DecimalDigits.carry a (L-4) at hat4
    exact hat4.symm
  have hao3 := eo_nongrowing a L 3 ha (by omega) han
  change nextColumns a L 3=SevenColumn.lowDigit (a 3) (DecimalDigits.carry a 3)+
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a (L-4)) at hao3
  rw [haf 3 (by omega),ha3,hac3,haRev4] at hao3
  have hf3 : f 3=12 := hao3
  have hao4 := eo_nongrowing a L 4 ha (by omega) han
  change nextColumns a L 4=SevenColumn.lowDigit (a 4) (DecimalDigits.carry a 4)+
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a (L-5)) at hao4
  rw [haf 4 (by omega),word.previous.fourth_fifth,hac4,haRev5] at hao4
  have hf4 : f 4=9 := hao4
  have hf0 := congrArg (fun xs : List Nat => xs.getD 0 0) hfp
  have hf1 := congrArg (fun xs : List Nat => xs.getD 1 0) hfp
  have hf2 := congrArg (fun xs : List Nat => xs.getD 2 0) hfp
  change f 0=2 at hf0
  change f 1=9 at hf1
  change f 2=5 at hf2
  have hfc3 : DecimalDigits.carry f 3=0 := by
    change (f 2+(f 1+(f 0+0)/10)/10)/10=0
    rw [hf0,hf1,hf2]
  have hfc4 : DecimalDigits.carry f 4=1 := by
    change SevenColumn.carry (f 3) (DecimalDigits.carry f 3)=1
    rw [hf3,hfc3]
  have hfc5 : DecimalDigits.carry f 5=1 := by
    change SevenColumn.carry (f 4) (DecimalDigits.carry f 4)=1
    rw [hf4,hfc4]
  have hao5 := eo_nongrowing a L 5 ha (by omega) han
  change nextColumns a L 5=SevenColumn.lowDigit (a 5) (DecimalDigits.carry a 5)+
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a (L-6)) at hao5
  rw [haf 5 (by omega),ha5exact,hac5,haRev6] at hao5
  have hf5 : f 5=9 := hao5
  have hfc6 : DecimalDigits.carry f 6=1 := by
    change SevenColumn.carry (f 5) (DecimalDigits.carry f 5)=1
    rw [hf5,hfc5]
  have hao6 := eo_nongrowing a L 6 ha (by omega) han
  change nextColumns a L 6=SevenColumn.lowDigit (a 6) (DecimalDigits.carry a 6)+
    SevenColumn.lowDigit (a 6) (DecimalDigits.carry a (L-7)) at hao6
  rw [haf 6 (by omega),hac6] at hao6
  have hf6 : f 6≤3 := by
    simp only [SevenColumn.lowDigit] at hao6
    omega
  have hfr7 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-7) (by omega)
  have hft6 := eo_reverse f L 6 hf (by omega)
  have hfRev6 : DecimalDigits.carry f (L-6)=0 := by
    simp only [SevenColumn.carry] at hft6
    omega
  have hft5 := eo_reverse f L 5 hf (by omega)
  rw [hf5,hfRev6] at hft5
  have hfRev5 : DecimalDigits.carry f (L-5)=0 := by
    change 0=DecimalDigits.carry f (L-5) at hft5
    exact hft5.symm
  have heRev5 : DecimalDigits.carry e (L-5)=1 := by
    rcases hwordports with h01 | h10
    · exact h01.2
    · omega
  have hfo5 := eo_nongrowing f L 5 hf (by omega) hfn
  change nextColumns f L 5=SevenColumn.lowDigit (f 5) (DecimalDigits.carry f 5)+
    SevenColumn.lowDigit (f 5) (DecimalDigits.carry f (L-6)) at hfo5
  rw [hfe 5 (by omega),hf5,hfc5,hfRev6] at hfo5
  have he5 : e 5=9 := hfo5
  have her6 := DecimalDigits.carry_bounded e L he.2.2.1 (L-6) (by omega)
  have het5 := eo_reverse e L 5 he (by omega)
  rw [he5,heRev5] at het5
  have heRev6 : DecimalDigits.carry e (L-6)=1 := by
    simp only [SevenColumn.carry] at het5
    omega
  have hfo6 := eo_nongrowing f L 6 hf (by omega) hfn
  change nextColumns f L 6=SevenColumn.lowDigit (f 6) (DecimalDigits.carry f 6)+
    SevenColumn.lowDigit (f 6) (DecimalDigits.carry f (L-7)) at hfo6
  rw [hfe 6 (by omega),hfc6] at hfo6
  have he6 : e 6≤8 := by
    simp only [SevenColumn.lowDigit] at hfo6
    omega
  have her7 := DecimalDigits.carry_bounded e L he.2.2.1 (L-7) (by omega)
  have het6 := eo_reverse e L 6 he (by omega)
  rw [heRev6] at het6
  simp only [SevenColumn.carry] at het6
  omega

#print axioms emitted_bzero_eighth_impossible

end Actual196C2BZeroEighthObstruction
