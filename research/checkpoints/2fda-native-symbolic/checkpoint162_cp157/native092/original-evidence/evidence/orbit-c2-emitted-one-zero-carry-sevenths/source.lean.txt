import P196.Actual196C2BZeroOneZeroScalar
import P196.Actual196C2BZeroEmittedNine
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
The SAME one-zero seventh frame generalized from source
10a4428dcd9b6b8471858d49f2fe51e75b266abd. Only the source-prefix premise is
replaced by the source fifth8 and lower carry6=0 that its proof actually uses.
The complete following frame, every map, the bound12, and the exact 0/1/1
whole-word dual call at index7 are retained. Reused proof content has zero
new credit. No new entrance or choice of an original bit is inferred.
The sole whole-word call now directly reuses accepted source
68929025d6c503e3f27b7f4cfcdfd5ba4d421804 at start6, which is the same
seventh-column frame. Original source841e custody remains unresolved;
no generic tail theorem is reconstructed or recompiled here.
-/
namespace Actual196C2EmittedOneZeroCarrySevenths

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BZeroEmittedNine Actual196C2BZeroOneZeroScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem oz_prefix_four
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

private theorem oz_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem oz_growing (q : Nat → Nat) (K i : Nat)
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

private theorem oz_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem oz_prefix_six_carry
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

structure OneZeroSeventhFrame
    (K V J : Nat) (w z y bd v u q r : Nat → Nat) : Prop where
  source_seventh : w 6=9
  source_reverse_six : DecimalDigits.carry w (K-6)=1
  source_reverse_seven : DecimalDigits.carry w (K-7)=1
  terminal_seventh : z 6=18
  terminal_reverse_seven : DecimalDigits.carry z (V-7)=0
  middle_seventh : y 6=17
  middle_reverse_seven : DecimalDigits.carry y (V-7)=1
  earlier_seventh : bd 6=15
  earlier_reverse_seven : DecimalDigits.carry bd (V-7)=1
  growing_seventh : v 6=11
  upper_seventh : u 6=2
  first_reverse_six : DecimalDigits.carry q (J-6)=0
  second_reverse_six : DecimalDigits.carry r (J-6)=1
  first_seventh : q 6=4+DecimalDigits.carry u (J-7)
  second_seventh : r 6=8+2*DecimalDigits.carry u (J-7)+DecimalDigits.carry q (J-7)
  following_ports : DecimalDigits.carry u (J-7)=1 ∨ DecimalDigits.carry q (J-7)=1

theorem emitted_one_zero_sevenths
    (K V J : Nat) (hK : 8≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (w z y bd v u q r h a : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (outer : EmittedNineOuterFrame J u q r h a)
    (hw : Admissible K w)
    (hz : Admissible V z) (hy : Admissible V y)
    (hbd : Admissible V bd) (hv : Admissible V v)
    (hu : Admissible J u) (hq : Admissible J q) (hr : Admissible J r)
    (hw5 : w 5=8) (hwc6 : DecimalDigits.carry w 6=0)
    (hw6bound : w 6≤12)
    (hqp : wordPrefix q 4=[2,13,9,3]) (hrp : wordPrefix r 4=[5,6,9,7])
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0) (hyn : DecimalDigits.carry y V=0)
    (hbdn : DecimalDigits.carry bd V=0) (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0) (hqn : DecimalDigits.carry q J=0)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hybd : ∀ i, i<V → nextColumns y V i=bd i)
    (hbdv : ∀ i, i<V → nextColumns bd V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hone : u 5=1) (hupper : DecimalDigits.carry u (J-6)=0)
    (hports :
      (DecimalDigits.carry q (J-6)=0 ∧ DecimalDigits.carry r (J-6)=1) ∨
      DecimalDigits.carry q (J-6)=1) :
    OneZeroSeventhFrame K V J w z y bd v u q r := by
  have hV : 8≤V := by omega
  have hJ : 8≤J := by omega
  obtain ⟨delta,_epsilon,_hd,_he,hup,_hvr5,hvr6,_hur5,_hur6,_hpositive⟩ :=
    frame.residual
  have hu5d := congrArg (fun xs : List Nat => xs.getD 5 0) hup
  change u 5=delta at hu5d
  have hd1 : delta=1 := by omega
  have hup1 : wordPrefix u 6=[1,6,14,11,3,1] := by
    simpa only [hd1] using hup
  have hvRev6 : DecimalDigits.carry v (V-6)=1 := by omega
  obtain ⟨d0,e0,kappa,_lam,_hd0,_he0,hk,_hl,_hpositive0,hu5,hur6,_hqr6,_hrr6,
    hq5,hr5,_hh5,_ha5⟩ := outer.residual
  have hd0 : d0=1 := by omega
  have he0 : e0=0 := by omega
  have hq5exact : q 5=2 := by omega
  have hr5exact : r 5=4+kappa := by omega
  obtain ⟨_hz5,hzc6⟩ := oz_prefix_six_carry z 1 5 9 12 10 11 frame.terminal_prefix
  obtain ⟨_hy5,hyc6⟩ := oz_prefix_six_carry y 2 11 9 5 2 4 frame.middle_prefix
  obtain ⟨_hbd5,hbdc6⟩ := oz_prefix_six_carry bd 5 2 9 11 4 9 frame.earlier_prefix
  obtain ⟨hv5,_hvc6⟩ := oz_prefix_six_carry v 10 5 9 2 10 9 frame.growing_prefix
  obtain ⟨_hu5,huc6⟩ := oz_prefix_six_carry u 1 6 14 11 3 1 hup1
  change DecimalDigits.carry z 6=1 at hzc6
  change DecimalDigits.carry y 6=0 at hyc6
  change DecimalDigits.carry bd 6=0 at hbdc6
  change DecimalDigits.carry u 6=0 at huc6
  obtain ⟨_hq2,_hq3,_hqc3,hqc4⟩ := oz_prefix_four q 2 13 9 3 hqp
  obtain ⟨_hr2,_hr3,_hrc3,hrc4⟩ := oz_prefix_four r 5 6 9 7 hrp
  change DecimalDigits.carry q 4=0 at hqc4
  change DecimalDigits.carry r 4=0 at hrc4
  have hqc6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (SevenColumn.carry (q 4)
      (DecimalDigits.carry q 4))=0
    rw [hq5exact,outer.first_fifth,hqc4]
    simp only [SevenColumn.carry] <;> decide
  have _hrc6 : DecimalDigits.carry r 6=0 := by
    change SevenColumn.carry (r 5) (SevenColumn.carry (r 4)
      (DecimalDigits.carry r 4))=0
    rw [hr5exact,outer.second_fifth,hrc4]
    simp only [SevenColumn.carry]
    omega
  have hwr7 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-7) (by omega)
  have hwt6 := oz_reverse w K 6 hw (by omega)
  have hzr7 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-7) (by omega)
  have hzt6 := oz_reverse z V 6 hz (by omega)
  have hyr7 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-7) (by omega)
  have hyt6 := oz_reverse y V 6 hy (by omega)
  have hbdr7 := DecimalDigits.carry_bounded bd V hbd.2.2.1 (V-7) (by omega)
  have hbdt6 := oz_reverse bd V 6 hbd (by omega)
  have hvr7 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-7) (by omega)
  have hvt6 := oz_reverse v V 6 hv (by omega)
  have hur7 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-7) (by omega)
  have hut6 := oz_reverse u J 6 hu (by omega)
  have hqr7 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-7) (by omega)
  have hqt6 := oz_reverse q J 6 hq (by omega)
  have hrr7 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-7) (by omega)
  have hrt6 := oz_reverse r J 6 hr (by omega)
  have hwr6 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-6) (by omega)
  have hqr6bit := DecimalDigits.carry_bounded q J hq.2.2.1 (J-6) (by omega)
  have hrr6bit := DecimalDigits.carry_bounded r J hr.2.2.1 (J-6) (by omega)
  rw [frame.terminal_reverse_six] at hzt6
  rw [frame.middle_reverse_six] at hyt6
  rw [frame.earlier_reverse_six] at hbdt6
  rw [hvRev6] at hvt6
  rw [hupper] at hut6
  have hwo6 := oz_growing w K 6 hw (by omega) (by decide) hwg
  change nextColumns w K 6=SevenColumn.lowDigit (w 6) (DecimalDigits.carry w 6)+
    SevenColumn.lowDigit (w 5) (DecimalDigits.carry w (K-6)) at hwo6
  rw [hwz 6 (by omega),hwc6,hw5] at hwo6
  have hzo6 := oz_nongrowing z V 6 hz (by omega) hzn
  change nextColumns z V 6=SevenColumn.lowDigit (z 6) (DecimalDigits.carry z 6)+
    SevenColumn.lowDigit (z 6) (DecimalDigits.carry z (V-7)) at hzo6
  rw [hzy 6 (by omega),hzc6] at hzo6
  have hyo6 := oz_nongrowing y V 6 hy (by omega) hyn
  change nextColumns y V 6=SevenColumn.lowDigit (y 6) (DecimalDigits.carry y 6)+
    SevenColumn.lowDigit (y 6) (DecimalDigits.carry y (V-7)) at hyo6
  rw [hybd 6 (by omega),hyc6] at hyo6
  have hbdo6 := oz_nongrowing bd V 6 hbd (by omega) hbdn
  change nextColumns bd V 6=SevenColumn.lowDigit (bd 6) (DecimalDigits.carry bd 6)+
    SevenColumn.lowDigit (bd 6) (DecimalDigits.carry bd (V-7)) at hbdo6
  rw [hbdv 6 (by omega),hbdc6] at hbdo6
  have hvo6 := oz_growing v V 6 hv (by omega) (by decide) hvg
  change nextColumns v V 6=SevenColumn.lowDigit (v 6) (DecimalDigits.carry v 6)+
    SevenColumn.lowDigit (v 5) (DecimalDigits.carry v (V-6)) at hvo6
  rw [hvu 6 (by omega),frame.growing_lower_six,hv5,hvRev6] at hvo6
  have huo6 := oz_nongrowing u J 6 hu (by omega) hun
  change nextColumns u J 6=SevenColumn.lowDigit (u 6) (DecimalDigits.carry u 6)+
    SevenColumn.lowDigit (u 6) (DecimalDigits.carry u (J-7)) at huo6
  rw [huq 6 (by omega),huc6] at huo6
  have hqo6 := oz_nongrowing q J 6 hq (by omega) hqn
  change nextColumns q J 6=SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q (J-7)) at hqo6
  rw [hqr 6 (by omega),hqc6] at hqo6
  have hcases := one_zero_seventh_cases
    (w 6) (z 6) (y 6) (bd 6) (v 6) (u 6) (q 6) (r 6)
    (DecimalDigits.carry w (K-6)) (DecimalDigits.carry q (J-6))
    (DecimalDigits.carry r (J-6))
    (DecimalDigits.carry w (K-7)) (DecimalDigits.carry z (V-7))
    (DecimalDigits.carry y (V-7)) (DecimalDigits.carry bd (V-7))
    (DecimalDigits.carry v (V-7)) (DecimalDigits.carry u (J-7))
    (DecimalDigits.carry q (J-7)) (DecimalDigits.carry r (J-7))
    hw6bound (hz.2.2.1 6 (by omega)) (hy.2.2.1 6 (by omega))
    (hbd.2.2.1 6 (by omega)) (hv.2.2.1 6 (by omega))
    (hu.2.2.1 6 (by omega)) (hq.2.2.1 6 (by omega)) (hr.2.2.1 6 (by omega))
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    hports hwt6 hwo6 hzt6 hzo6 hyt6 hyo6 hbdt6 hbdo6 hvt6 hvo6
    hut6 huo6 hqt6 hqo6 hrt6
  obtain ⟨hw6,hwRev6,hwRev7,hz6,hcase⟩ := hcases
  rcases hcase with hzRev7 | hrest
  · have hwc7 : DecimalDigits.carry w 7=0 := by
      change SevenColumn.carry (w 6) (DecimalDigits.carry w 6)=0
      rw [hw6,hwc6]
      simp only [SevenColumn.carry] <;> decide
    exact False.elim
      (P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_tail_impossible
        w z K V 6 hw hz hKV.symm
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hK) hwg hwz
        hw6 hwc7 hwRev7 hzRev7)
  · obtain ⟨hzRev7,hy6,hyRev7,hbd6,hbdRev7,hv6,hu6,hqRev6,hrRev6,
      hq6,hr6,hnext⟩ := hrest
    exact ⟨hw6,hwRev6,hwRev7,hz6,hzRev7,hy6,hyRev7,
      hbd6,hbdRev7,hv6,hu6,hqRev6,hrRev6,hq6,hr6,hnext⟩

#print axioms emitted_one_zero_sevenths

end Actual196C2EmittedOneZeroCarrySevenths
