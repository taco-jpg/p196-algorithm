import P196.Actual196C2BZeroZeroOneScalar
import P196.Actual196C2BZeroEmittedWindow

/-!
The SAME zero-one contradiction generalized from the original b-zero proof.
The former source-prefix premise is replaced by exactly its two used consequences:
source fifth8 and lower carry6=0. All full maps, admissible words, source bound,
ordinary-word guard, and downstream history remain unchanged.
The original proof and private utilities are attributed to source
6badcef3434e45f34dc3c6b94a8d6695742d1c33; reused content has zero new credit.
The imported scalar keeps its current independently repaired exact interface.
-/
namespace Actual196C2EmittedZeroOneCarryObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196OneGrowthFirstHitWord
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196C2BZeroEmittedWindowScalar Actual196C2BZeroZeroOneScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem zo_prefix_four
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

private theorem zo_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem zo_growing (q : Nat → Nat) (K i : Nat)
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

private theorem zo_nongrowing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem zo_prefix_four_of_three
    (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) :
    wordPrefix q 4=[a,b,c,q 3] := by
  have h := congrArg (fun xs : List Nat => xs++[q 3]) hp
  change wordPrefix q 4=[a,b,c,q 3] at h
  exact h

private theorem zo_prefix_six_carry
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

structure ZeroOneOriginalSixths
    (L : Nat) (p e f a h r q : Nat → Nat) : Prop where
  q_sixth : q 5=1
  r_sixth : r 5=2
  h_sixth : h 5=6
  a_sixth : a 5=14
  a_reverse_six : DecimalDigits.carry a (L-6)=0
  a_lower_six : DecimalDigits.carry a 6=1
  f_sixth : f 5=9
  f_lower_six : DecimalDigits.carry f 6=1
  f_reverse_six : DecimalDigits.carry f (L-6)=0
  e_sixth : e 5=9
  e_lower_six : DecimalDigits.carry e 6=0
  e_reverse_six : DecimalDigits.carry e (L-6)=0
  p_fourth : p 3=11
  p_fifth : p 4=2
  p_sixth : p 5=18
  p_lower_five : DecimalDigits.carry p 5=0
  p_lower_six : DecimalDigits.carry p 6=1

private theorem zero_one_original_sixths
    (L J : Nat) (hL : 8≤L) (hJ : 8≤J)
    (p e f a h r q u : Nat → Nat)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (he : Admissible L e) (hf : Admissible L f)
    (ha : Admissible L a) (hh : Admissible J h)
    (hpp : wordPrefix p 3=[9,17,3])
    (hep : wordPrefix e 3=[4,18,11])
    (hfp : wordPrefix f 3=[2,9,5])
    (hap : wordPrefix a 4=[1,4,12,15])
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hzero : u 5=0) :
    ZeroOneOriginalSixths L p e f a h r q := by
  have _retained_hJ := hJ
  have hports : DecimalDigits.carry u (J-6)=1 ∧
      DecimalDigits.carry q (J-6)=0 ∧ DecimalDigits.carry r (J-6)=1 := by
    rcases word.ports with ⟨_hd,heps,hk,hl⟩ | ⟨hd,_⟩ | ⟨hd,_⟩
    · exact ⟨heps,hk,hl⟩
    · omega
    · omega
  obtain ⟨delta,epsilon,kappa,lam,_hd,_he,_hk,_hl,_hpositive,hu5,hur6,hqr6,hrr6,
    hq5,hr5,hh5,ha5⟩ := word.previous.residual
  have hd0 : delta=0 := by omega
  have he1 : epsilon=1 := by omega
  have hk0 : kappa=0 := by omega
  have hl1 : lam=1 := by omega
  have hq5exact : q 5=1 := by omega
  have hr5exact : r 5=2 := by omega
  have hh5exact : h 5=6 := by omega
  have hhr6 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-6) (by omega)
  have hht5 := zo_reverse h J 5 hh (by omega)
  rw [hh5exact] at hht5
  have hhrev5 : DecimalDigits.carry h (J-5)=0 := by
    simp only [SevenColumn.carry,Nat.reduceAdd] at hht5
    omega
  have ha5exact : a 5=14 := by
    rw [hh5exact,hhrev5] at ha5
    omega
  have hcase : DecimalDigits.carry a (L-5)=1 ∧
      DecimalDigits.carry f (L-5)=0 ∧ DecimalDigits.carry e (L-5)=0 ∧
      p 3=11 ∧ p 4=2 := by
    rcases word.fifth_cases with ⟨_halpha,ha9,_⟩ |
      ⟨halpha,hbeta,heta,hp3,hp4,_⟩
    · omega
    · exact ⟨halpha,hbeta,heta,hp3,hp4⟩
  obtain ⟨haRev5,hfRev5,heRev5,hp3,hp4⟩ := hcase
  obtain ⟨_ha2,ha3,hac3,hac4⟩ := zo_prefix_four a 1 4 12 15 hap
  change DecimalDigits.carry a 3=1 at hac3
  change DecimalDigits.carry a 4=1 at hac4
  have hac5 : DecimalDigits.carry a 5=1 := by
    change SevenColumn.carry (a 4) (DecimalDigits.carry a 4)=1
    rw [word.previous.fourth_fifth,hac4]
    simp only [SevenColumn.carry] <;> decide
  have hac6 : DecimalDigits.carry a 6=1 := by
    change SevenColumn.carry (a 5) (DecimalDigits.carry a 5)=1
    rw [ha5exact,hac5]
    simp only [SevenColumn.carry] <;> decide
  have hat4 := zo_reverse a L 4 ha (by omega)
  rw [word.previous.fourth_fifth,haRev5] at hat4
  have haRev4 : DecimalDigits.carry a (L-4)=1 := hat4.symm
  have hao3 := zo_nongrowing a L 3 ha (by omega) han
  change nextColumns a L 3=SevenColumn.lowDigit (a 3) (DecimalDigits.carry a 3)+
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a (L-4)) at hao3
  rw [haf 3 (by omega),ha3,hac3,haRev4] at hao3
  have hf3 : f 3=12 := by simpa only [SevenColumn.lowDigit] using hao3
  have hao4 := zo_nongrowing a L 4 ha (by omega) han
  change nextColumns a L 4=SevenColumn.lowDigit (a 4) (DecimalDigits.carry a 4)+
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a (L-5)) at hao4
  rw [haf 4 (by omega),word.previous.fourth_fifth,hac4,haRev5] at hao4
  have hf4 : f 4=10 := by simpa only [SevenColumn.lowDigit] using hao4
  have hfp4 := zo_prefix_four_of_three f 2 9 5 hfp
  obtain ⟨_hf2,_hf3,hfc3,hfc4⟩ := zo_prefix_four f 2 9 5 (f 3) hfp4
  change DecimalDigits.carry f 3=0 at hfc3
  change DecimalDigits.carry f 4=SevenColumn.carry (f 3) 0 at hfc4
  rw [hf3] at hfc4
  change DecimalDigits.carry f 4=1 at hfc4
  have hfc5 : DecimalDigits.carry f 5=1 := by
    change SevenColumn.carry (f 4) (DecimalDigits.carry f 4)=1
    rw [hf4,hfc4]
    simp only [SevenColumn.carry] <;> decide
  have hao5 := zo_nongrowing a L 5 ha (by omega) han
  change nextColumns a L 5=SevenColumn.lowDigit (a 5) (DecimalDigits.carry a 5)+
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a (L-6)) at hao5
  rw [haf 5 (by omega),ha5exact,hac5] at hao5
  have hft5 := zo_reverse f L 5 hf (by omega)
  rw [hfRev5] at hft5
  have har6 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-6) (by omega)
  have hfr6 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-6) (by omega)
  have hsix : DecimalDigits.carry a (L-6)=0 ∧ f 5=9 ∧
      DecimalDigits.carry f (L-6)=0 := by
    simp only [SevenColumn.lowDigit] at hao5
    simp only [SevenColumn.carry,Nat.reduceAdd] at hft5
    omega
  have hfc6 : DecimalDigits.carry f 6=1 := by
    change SevenColumn.carry (f 5) (DecimalDigits.carry f 5)=1
    rw [hsix.2.1,hfc5]
    simp only [SevenColumn.carry] <;> decide
  have hft4 := zo_reverse f L 4 hf (by omega)
  rw [hf4,hfRev5] at hft4
  have hfRev4 : DecimalDigits.carry f (L-4)=1 := hft4.symm
  have hfo3 := zo_nongrowing f L 3 hf (by omega) hfn
  change nextColumns f L 3=SevenColumn.lowDigit (f 3) (DecimalDigits.carry f 3)+
    SevenColumn.lowDigit (f 3) (DecimalDigits.carry f (L-4)) at hfo3
  rw [hfe 3 (by omega),hf3,hfc3,hfRev4] at hfo3
  have he3 : e 3=5 := by simpa only [SevenColumn.lowDigit] using hfo3
  have hfo4 := zo_nongrowing f L 4 hf (by omega) hfn
  change nextColumns f L 4=SevenColumn.lowDigit (f 4) (DecimalDigits.carry f 4)+
    SevenColumn.lowDigit (f 4) (DecimalDigits.carry f (L-5)) at hfo4
  rw [hfe 4 (by omega),hf4,hfc4,hfRev5] at hfo4
  have he4 : e 4=1 := by simpa only [SevenColumn.lowDigit] using hfo4
  have hep4 := zo_prefix_four_of_three e 4 18 11 hep
  obtain ⟨_he2,_he3,hec3,hec4⟩ := zo_prefix_four e 4 18 11 (e 3) hep4
  change DecimalDigits.carry e 3=1 at hec3
  change DecimalDigits.carry e 4=SevenColumn.carry (e 3) 1 at hec4
  rw [he3] at hec4
  change DecimalDigits.carry e 4=0 at hec4
  have hec5 : DecimalDigits.carry e 5=0 := by
    change SevenColumn.carry (e 4) (DecimalDigits.carry e 4)=0
    rw [he4,hec4]
    simp only [SevenColumn.carry] <;> decide
  have hfo5 := zo_nongrowing f L 5 hf (by omega) hfn
  change nextColumns f L 5=SevenColumn.lowDigit (f 5) (DecimalDigits.carry f 5)+
    SevenColumn.lowDigit (f 5) (DecimalDigits.carry f (L-6)) at hfo5
  rw [hfe 5 (by omega),hsix.2.1,hfc5,hsix.2.2] at hfo5
  have he5 : e 5=9 := by simpa only [SevenColumn.lowDigit] using hfo5
  have het5 := zo_reverse e L 5 he (by omega)
  rw [he5,heRev5] at het5
  have her6 := DecimalDigits.carry_bounded e L he.2.2.1 (L-6) (by omega)
  have heRev6 : DecimalDigits.carry e (L-6)=0 := by
    simp only [SevenColumn.carry,Nat.reduceAdd] at het5
    omega
  have hec6 : DecimalDigits.carry e 6=0 := by
    change SevenColumn.carry (e 5) (DecimalDigits.carry e 5)=0
    rw [he5,hec5]
    simp only [SevenColumn.carry] <;> decide
  have heo5 := zo_nongrowing e L 5 he (by omega) hen
  change nextColumns e L 5=SevenColumn.lowDigit (e 5) (DecimalDigits.carry e 5)+
    SevenColumn.lowDigit (e 5) (DecimalDigits.carry e (L-6)) at heo5
  rw [hepmap 5 (by omega),he5,hec5,heRev6] at heo5
  have hp5 : p 5=18 := by simpa only [SevenColumn.lowDigit] using heo5
  have hpp4 := zo_prefix_four_of_three p 9 17 3 hpp
  obtain ⟨_hp2,_hp3,_hpc3,hpc4⟩ := zo_prefix_four p 9 17 3 (p 3) hpp4
  change DecimalDigits.carry p 4=SevenColumn.carry (p 3) 0 at hpc4
  rw [hp3] at hpc4
  change DecimalDigits.carry p 4=1 at hpc4
  have hpc5 : DecimalDigits.carry p 5=0 := by
    change SevenColumn.carry (p 4) (DecimalDigits.carry p 4)=0
    rw [hp4,hpc4]
    simp only [SevenColumn.carry] <;> decide
  have hpc6 : DecimalDigits.carry p 6=1 := by
    change SevenColumn.carry (p 5) (DecimalDigits.carry p 5)=1
    rw [hp5,hpc5]
    simp only [SevenColumn.carry] <;> decide
  exact ⟨hq5exact,hr5exact,hh5exact,ha5exact,hsix.1,hac6,
    hsix.2.1,hfc6,hsix.2.2,he5,hec6,heRev6,hp3,hp4,hp5,hpc5,hpc6⟩

theorem emitted_zero_one_impossible
    (K V J L : Nat) (hK : 8≤K)
    (hKV : K+1=V) (hVJ : V+1=J) (hJL : J+1=L)
    (w z y bd v u q r h a f e p : Nat → Nat)
    (frame : EmittedNineFrame K V J w z y bd v u)
    (word : EmittedNineWordFrame L J p e f a h r q u)
    (hw : Admissible K w)
    (hz : Admissible V z) (hy : Admissible V y)
    (hbd : Admissible V bd) (hv : Admissible V v)
    (hu : Admissible J u) (hq : Admissible J q)
    (hr : Admissible J r) (hh : Admissible J h)
    (ha : Admissible L a) (hf : Admissible L f)
    (he : Admissible L e) (hp : Admissible L p)
    (hw5 : w 5=8) (hwc6 : DecimalDigits.carry w 6=0)
    (hw6bound : w 6≤12)
    (hqp : wordPrefix q 4=[2,13,9,3])
    (hrp : wordPrefix r 4=[5,6,9,7])
    (hhp : wordPrefix h 4=[10,12,18,15])
    (hap : wordPrefix a 4=[1,4,12,15])
    (hfp : wordPrefix f 3=[2,9,5])
    (hep : wordPrefix e 3=[4,18,11])
    (hpp : wordPrefix p 3=[9,17,3])
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbdn : DecimalDigits.carry bd V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (hpg : DecimalDigits.carry p L=1)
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
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hword : LowGrowthWord (nextColumns p L) (L+1))
    (hzero : u 5=0) : False := by
  have hV : 8≤V := by omega
  have hJ : 8≤J := by omega
  have hL : 8≤L := by omega
  have data := zero_one_original_sixths L J hL hJ p e f a h r q u word
    he hf ha hh hpp hep hfp hap han hfn hen haf hfe hepmap hzero
  have hports : DecimalDigits.carry u (J-6)=1 ∧
      DecimalDigits.carry q (J-6)=0 ∧ DecimalDigits.carry r (J-6)=1 := by
    rcases word.ports with ⟨_hd,heps,hk,hl⟩ | ⟨hd,_⟩ | ⟨hd,_⟩
    · exact ⟨heps,hk,hl⟩
    · omega
    · omega
  obtain ⟨delta,_epsilon,_hd,_he,hup,_hvr5,hvr6,_hur5,_hur6,_hpositive⟩ :=
    frame.residual
  have hu5d := congrArg (fun xs : List Nat => xs.getD 5 0) hup
  change u 5=delta at hu5d
  have hd0 : delta=0 := by omega
  have hup0 : wordPrefix u 6=[1,6,14,11,3,0] := by
    simpa only [hd0] using hup
  have hvRev6 : DecimalDigits.carry v (V-6)=0 := by omega
  obtain ⟨_hz5,hzc6⟩ := zo_prefix_six_carry z 1 5 9 12 10 11 frame.terminal_prefix
  obtain ⟨_hy5,hyc6⟩ := zo_prefix_six_carry y 2 11 9 5 2 4 frame.middle_prefix
  obtain ⟨_hbd5,hbdc6⟩ := zo_prefix_six_carry bd 5 2 9 11 4 9 frame.earlier_prefix
  obtain ⟨hv5,_hvc6⟩ := zo_prefix_six_carry v 10 5 9 2 10 9 frame.growing_prefix
  obtain ⟨_hu5,huc6⟩ := zo_prefix_six_carry u 1 6 14 11 3 0 hup0
  change DecimalDigits.carry z 6=1 at hzc6
  change DecimalDigits.carry y 6=0 at hyc6
  change DecimalDigits.carry bd 6=0 at hbdc6
  change DecimalDigits.carry u 6=0 at huc6
  obtain ⟨_hq2,_hq3,_hqc3,hqc4⟩ := zo_prefix_four q 2 13 9 3 hqp
  obtain ⟨_hr2,_hr3,_hrc3,hrc4⟩ := zo_prefix_four r 5 6 9 7 hrp
  obtain ⟨_hh2,_hh3,_hhc3,hhc4⟩ := zo_prefix_four h 10 12 18 15 hhp
  change DecimalDigits.carry q 4=0 at hqc4
  change DecimalDigits.carry r 4=0 at hrc4
  change DecimalDigits.carry h 4=1 at hhc4
  have hqc6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (SevenColumn.carry (q 4)
      (DecimalDigits.carry q 4))=0
    rw [data.q_sixth,word.previous.first_fifth,hqc4]
    simp only [SevenColumn.carry] <;> decide
  have hrc6 : DecimalDigits.carry r 6=0 := by
    change SevenColumn.carry (r 5) (SevenColumn.carry (r 4)
      (DecimalDigits.carry r 4))=0
    rw [data.r_sixth,word.previous.second_fifth,hrc4]
    simp only [SevenColumn.carry] <;> decide
  have hhc6 : DecimalDigits.carry h 6=0 := by
    change SevenColumn.carry (h 5) (SevenColumn.carry (h 4)
      (DecimalDigits.carry h 4))=0
    rw [data.h_sixth,word.previous.third_fifth,hhc4]
    simp only [SevenColumn.carry] <;> decide
  have hwr7 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-7) (by omega)
  have hwt6 := zo_reverse w K 6 hw (by omega)
  have hzr7 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-7) (by omega)
  have hzt6 := zo_reverse z V 6 hz (by omega)
  have hyr7 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-7) (by omega)
  have hyt6 := zo_reverse y V 6 hy (by omega)
  have hbdr7 := DecimalDigits.carry_bounded bd V hbd.2.2.1 (V-7) (by omega)
  have hbdt6 := zo_reverse bd V 6 hbd (by omega)
  have hvr7 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-7) (by omega)
  have hvt6 := zo_reverse v V 6 hv (by omega)
  have hur7 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-7) (by omega)
  have hut6 := zo_reverse u J 6 hu (by omega)
  have hqr7 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-7) (by omega)
  have hqt6 := zo_reverse q J 6 hq (by omega)
  have hrr7 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-7) (by omega)
  have hrt6 := zo_reverse r J 6 hr (by omega)
  have hhr7 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-7) (by omega)
  have hht6 := zo_reverse h J 6 hh (by omega)
  have har7 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-7) (by omega)
  have hat6 := zo_reverse a L 6 ha (by omega)
  have hwr6 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-6) (by omega)
  have hhr6 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-6) (by omega)
  rw [frame.terminal_reverse_six] at hzt6
  rw [frame.middle_reverse_six] at hyt6
  rw [frame.earlier_reverse_six] at hbdt6
  rw [hvRev6] at hvt6
  rw [hports.1] at hut6
  rw [hports.2.1] at hqt6
  rw [hports.2.2] at hrt6
  rw [data.a_reverse_six] at hat6
  have hwo6 := zo_growing w K 6 hw (by omega) (by decide) hwg
  change nextColumns w K 6=SevenColumn.lowDigit (w 6) (DecimalDigits.carry w 6)+
    SevenColumn.lowDigit (w 5) (DecimalDigits.carry w (K-6)) at hwo6
  rw [hwz 6 (by omega),hwc6,hw5] at hwo6
  have hzo6 := zo_nongrowing z V 6 hz (by omega) hzn
  change nextColumns z V 6=SevenColumn.lowDigit (z 6) (DecimalDigits.carry z 6)+
    SevenColumn.lowDigit (z 6) (DecimalDigits.carry z (V-7)) at hzo6
  rw [hzy 6 (by omega),hzc6] at hzo6
  have hyo6 := zo_nongrowing y V 6 hy (by omega) hyn
  change nextColumns y V 6=SevenColumn.lowDigit (y 6) (DecimalDigits.carry y 6)+
    SevenColumn.lowDigit (y 6) (DecimalDigits.carry y (V-7)) at hyo6
  rw [hybd 6 (by omega),hyc6] at hyo6
  have hbdo6 := zo_nongrowing bd V 6 hbd (by omega) hbdn
  change nextColumns bd V 6=SevenColumn.lowDigit (bd 6) (DecimalDigits.carry bd 6)+
    SevenColumn.lowDigit (bd 6) (DecimalDigits.carry bd (V-7)) at hbdo6
  rw [hbdv 6 (by omega),hbdc6] at hbdo6
  have hvo6 := zo_growing v V 6 hv (by omega) (by decide) hvg
  change nextColumns v V 6=SevenColumn.lowDigit (v 6) (DecimalDigits.carry v 6)+
    SevenColumn.lowDigit (v 5) (DecimalDigits.carry v (V-6)) at hvo6
  rw [hvu 6 (by omega),frame.growing_lower_six,hv5,hvRev6] at hvo6
  have huo6 := zo_nongrowing u J 6 hu (by omega) hun
  change nextColumns u J 6=SevenColumn.lowDigit (u 6) (DecimalDigits.carry u 6)+
    SevenColumn.lowDigit (u 6) (DecimalDigits.carry u (J-7)) at huo6
  rw [huq 6 (by omega),huc6] at huo6
  have hqo6 := zo_nongrowing q J 6 hq (by omega) hqn
  change nextColumns q J 6=SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q (J-7)) at hqo6
  rw [hqr 6 (by omega),hqc6] at hqo6
  have hro6 := zo_nongrowing r J 6 hr (by omega) hrn
  change nextColumns r J 6=SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 6) (DecimalDigits.carry r (J-7)) at hro6
  rw [hrh 6 (by omega),hrc6] at hro6
  have hho6 := zo_growing h J 6 hh (by omega) (by decide) hhg
  change nextColumns h J 6=SevenColumn.lowDigit (h 6) (DecimalDigits.carry h 6)+
    SevenColumn.lowDigit (h 5) (DecimalDigits.carry h (J-6)) at hho6
  rw [hha 6 (by omega),hhc6,data.h_sixth] at hho6
  have hcases := zero_one_seventh_cases
    (w 6) (z 6) (y 6) (bd 6) (v 6) (u 6) (q 6) (r 6) (h 6) (a 6)
    (DecimalDigits.carry w (K-6)) (DecimalDigits.carry h (J-6))
    (DecimalDigits.carry w (K-7)) (DecimalDigits.carry z (V-7))
    (DecimalDigits.carry y (V-7)) (DecimalDigits.carry bd (V-7))
    (DecimalDigits.carry v (V-7)) (DecimalDigits.carry u (J-7))
    (DecimalDigits.carry q (J-7)) (DecimalDigits.carry r (J-7))
    (DecimalDigits.carry h (J-7)) (DecimalDigits.carry a (L-7))
    hw6bound (hz.2.2.1 6 (by omega)) (hy.2.2.1 6 (by omega))
    (hbd.2.2.1 6 (by omega)) (hv.2.2.1 6 (by omega))
    (hu.2.2.1 6 (by omega)) (hq.2.2.1 6 (by omega))
    (hr.2.2.1 6 (by omega)) (hh.2.2.1 6 (by omega))
    (ha.2.2.1 6 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hwt6 hwo6 hzt6 hzo6 hyt6 hyo6 hbdt6 hbdo6 hvt6 hvo6 hut6 huo6
    hqt6 hqo6 hrt6 hro6 hht6 hho6 hat6
  obtain ⟨hw6,_hwRev6,hwRev7,hz6,hcases⟩ := hcases
  rcases hcases with ⟨hzRev7,hy6,hyRev7,hbd6,hv6,huRev7⟩ |
    ⟨_hzRev7,_hy6,_hyRev7,_hbd6,_hbdRev7,_hv6,_hu6,_huRev7,
      _hq6,_hqRev7,_hr6,_hrRev7,_hh6,ha6,haRev7⟩
  · have hwc7 : DecimalDigits.carry w 7=0 := by
      change SevenColumn.carry (w 6) (DecimalDigits.carry w 6)=0
      rw [hw6,hwc6]
      simp only [SevenColumn.carry] <;> decide
    have hzc7 : DecimalDigits.carry z 7=1 := by
      change SevenColumn.carry (z 6) (DecimalDigits.carry z 6)=1
      rw [hz6,hzc6]
      simp only [SevenColumn.carry] <;> decide
    have hyc7 : DecimalDigits.carry y 7=1 := by
      change SevenColumn.carry (y 6) (DecimalDigits.carry y 6)=1
      rw [hy6,hyc6]
      simp only [SevenColumn.carry] <;> decide
    have hbdc7 : DecimalDigits.carry bd 7=1 := by
      change SevenColumn.carry (bd 6) (DecimalDigits.carry bd 6)=1
      rw [hbd6,hbdc6]
      simp only [SevenColumn.carry] <;> decide
    have hvc7 : DecimalDigits.carry v 7=0 := by
      change SevenColumn.carry (v 6) (DecimalDigits.carry v 6)=0
      rw [hv6,frame.growing_lower_six]
      simp only [SevenColumn.carry]
      omega
    have hwt7 := zo_reverse w K 7 hw (by omega)
    have hzt7 := zo_reverse z V 7 hz (by omega)
    have hyt7 := zo_reverse y V 7 hy (by omega)
    have hbdt7 := zo_reverse bd V 7 hbd (by omega)
    have hut7 := zo_reverse u J 7 hu (by omega)
    rw [hwRev7] at hwt7
    rw [hzRev7] at hzt7
    rw [hyRev7] at hyt7
    rw [huRev7] at hut7
    have hwo7 := zo_growing w K 7 hw (by omega) (by decide) hwg
    change nextColumns w K 7=SevenColumn.lowDigit (w 7) (DecimalDigits.carry w 7)+
      SevenColumn.lowDigit (w 6) (DecimalDigits.carry w (K-7)) at hwo7
    rw [hwz 7 (by omega),hwc7,hw6,hwRev7] at hwo7
    have hzo7 := zo_nongrowing z V 7 hz (by omega) hzn
    change nextColumns z V 7=SevenColumn.lowDigit (z 7) (DecimalDigits.carry z 7)+
      SevenColumn.lowDigit (z 7) (DecimalDigits.carry z (V-8)) at hzo7
    rw [hzy 7 (by omega),hzc7] at hzo7
    have hyo7 := zo_nongrowing y V 7 hy (by omega) hyn
    change nextColumns y V 7=SevenColumn.lowDigit (y 7) (DecimalDigits.carry y 7)+
      SevenColumn.lowDigit (y 7) (DecimalDigits.carry y (V-8)) at hyo7
    rw [hybd 7 (by omega),hyc7] at hyo7
    have hbdo7 := zo_nongrowing bd V 7 hbd (by omega) hbdn
    change nextColumns bd V 7=SevenColumn.lowDigit (bd 7) (DecimalDigits.carry bd 7)+
      SevenColumn.lowDigit (bd 7) (DecimalDigits.carry bd (V-8)) at hbdo7
    rw [hbdv 7 (by omega),hbdc7] at hbdo7
    have hvo7 := zo_growing v V 7 hv (by omega) (by decide) hvg
    change nextColumns v V 7=SevenColumn.lowDigit (v 7) (DecimalDigits.carry v 7)+
      SevenColumn.lowDigit (v 6) (DecimalDigits.carry v (V-7)) at hvo7
    rw [hvu 7 (by omega),hvc7,hv6] at hvo7
    have hwr8 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-8) (by omega)
    have hzr8 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-8) (by omega)
    have hyr8 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-8) (by omega)
    have hbdr8 := DecimalDigits.carry_bounded bd V hbd.2.2.1 (V-8) (by omega)
    have hur8 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-8) (by omega)
    exact zero_one_first_seventh_eighth_impossible
      (w 7) (z 7) (y 7) (bd 7) (v 7) (u 7)
      (DecimalDigits.carry bd (V-7))
      (DecimalDigits.carry w (K-8)) (DecimalDigits.carry z (V-8))
      (DecimalDigits.carry y (V-8)) (DecimalDigits.carry bd (V-8))
      (DecimalDigits.carry v (V-7)) (DecimalDigits.carry u (J-8))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hwt7 hwo7 hzt7 hzo7 hyt7 hyo7 hbdt7 hbdo7 hvo7 hut7
  · have hao6 := zo_nongrowing a L 6 ha (by omega) han
    change nextColumns a L 6=SevenColumn.lowDigit (a 6) (DecimalDigits.carry a 6)+
      SevenColumn.lowDigit (a 6) (DecimalDigits.carry a (L-7)) at hao6
    rw [haf 6 (by omega),ha6,data.a_lower_six,haRev7] at hao6
    have hf6 : f 6=9 := by simpa only [SevenColumn.lowDigit] using hao6
    have hft6 := zo_reverse f L 6 hf (by omega)
    rw [hf6,data.f_reverse_six] at hft6
    have hfr7 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-7) (by omega)
    have hfRev7 : DecimalDigits.carry f (L-7)=0 := by
      simp only [SevenColumn.carry,Nat.reduceAdd] at hft6
      omega
    have hfo6 := zo_nongrowing f L 6 hf (by omega) hfn
    change nextColumns f L 6=SevenColumn.lowDigit (f 6) (DecimalDigits.carry f 6)+
      SevenColumn.lowDigit (f 6) (DecimalDigits.carry f (L-7)) at hfo6
    rw [hfe 6 (by omega),hf6,data.f_lower_six,hfRev7] at hfo6
    have he6 : e 6=9 := by simpa only [SevenColumn.lowDigit] using hfo6
    have het6 := zo_reverse e L 6 he (by omega)
    rw [he6,data.e_reverse_six] at het6
    have her7 := DecimalDigits.carry_bounded e L he.2.2.1 (L-7) (by omega)
    have heRev7 : DecimalDigits.carry e (L-7)=0 := by
      simp only [SevenColumn.carry,Nat.reduceAdd] at het6
      omega
    have heo6 := zo_nongrowing e L 6 he (by omega) hen
    change nextColumns e L 6=SevenColumn.lowDigit (e 6) (DecimalDigits.carry e 6)+
      SevenColumn.lowDigit (e 6) (DecimalDigits.carry e (L-7)) at heo6
    rw [hepmap 6 (by omega),he6,data.e_lower_six,heRev7] at heo6
    have hp6 : p 6=18 := by simpa only [SevenColumn.lowDigit] using heo6
    have hpt5 := zo_reverse p L 5 hp (by omega)
    have hpt6 := zo_reverse p L 6 hp (by omega)
    rw [data.p_sixth] at hpt5
    rw [hp6] at hpt6
    have hpr6 := DecimalDigits.carry_bounded p L hp.2.2.1 (L-6) (by omega)
    have hpr7 := DecimalDigits.carry_bounded p L hp.2.2.1 (L-7) (by omega)
    have hpRev5 : DecimalDigits.carry p (L-5)=1 := by
      simp only [SevenColumn.carry,Nat.reduceAdd] at hpt5
      omega
    have hpRev6 : DecimalDigits.carry p (L-6)=1 := by
      simp only [SevenColumn.carry,Nat.reduceAdd] at hpt6
      omega
    have hpo5 := zo_growing p L 5 hp (by omega) (by decide) hpg
    change nextColumns p L 5=SevenColumn.lowDigit (p 5) (DecimalDigits.carry p 5)+
      SevenColumn.lowDigit (p 4) (DecimalDigits.carry p (L-5)) at hpo5
    rw [data.p_sixth,data.p_lower_five,data.p_fifth,hpRev5] at hpo5
    have hg5 : nextColumns p L 5=11 := by
      simpa only [SevenColumn.lowDigit] using hpo5
    have hpo6 := zo_growing p L 6 hp (by omega) (by decide) hpg
    change nextColumns p L 6=SevenColumn.lowDigit (p 6) (DecimalDigits.carry p 6)+
      SevenColumn.lowDigit (p 5) (DecimalDigits.carry p (L-6)) at hpo6
    rw [hp6,data.p_lower_six,data.p_sixth,hpRev6] at hpo6
    have hg6 : nextColumns p L 6=18 := by
      simpa only [SevenColumn.lowDigit] using hpo6
    have hwindow := hword.2.1 5 (by omega)
      (by rw [hg5]; decide) (by change nextColumns p L 6≠9; rw [hg6]; decide)
    rw [hg5] at hwindow
    change digitWeight 11+digitWeight (nextColumns p L 6)≤9 at hwindow
    rw [hg6] at hwindow
    change 11≤9 at hwindow
    omega

#print axioms emitted_zero_one_impossible

end Actual196C2EmittedZeroOneCarryObstruction
