import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
The growing subcase of the first retained j0 form has an actual predecessor
[18,13,5,4,9,16+v]. Four complete nongrowing predecessor steps on the SAME
actual words force the last seventh coefficient into fifteen through seventeen.
Every canonical time, whole nextColumns map, width, mode and prefix is retained.
The three private extraction utilities are exact copies of 9890e4a3,
with zero separate helper novelty; that pending obstruction is not imported.
Only existing saved six-column predecessor data supplies the literal tables.
The interrupted seven-column exploration has no recovered result and is not
used as a mathematical premise or a closure claim.
-/
namespace Actual196C2BOneJZeroCaseOneGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem six_prefix_fields
    (q : Nat → Nat) (a b c d e f : Nat)
    (hp : wordPrefix q 6 = [a,b,c,d,e,f]) :
    q 0=a ∧ q 1=b ∧ q 2=c ∧ q 3=d ∧ q 4=e ∧ q 5=f := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=d at h3
  change q 4=e at h4
  change q 5=f at h5
  exact ⟨h0,h1,h2,h3,h4,h5⟩

private theorem actual_six_predecessor_with_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6 ≤ K ∧ L ≤ K+1 ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      wordPrefix (columnSum e K) 6 ∈ prefixPredecessors p := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 6 ≤ K := by omega
  have hcols : wordPrefix (nextColumns q K) 6 = wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 6 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,by omega,hw,hmap,hmem⟩

private theorem nongrowing_of_small_head
    (q r : Nat → Nat) (K L a b : Nat)
    (hq : Admissible K q) (hL : 0 < L)
    (hmap : ∀ i, i < L → nextColumns q K i = r i)
    (hfirst : q 0=a) (houtput : r 0=b)
    (ha : a<10) (hbad : b≠a+1) :
    DecimalDigits.carry q K=0 := by
  have hbounded := DecimalDigits.carry_bounded q K hq.2.2.1 K (by omega)
  by_cases hzero : DecimalDigits.carry q K=0
  · exact hzero
  · have hone : DecimalDigits.carry q K=1 := by omega
    have htop : extended q K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,hone]
    have hemit := folded_emission_overflow q K 0 hq.1 hone
    rw [hmap 0 hL,houtput,hfirst,show DecimalDigits.carry q 0=0 from rfl] at hemit
    change b=(a+0)%10+extended q K K at hemit
    rw [Nat.add_zero,Nat.mod_eq_of_lt ha,htop] at hemit
    exact False.elim (hbad hemit)

private theorem unique_nongrowing_six_predecessor
    (t L : Nat) (d : Nat → Nat) (p s : List Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p)
    (htable : prefixPredecessors p=[s])
    (hsmall : s.getD 0 0<10)
    (hmode_guard : s.getD 0 0<9 ∨ p.getD 0 0≠s.getD 0 0+1) :
    ∃ e, Canonical (orbit 196 (t-1)) e L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      wordPrefix (columnSum e L) 6=s := by
  obtain ⟨e,K,he,hK6,_hmax,hw,hmap,hmem⟩ :=
    actual_six_predecessor_with_width t L d p hL hd hp
  rw [htable] at hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  let q := columnSum e K
  let r := columnSum d L
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change (∀ j, j<L → nextColumns q K j=r j) at hmap
  change wordPrefix q 6=s at hmem
  have hq0 := congrArg (fun z : List Nat => z.getD 0 0) hmem
  have hr0 := congrArg (fun z : List Nat => z.getD 0 0) hp
  change q 0=s.getD 0 0 at hq0
  change r 0=p.getD 0 0 at hr0
  have hmode : DecimalDigits.carry q K=0 := by
    rcases hmode_guard with hbelow | hbad
    · have htransition := (folded_carry_transition q K 0
        (by omega) ha.2.2.2.1).2
      simp only [Nat.sub_zero,hq0] at htransition
      have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
      omega
    · exact nongrowing_of_small_head q r K L (s.getD 0 0) (p.getD 0 0)
        ha (by omega) hmap hq0 hr0 hsmall hbad
  have hKL : K=L := by
    simpa only [nextWidth,hmode,if_pos rfl] using hw
  subst K
  exact ⟨e,he,hw,hmap,hmode,hmem⟩

private theorem four_nongrowing_seventh_range
    (x y z w a b c d v : Nat)
    (hx : x<19) (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hxr : (x+a)/10=1)
    (hy : y=(x+1)%10+(x+a)%10)
    (hyr : (y+b)/10=1)
    (hz : z=(y+1)%10+(y+b)%10)
    (hzr : (z+c)/10=v)
    (hw : w=(z+1)%10+(z+c)%10)
    (hwr : (w+d)/10+v=1) : 15≤x ∧ x≤17 := by
  have hxlow : 9≤x := by omega
  have hyform : y+19=2*x+a := by omega
  have hylow : 9≤y := by omega
  have hybound : y≤18 := by omega
  have hzform : z+19=2*y+b := by omega
  have hzbound : z≤18 := by omega
  have hx15 : 15≤x := by
    by_cases h : 15≤x
    · exact h
    · exfalso
      have hysmall : y≤10 := by omega
      have hzsmall : z≤2 := by omega
      have hv0 : v=0 := by omega
      have hwsmall : w≤6 := by omega
      omega
  refine ⟨hx15,?_⟩
  by_cases h : x≤17
  · exact h
  · exfalso
    have hx18 : x=18 := by omega
    have hylarge : 17≤y := by omega
    have hzlarge : 15≤z := by omega
    have hv1 : v=1 := by omega
    have hwlarge : 11≤w := by omega
    omega


def SameNongrowingSixStep
    (t L : Nat) (d e : Nat → Nat) (p s : List Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e L ∧
  nextWidth (columnSum e L) L=L ∧
  (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
  DecimalDigits.carry (columnSum e L) L=0 ∧
  wordPrefix (columnSum d L) 6=p ∧ wordPrefix (columnSum e L) 6=s

def EighteenThirteenFiveGrowingEarlierHistory
    (t L v : Nat) (e : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) e L ∧ 8≤L ∧ v<2 ∧
  wordPrefix (columnSum e L) 6=[18,13,5,4,9,16+v] ∧ 4≤t ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    DecimalDigits.carry (columnSum i L) 6=1 ∧
    DecimalDigits.carry (columnSum h L) 6=1 ∧
    DecimalDigits.carry (columnSum g L) 6=1 ∧
    DecimalDigits.carry (columnSum i L) (L-6)=1 ∧
    DecimalDigits.carry (columnSum h L) (L-6)=1 ∧
    DecimalDigits.carry (columnSum g L) (L-6)=v ∧
    DecimalDigits.carry (columnSum f L) (L-6)+v=1 ∧
    15≤columnSum i L 6 ∧ columnSum i L 6≤17

theorem actual_eighteen_thirteen_five_four_nine_high_sixth_history
    (t L v : Nat) (e : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (he : Canonical (orbit 196 t) e L)
    (hp : wordPrefix (columnSum e L) 6=[18,13,5,4,9,16+v]) :
    EighteenThirteenFiveGrowingEarlierHistory t L v e := by
  have hFtable : prefixPredecessors [18,13,5,4,9,16+v] =
      [[9,6,12,11,14,7+v]] := by
    have hcases : v=0 ∨ v=1 := by omega
    rcases hcases with rfl | rfl <;> decide +kernel
  obtain ⟨f,hf,hwf,hmf,hnf,hpf⟩ :=
    unique_nongrowing_six_predecessor t L e
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v]
      (by omega) he hp hFtable (by change 9 < 10; decide)
        (by change 9 < 9 ∨ 18 ≠ 9+1; decide)
  have hGtable : prefixPredecessors [9,6,12,11,14,7+v] =
      [[4,13,5,15,16,13]] := by
    have hcases : v=0 ∨ v=1 := by omega
    rcases hcases with rfl | rfl <;> decide +kernel
  obtain ⟨g,hgRaw,hwg,hmg,hng,hpg⟩ :=
    unique_nongrowing_six_predecessor (t-1) L f
      [9,6,12,11,14,7+v] [4,13,5,15,16,13]
      (by omega) hf hpf hGtable (by decide)
        (by change 4 < 9 ∨ 9 ≠ 4+1; decide)
  have hg : Canonical (orbit 196 (t-2)) g L := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hgRaw
  have hHtable : prefixPredecessors [4,13,5,15,16,13] =
      [[2,6,12,17,7,16]] := by decide +kernel
  obtain ⟨h,hhRaw,hwh,hmh,hnh,hph⟩ :=
    unique_nongrowing_six_predecessor (t-2) L g
      [4,13,5,15,16,13] [2,6,12,17,7,16]
      (by omega) hg hpg hHtable (by decide) (by decide)
  have hh : Canonical (orbit 196 (t-3)) h L := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hhRaw
  have hItable : prefixPredecessors [2,6,12,17,7,16] =
      [[1,3,6,8,13,17]] := by decide +kernel
  obtain ⟨i,hi,hwi,hmi,hni,hpi⟩ :=
    unique_nongrowing_six_predecessor (t-3) L h
      [2,6,12,17,7,16] [1,3,6,8,13,17]
      (by omega) hh hph hItable (by decide) (by decide)
  have htime := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    (t-3) L h (by omega) hh
  have ht : 4≤t := by omega

  let qf := columnSum f L
  let qg := columnSum g L
  let qh := columnSum h L
  let qi := columnSum i L
  have haf : Admissible L qf := canonical_admissible _ _ _ hf
  have hag : Admissible L qg := canonical_admissible _ _ _ hg
  have hah : Admissible L qh := canonical_admissible _ _ _ hh
  have hai : Admissible L qi := canonical_admissible _ _ _ hi
  change (∀ j, j<L → nextColumns qf L j=columnSum e L j) at hmf
  change (∀ j, j<L → nextColumns qg L j=qf j) at hmg
  change (∀ j, j<L → nextColumns qh L j=qg j) at hmh
  change (∀ j, j<L → nextColumns qi L j=qh j) at hmi
  change DecimalDigits.carry qf L=0 at hnf
  change DecimalDigits.carry qg L=0 at hng
  change DecimalDigits.carry qh L=0 at hnh
  change DecimalDigits.carry qi L=0 at hni
  have he5 := congrArg (fun p : List Nat => p.getD 5 0) hp
  change columnSum e L 5=16+v at he5
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hf5⟩ :=
    six_prefix_fields qf 9 6 12 11 14 (7+v) hpf
  obtain ⟨hg0,hg1,hg2,hg3,hg4,hg5⟩ :=
    six_prefix_fields qg 4 13 5 15 16 13 hpg
  obtain ⟨hh0,hh1,hh2,hh3,hh4,hh5⟩ :=
    six_prefix_fields qh 2 6 12 17 7 16 hph
  obtain ⟨hi0,hi1,hi2,hi3,hi4,hi5⟩ :=
    six_prefix_fields qi 1 3 6 8 13 17 hpi
  have hfl5 : DecimalDigits.carry qf 5=1 := by
    simp only [DecimalDigits.carry,hf0,hf1,hf2,hf3,hf4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hgl5 : DecimalDigits.carry qg 5=1 := by
    simp only [DecimalDigits.carry,hg0,hg1,hg2,hg3,hg4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhl5 : DecimalDigits.carry qh 5=0 := by
    simp only [DecimalDigits.carry,hh0,hh1,hh2,hh3,hh4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hil5 : DecimalDigits.carry qi 5=1 := by
    simp only [DecimalDigits.carry,hi0,hi1,hi2,hi3,hi4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hgl6 : DecimalDigits.carry qg 6=1 := by
    change (qg 5+DecimalDigits.carry qg 5)/10=1
    rw [hg5,hgl5]
  have hhl6 : DecimalDigits.carry qh 6=1 := by
    change (qh 5+DecimalDigits.carry qh 5)/10=1
    rw [hh5,hhl5]
  have hil6 : DecimalDigits.carry qi 6=1 := by
    change (qi 5+DecimalDigits.carry qi 5)/10=1
    rw [hi5,hil5]
  have hindex : L-1-5=L-6 := by omega
  have hfr6bound := DecimalDigits.carry_bounded qf L haf.2.2.1 (L-6) (by omega)
  have hgr6bound := DecimalDigits.carry_bounded qg L hag.2.2.1 (L-6) (by omega)
  have hhr6bound := DecimalDigits.carry_bounded qh L hah.2.2.1 (L-6) (by omega)
  have hir6bound := DecimalDigits.carry_bounded qi L hai.2.2.1 (L-6) (by omega)
  have hF5 := folded_emission_no_overflow qf L 5
    (by omega) haf.2.2.2.1 hnf
  rw [hmf 5 (by omega),he5,hf5,hfl5,hindex] at hF5
  have hfr6 : DecimalDigits.carry qf (L-6)+v=1 := by omega
  have hG5 := folded_emission_no_overflow qg L 5
    (by omega) hag.2.2.2.1 hng
  rw [hmg 5 (by omega),hf5,hg5,hgl5,hindex] at hG5
  have hgr6 : DecimalDigits.carry qg (L-6)=v := by omega
  have hH5 := folded_emission_no_overflow qh L 5
    (by omega) hah.2.2.2.1 hnh
  rw [hmh 5 (by omega),hg5,hh5,hhl5,hindex] at hH5
  have hhr6 : DecimalDigits.carry qh (L-6)=1 := by omega
  have hI5 := folded_emission_no_overflow qi L 5
    (by omega) hai.2.2.2.1 hni
  rw [hmi 5 (by omega),hh5,hi5,hil5,hindex] at hI5
  have hir6 : DecimalDigits.carry qi (L-6)=1 := by omega

  have hI6 := folded_emission_no_overflow qi L 6
    (by omega) hai.2.2.2.1 hni
  rw [hmi 6 (by omega),hil6] at hI6
  have hH6 := folded_emission_no_overflow qh L 6
    (by omega) hah.2.2.2.1 hnh
  rw [hmh 6 (by omega),hhl6] at hH6
  have hG6 := folded_emission_no_overflow qg L 6
    (by omega) hag.2.2.2.1 hng
  rw [hmg 6 (by omega),hgl6] at hG6
  have hIr := (folded_carry_transition qi L 6 (by omega) hai.2.2.2.1).2
  have hHr := (folded_carry_transition qh L 6 (by omega) hah.2.2.2.1).2
  have hGr := (folded_carry_transition qg L 6 (by omega) hag.2.2.2.1).2
  have hFr := (folded_carry_transition qf L 6 (by omega) haf.2.2.2.1).2
  rw [hir6] at hIr
  rw [hhr6] at hHr
  rw [hgr6] at hGr
  have hlast : (qf 6+DecimalDigits.carry qf (L-1-6))/10+v=1 := by
    rw [← hFr]
    exact hfr6
  have hx := hai.2.2.1 6 (by omega)
  have ha := DecimalDigits.carry_bounded qi L hai.2.2.1 (L-1-6) (by omega)
  have hb := DecimalDigits.carry_bounded qh L hah.2.2.1 (L-1-6) (by omega)
  have hc := DecimalDigits.carry_bounded qg L hag.2.2.1 (L-1-6) (by omega)
  have hd := DecimalDigits.carry_bounded qf L haf.2.2.1 (L-1-6) (by omega)
  have hfinal : 15≤qi 6 ∧ qi 6≤17 :=
    four_nongrowing_seventh_range (qi 6) (qh 6) (qg 6) (qf 6)
      (DecimalDigits.carry qi (L-1-6)) (DecimalDigits.carry qh (L-1-6))
      (DecimalDigits.carry qg (L-1-6)) (DecimalDigits.carry qf (L-1-6)) v
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hIr.symm hI6 hHr.symm hH6 hGr.symm hG6 hlast
  exact ⟨he,hL,hv,hp,ht,f,g,h,i,
    ⟨hf,hwf,hmf,hnf,hp,hpf⟩,
    ⟨hgRaw,hwg,hmg,hng,hpf,hpg⟩,
    ⟨hhRaw,hwh,hmh,hnh,hpg,hph⟩,
    ⟨hi,hwi,hmi,hni,hph,hpi⟩,
    hil6,hhl6,hgl6,hir6,hhr6,hgr6,hfr6,hfinal⟩

#print axioms actual_eighteen_thirteen_five_four_nine_high_sixth_history

end Actual196C2BOneJZeroCaseOneGrowingHistory
