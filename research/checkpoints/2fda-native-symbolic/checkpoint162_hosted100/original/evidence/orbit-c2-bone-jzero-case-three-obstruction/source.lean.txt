import P196.Actual196C2BOneJZeroCaseThreeCertificate
import P196.Actual196C2BOneJZeroCaseThreeLocalSupport
import P196.Actual196SourceNineE8HighFourthObstruction
import P196.Actual196SourceNineE8ThirdTwelveRestriction
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
The third retained first-zero form is excluded using the SAME outgoing growing
map and target reverse-sixth carry. The complete earlier six-column membership
leaves one growing row [11,8,9,5,12,9]. Its next coefficient is at least nine;
coefficient eighteen would emit a target coefficient at least twelve, contrary
to the retained zero reverse-sixth carry. The saved seven-column certificate
covers every remaining coefficient nine through seventeen.
Three private helpers originate in the source-only 7351a02f fourth-form
source. The predecessor call remains namespace-qualified. Its membership proof
now transports an abstract target equality without rewriting the inverse term.
The four literal local equalities and scalar bound reuse accepted LocalSupport.
Predecessor selection, canonical steps, and the seventh-column argument are
separate opaque lemmas. Concrete inverse membership is removed before arithmetic.
The public theorem, literal rows, canonical histories, maps, and limits are exact.
Original093 and Original097 both ended at the unchanged cap with empty logs;
no particular reduction site or measured performance improvement is asserted.
No additional original age, width, bit identification, or entrance is assumed.
-/
namespace Actual196C2BOneJZeroCaseThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneJZeroCaseThreeCertificate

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

private theorem predecessor_membership_transport
    (p a : List Nat) (xs : List (List Nat))
    (hxs : prefixPredecessors p = xs)
    (ha : a ∈ prefixPredecessors p) : a ∈ xs :=
  Eq.mp (congrArg (fun s : List (List Nat) => a ∈ s) hxs) ha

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
  have htarget : wordPrefix (nextColumns q K) 6 = p := hcols.trans hp
  have htransport :
      (wordPrefix q 6 ∈ prefixPredecessors (wordPrefix (nextColumns q K) 6)) =
        (wordPrefix q 6 ∈ prefixPredecessors p) :=
    congrArg (fun s : List Nat => wordPrefix q 6 ∈ prefixPredecessors s) htarget
  have hfinal : wordPrefix q 6 ∈ prefixPredecessors p := Eq.mp htransport hmem
  exact ⟨e,K,he,hK,by omega,hw,hmap,hfinal⟩

#check actual_six_predecessor_with_width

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

private theorem seventh_scalar_bound
    (x y z w o alpha beta gamma delta v m : Nat)
    (hxbound : x<19) (halpha : alpha<2) (_hbeta : beta<2)
    (hgamma : gamma<2) (hdelta : delta<2)
    (hxr : (x+alpha)/10=1)
    (hy : y=(x+1)%10)
    (hyr : (y+beta)/10=0)
    (hz : z=y%10+(y+beta)%10)
    (hzr : (z+gamma)/10=v)
    (hw : w=z%10+(z+gamma)%10)
    (hwr : (w+delta)/10=m)
    (ho : o=(w+1)%10+(13+v+m)%10)
    (hosmall : o≤9) : 9≤x ∧ x≤17 := by
  exact Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_seventh_scalar_bound
    x y z w o alpha beta gamma delta v m
    hxbound halpha _hbeta hgamma hdelta hxr hy hyr hz hzr hw hwr ho hosmall

private theorem first_predecessor_equality (v : Nat) (hv : v<2) :
    prefixPredecessors [10,3,13,0,15,13+v] = [[5,1,16,9,17,6]] := by
  have hcases : v=0 ∨ v=1 := by omega
  rcases hcases with rfl | rfl
  · exact Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_zero_predecessors
  · exact Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_one_predecessors

private theorem first_actual_step
    (t K v : Nat) (p : Nat → Nat)
    (hK : 9≤K) (hv : v<2) (hp : Canonical (orbit 196 t) p K)
    (hprefix : wordPrefix (columnSum p K) 6=[10,3,13,0,15,13+v]) :
    ∃ a J, Canonical (orbit 196 (t-1)) a J ∧ 8≤J ∧ J=K ∧
      nextWidth (columnSum a J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum a J) J i=columnSum p K i) ∧
      wordPrefix (columnSum a J) 6=[5,1,16,9,17,6] ∧
      DecimalDigits.carry (columnSum a J) J=0 ∧
      DecimalDigits.carry (columnSum a J) 5=1 ∧
      DecimalDigits.carry (columnSum a J) 6=0 ∧
      DecimalDigits.carry (columnSum a J) (J-6)=v := by
  let qp := columnSum p K
  have hpfields := six_prefix_fields qp 10 3 13 0 15 (13+v) hprefix
  have hp0 : qp 0=10 := hpfields.1
  have hp5 : qp 5=13+v := hpfields.2.2.2.2.2
  obtain ⟨a,J,ha,_hJ6,hJwidth,hAnext,hAmap,hAmem⟩ :=
    actual_six_predecessor_with_width t K p [10,3,13,0,15,13+v]
      (by omega) hp hprefix
  have hJ8 : 8≤J := by omega
  let qa := columnSum a J
  have haa : Admissible J qa := canonical_admissible _ _ _ ha
  change nextWidth qa J=K at hAnext
  change (∀ i, i<K → nextColumns qa J i=qp i) at hAmap
  have hAliteral : wordPrefix qa 6 ∈ [[5,1,16,9,17,6]] :=
    predecessor_membership_transport [10,3,13,0,15,13+v] (wordPrefix qa 6)
      [[5,1,16,9,17,6]] (first_predecessor_equality v hv) hAmem
  clear hAmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hAliteral
  have hAprefix : wordPrefix qa 6=[5,1,16,9,17,6] := hAliteral
  clear hAliteral
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5⟩ :=
    six_prefix_fields qa 5 1 16 9 17 6 hAprefix
  have hAmode : DecimalDigits.carry qa J=0 :=
    nongrowing_of_small_head qa qp J K 5 10 haa (by omega)
      hAmap ha0 hp0 (by decide) (by decide)
  have hJK : J=K := by
    simpa only [nextWidth,hAmode,if_pos rfl] using hAnext
  have hal5 : DecimalDigits.carry qa 5=1 := by
    simp only [DecimalDigits.carry,ha0,ha1,ha2,ha3,ha4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hal6 : DecimalDigits.carry qa 6=0 := by
    change (qa 5+DecimalDigits.carry qa 5)/10=0
    rw [ha5,hal5]
  have hiA5 : J-1-5=J-6 := by omega
  have hAemit5 := folded_emission_no_overflow qa J 5
    (by omega) haa.2.2.2.1 hAmode
  rw [hAmap 5 (by omega),hp5,ha5,hal5,hiA5] at hAemit5
  have hAr6bound := DecimalDigits.carry_bounded qa J haa.2.2.1 (J-6) (by omega)
  have hAr6 : DecimalDigits.carry qa (J-6)=v := by omega
  exact ⟨a,J,ha,hJ8,hJK,hAnext,hAmap,hAprefix,hAmode,hal5,hal6,hAr6⟩

#check first_actual_step

private theorem second_actual_step
    (t J : Nat) (a : Nat → Nat) (hJ : 9≤J)
    (ha : Canonical (orbit 196 t) a J)
    (hAprefix : wordPrefix (columnSum a J) 6=[5,1,16,9,17,6]) :
    ∃ d M, Canonical (orbit 196 (t-1)) d M ∧ 8≤M ∧ M=J ∧
      nextWidth (columnSum d M) M=J ∧
      (∀ i, i<J → nextColumns (columnSum d M) M i=columnSum a J i) ∧
      wordPrefix (columnSum d M) 6=[2,10,17,14,8,3] ∧
      DecimalDigits.carry (columnSum d M) M=0 ∧
      DecimalDigits.carry (columnSum d M) 5=0 ∧
      DecimalDigits.carry (columnSum d M) 6=0 ∧
      DecimalDigits.carry (columnSum d M) (M-6)=0 := by
  let qa := columnSum a J
  have hafields := six_prefix_fields qa 5 1 16 9 17 6 hAprefix
  have ha0 : qa 0=5 := hafields.1
  have ha5 : qa 5=6 := hafields.2.2.2.2.2
  obtain ⟨d,M,hd,_hM6,hMwidth,hDnext,hDmap,hDmem⟩ :=
    actual_six_predecessor_with_width t J a [5,1,16,9,17,6]
      (by omega) ha hAprefix
  have hM8 : 8≤M := by omega
  let qd := columnSum d M
  have had : Admissible M qd := canonical_admissible _ _ _ hd
  change nextWidth qd M=J at hDnext
  change (∀ i, i<J → nextColumns qd M i=qa i) at hDmap
  have hDliteral : wordPrefix qd 6 ∈ [[2,10,17,14,8,3]] :=
    predecessor_membership_transport [5,1,16,9,17,6] (wordPrefix qd 6)
      [[2,10,17,14,8,3]]
      Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_second_predecessors hDmem
  clear hDmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hDliteral
  have hDprefix : wordPrefix qd 6=[2,10,17,14,8,3] := hDliteral
  clear hDliteral
  obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5⟩ :=
    six_prefix_fields qd 2 10 17 14 8 3 hDprefix
  have hDmode : DecimalDigits.carry qd M=0 :=
    nongrowing_of_small_head qd qa M J 2 5 had (by omega)
      hDmap hd0 ha0 (by decide) (by decide)
  have hMJ : M=J := by
    simpa only [nextWidth,hDmode,if_pos rfl] using hDnext
  have hdl5 : DecimalDigits.carry qd 5=0 := by
    simp only [DecimalDigits.carry,hd0,hd1,hd2,hd3,hd4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hdl6 : DecimalDigits.carry qd 6=0 := by
    change (qd 5+DecimalDigits.carry qd 5)/10=0
    rw [hd5,hdl5]
  have hiD5 : M-1-5=M-6 := by omega
  have hDemit5 := folded_emission_no_overflow qd M 5
    (by omega) had.2.2.2.1 hDmode
  rw [hDmap 5 (by omega),ha5,hd5,hdl5,hiD5] at hDemit5
  have hDr6bound := DecimalDigits.carry_bounded qd M had.2.2.1 (M-6) (by omega)
  have hDr6 : DecimalDigits.carry qd (M-6)=0 := by omega
  exact ⟨d,M,hd,hM8,hMJ,hDnext,hDmap,hDprefix,hDmode,hdl5,hdl6,hDr6⟩

#check second_actual_step

private theorem third_surviving_prefix
    (t N : Nat) (f : Nat → Nat) (hN : 8≤N)
    (hf : Canonical (orbit 196 t) f N)
    (hmem : wordPrefix (columnSum f N) 6 ∈
      [[1,5,8,17,3,11],[11,8,9,5,3,0],[11,8,9,5,12,0],[11,8,9,5,12,9],[11,8,18,5,3,0],[11,8,18,5,12,0],[11,8,18,5,12,9],[11,8,18,14,3,0],[11,8,18,14,12,0],[11,8,18,14,12,9],[11,17,18,5,3,0],[11,17,18,5,12,0],[11,17,18,5,12,9],[11,17,18,14,3,0],[11,17,18,14,12,0],[11,17,18,14,12,9]]) :
    wordPrefix (columnSum f N) 6=[11,8,9,5,12,9] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with hbad | hbad | hbad | hgood | hbad | hbad | hbad | hbad | hbad | hbad | hbad | hbad | hbad | hbad | hbad | hbad
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.1
      t N f (by omega) hf hbad)
  · exact hgood
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)
  · exact False.elim (six_ancestor_dead_actual_impossible
      case_three_six_alternatives_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hbad)

private theorem third_actual_step
    (t M : Nat) (d : Nat → Nat) (hM : 9≤M)
    (hd : Canonical (orbit 196 t) d M)
    (hDprefix : wordPrefix (columnSum d M) 6=[2,10,17,14,8,3]) :
    ∃ f N, Canonical (orbit 196 (t-1)) f N ∧ 8≤N ∧
      nextWidth (columnSum f N) N=M ∧
      (∀ i, i<M → nextColumns (columnSum f N) N i=columnSum d M i) ∧
      wordPrefix (columnSum f N) 6=[11,8,9,5,12,9] ∧
      DecimalDigits.carry (columnSum f N) N=1 ∧
      DecimalDigits.carry (columnSum f N) 5=1 ∧
      DecimalDigits.carry (columnSum f N) 6=1 ∧
      DecimalDigits.carry (columnSum f N) (N-5)=1 ∧
      DecimalDigits.carry (columnSum f N) (N-6)=1 := by
  let qd := columnSum d M
  have hd5 : qd 5=3 := (six_prefix_fields qd 2 10 17 14 8 3 hDprefix).2.2.2.2.2
  obtain ⟨f,N,hf,_hN6,hNwidth,hFnext,hFmap,hFmem⟩ :=
    actual_six_predecessor_with_width t M d [2,10,17,14,8,3]
      (by omega) hd hDprefix
  have hN8 : 8≤N := by omega
  let qf := columnSum f N
  have haf : Admissible N qf := canonical_admissible _ _ _ hf
  change (∀ i, i<M → nextColumns qf N i=qd i) at hFmap
  have hFliteral : wordPrefix qf 6 ∈
      [[1,5,8,17,3,11],[11,8,9,5,3,0],[11,8,9,5,12,0],[11,8,9,5,12,9],[11,8,18,5,3,0],[11,8,18,5,12,0],[11,8,18,5,12,9],[11,8,18,14,3,0],[11,8,18,14,12,0],[11,8,18,14,12,9],[11,17,18,5,3,0],[11,17,18,5,12,0],[11,17,18,5,12,9],[11,17,18,14,3,0],[11,17,18,14,12,0],[11,17,18,14,12,9]] :=
    predecessor_membership_transport [2,10,17,14,8,3] (wordPrefix qf 6)
      _ Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_third_predecessors hFmem
  clear hFmem
  have hFprefix : wordPrefix qf 6=[11,8,9,5,12,9] :=
    third_surviving_prefix (t-1) N f hN8 hf hFliteral
  clear hFliteral
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hf5⟩ :=
    six_prefix_fields qf 11 8 9 5 12 9 hFprefix
  have hFmode : DecimalDigits.carry qf N=1 := by
    have htransition := (folded_carry_transition qf N 0
      (by omega) haf.2.2.2.1).2
    simp only [Nat.sub_zero,hf0] at htransition
    have hbound := DecimalDigits.carry_bounded qf N haf.2.2.1 (N-1) (by omega)
    omega
  have hfl5 : DecimalDigits.carry qf 5=1 := by
    simp only [DecimalDigits.carry,hf0,hf1,hf2,hf3,hf4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hfl6 : DecimalDigits.carry qf 6=1 := by
    change (qf 5+DecimalDigits.carry qf 5)/10=1
    rw [hf5,hfl5]
  have hiF4 : N-1-4=N-5 := by omega
  have hiF5 : N-1-5=N-6 := by omega
  have hFdelay5 := folded_delay_update qf N 4 (by omega) haf.2.2.2.1
  simp only [Nat.reduceAdd,hiF4,hf4] at hFdelay5
  have hFemit5 := folded_emission_overflow qf N 5 (by omega) hFmode
  rw [hFmap 5 (by omega),hd5,hf5,hfl5,hFdelay5] at hFemit5
  have hFr5bound := DecimalDigits.carry_bounded qf N haf.2.2.1 (N-5) (by omega)
  have hFr5 : DecimalDigits.carry qf (N-5)=1 := by omega
  have hFtransition5 := (folded_carry_transition qf N 5
    (by omega) haf.2.2.2.1).2
  rw [hiF5,hf5,hFr5] at hFtransition5
  have hFr6bound := DecimalDigits.carry_bounded qf N haf.2.2.1 (N-6) (by omega)
  have hFr6 : DecimalDigits.carry qf (N-6)=1 := by omega
  exact ⟨f,N,hf,hN8,hFnext,hFmap,hFprefix,hFmode,hfl5,hfl6,hFr5,hFr6⟩

#check third_actual_step

private theorem same_seventh_range
    (qp qc qa qd qf : Nat → Nat) (K L J M N v : Nat)
    (hK : 9≤K) (hwidth : K+1=L)
    (hJ : 8≤J) (hM : 8≤M) (hN : 8≤N)
    (hap : Admissible K qp) (hac : Admissible L qc)
    (haa : Admissible J qa) (had : Admissible M qd) (haf : Admissible N qf)
    (hmap : ∀ i, i<L → nextColumns qp K i=qc i)
    (hAmap : ∀ i, i<K → nextColumns qa J i=qp i)
    (hDmap : ∀ i, i<J → nextColumns qd M i=qa i)
    (hFmap : ∀ i, i<M → nextColumns qf N i=qd i)
    (hmode : DecimalDigits.carry qp K=1)
    (hAmode : DecimalDigits.carry qa J=0)
    (hDmode : DecimalDigits.carry qd M=0)
    (hFmode : DecimalDigits.carry qf N=1)
    (hp5 : qp 5=13+v) (hf5 : qf 5=9)
    (hpl6 : DecimalDigits.carry qp 6=1)
    (hal6 : DecimalDigits.carry qa 6=0)
    (hdl6 : DecimalDigits.carry qd 6=0)
    (hfl6 : DecimalDigits.carry qf 6=1)
    (hreverse : DecimalDigits.carry qc (L-6)=0)
    (hAr6 : DecimalDigits.carry qa (J-6)=v)
    (hDr6 : DecimalDigits.carry qd (M-6)=0)
    (hFr6 : DecimalDigits.carry qf (N-6)=1) :
    9≤qf 6 ∧ qf 6≤17 := by
  have hCtransition6 := (folded_carry_transition qc L 6
    (by omega) hac.2.2.2.1).2
  rw [hreverse] at hCtransition6
  have hc6small : qc 6≤9 := by omega
  have hiF5 : N-1-5=N-6 := by omega
  have hFdelay6 := folded_delay_update qf N 5 (by omega) haf.2.2.2.1
  simp only [Nat.reduceAdd,Nat.reduceMod,hiF5,hf5,hFr6] at hFdelay6
  have hFemit6 := folded_emission_overflow qf N 6 (by omega) hFmode
  rw [hFmap 6 (by omega),hfl6,hFdelay6] at hFemit6
  have hFtransition6 := (folded_carry_transition qf N 6
    (by omega) haf.2.2.2.1).2
  rw [hFr6] at hFtransition6
  have hDemit6 := folded_emission_no_overflow qd M 6
    (by omega) had.2.2.2.1 hDmode
  rw [hDmap 6 (by omega),hdl6] at hDemit6
  have hDtransition6 := (folded_carry_transition qd M 6
    (by omega) had.2.2.2.1).2
  rw [hDr6] at hDtransition6
  have hAemit6 := folded_emission_no_overflow qa J 6
    (by omega) haa.2.2.2.1 hAmode
  rw [hAmap 6 (by omega),hal6] at hAemit6
  have hAtransition6 := (folded_carry_transition qa J 6
    (by omega) haa.2.2.2.1).2
  rw [hAr6] at hAtransition6
  have hiP5 : K-1-5=K-6 := by omega
  have hPdelay6 := folded_delay_update qp K 5 (by omega) hap.2.2.2.1
  simp only [Nat.reduceAdd,hiP5,hp5] at hPdelay6
  have hPemit6 := folded_emission_overflow qp K 6 (by omega) hmode
  rw [hmap 6 (by omega),hpl6,hPdelay6] at hPemit6
  have hPtransition6 := (folded_carry_transition qp K 6
    (by omega) hap.2.2.2.1).2
  have hf6bound := haf.2.2.1 6 (by omega)
  have halpha := DecimalDigits.carry_bounded qf N haf.2.2.1 (N-1-6) (by omega)
  have hbeta := DecimalDigits.carry_bounded qd M had.2.2.1 (M-1-6) (by omega)
  have hgamma := DecimalDigits.carry_bounded qa J haa.2.2.1 (J-1-6) (by omega)
  have hdelta := DecimalDigits.carry_bounded qp K hap.2.2.1 (K-1-6) (by omega)
  exact seventh_scalar_bound (qf 6) (qd 6) (qa 6) (qp 6) (qc 6)
      (DecimalDigits.carry qf (N-1-6)) (DecimalDigits.carry qd (M-1-6))
      (DecimalDigits.carry qa (J-1-6)) (DecimalDigits.carry qp (K-1-6))
      v (DecimalDigits.carry qp (K-6))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hFtransition6.symm hFemit6
      hDtransition6.symm hDemit6
      hAtransition6.symm hAemit6
      hPtransition6.symm hPemit6 hc6small

#check same_seventh_range

private theorem seventh_range_actual_impossible
    (t N : Nat) (f : Nat → Nat) (hN : 8≤N)
    (hf : Canonical (orbit 196 t) f N)
    (hprefix : wordPrefix (columnSum f N) 6=[11,8,9,5,12,9])
    (hrange : 9≤columnSum f N 6 ∧ columnSum f N 6≤17) : False := by
  let qf := columnSum f N
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hf5⟩ :=
    six_prefix_fields qf 11 8 9 5 12 9 hprefix
  change 9≤qf 6 ∧ qf 6≤17 at hrange
  have hcases : qf 6=9 ∨ qf 6=10 ∨ qf 6=11 ∨ qf 6=12 ∨ qf 6=13 ∨
      qf 6=14 ∨ qf 6=15 ∨ qf 6=16 ∨ qf 6=17 := by omega
  rcases hcases with hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,9] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,9]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,10] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,10]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,11] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,11]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,12] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,12]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,13] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,13]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.2.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,14] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,14]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.2.2.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,15] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,15]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.2.2.2.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,16] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,16]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.2.2.2.2.2.1
      t N f (by omega) hf hseven
  · have hseven : wordPrefix qf 7=[11,8,9,5,12,9,17] := by
      change [qf 0,qf 1,qf 2,qf 3,qf 4,qf 5,qf 6]=[11,8,9,5,12,9,17]
      rw [hf0,hf1,hf2,hf3,hf4,hf5,hx]
    exact Actual196SourceNineE8ThirdTwelveRestriction.seven_ancestor_dead_actual_impossible
      case_three_seven_roots_dead.2.2.2.2.2.2.2.2.1
      t N f (by omega) hf hseven

#check seventh_range_actual_impossible

theorem actual_ten_three_thirteen_zero_fifteen_high_sixth_guarded_impossible
    (t K L v : Nat) (p c : Nat → Nat) (hK : 9≤K) (hv : v<2)
    (hp : Canonical (orbit 196 t) p K)
    (hc : Canonical (orbit 196 (t+1)) c L)
    (hwidth : K+1=L)
    (hmap : ∀ i, i<L →
      nextColumns (columnSum p K) K i=columnSum c L i)
    (hmode : DecimalDigits.carry (columnSum p K) K=1)
    (hprefix : wordPrefix (columnSum p K) 6=[10,3,13,0,15,13+v])
    (hreverse : DecimalDigits.carry (columnSum c L) (L-6)=0) : False := by
  let qp := columnSum p K
  let qc := columnSum c L
  have hap : Admissible K qp := canonical_admissible _ _ _ hp
  have hac : Admissible L qc := canonical_admissible _ _ _ hc
  change wordPrefix qp 6=[10,3,13,0,15,13+v] at hprefix
  change (∀ i, i<L → nextColumns qp K i=qc i) at hmap
  change DecimalDigits.carry qp K=1 at hmode
  change DecimalDigits.carry qc (L-6)=0 at hreverse
  obtain ⟨hp0,hp1,hp2,hp3,hp4,hp5⟩ :=
    six_prefix_fields qp 10 3 13 0 15 (13+v) hprefix
  have hpl6 : DecimalDigits.carry qp 6=1 := by
    simp only [DecimalDigits.carry,hp0,hp1,hp2,hp3,hp4,hp5,
      Nat.reduceAdd,Nat.reduceDiv]
    omega
  obtain ⟨a,J,ha,hJ8,hJK,_hAnext,hAmap,hAprefix,hAmode,_hal5,hal6,hAr6⟩ :=
    first_actual_step t K v p hK hv hp hprefix
  let qa := columnSum a J
  have haa : Admissible J qa := canonical_admissible _ _ _ ha
  obtain ⟨d,M,hd,hM8,hMJ,_hDnext,hDmap,hDprefix,hDmode,_hdl5,hdl6,hDr6⟩ :=
    second_actual_step (t-1) J a (by omega) ha hAprefix
  let qd := columnSum d M
  have had : Admissible M qd := canonical_admissible _ _ _ hd
  obtain ⟨f,N,hf,hN8,_hFnext,hFmap,hFprefix,hFmode,_hfl5,hfl6,_hFr5,hFr6⟩ :=
    third_actual_step ((t-1)-1) M d (by omega) hd hDprefix
  let qf := columnSum f N
  have haf : Admissible N qf := canonical_admissible _ _ _ hf
  have hf5 : qf 5=9 := (six_prefix_fields qf 11 8 9 5 12 9 hFprefix).2.2.2.2.2
  have hrange : 9≤qf 6 ∧ qf 6≤17 :=
    same_seventh_range qp qc qa qd qf K L J M N v
      hK hwidth hJ8 hM8 hN8 hap hac haa had haf
      hmap hAmap hDmap hFmap hmode hAmode hDmode hFmode hp5 hf5
      hpl6 hal6 hdl6 hfl6 hreverse hAr6 hDr6 hFr6
  exact seventh_range_actual_impossible (((t-1)-1)-1) N f hN8 hf hFprefix hrange

#print axioms actual_ten_three_thirteen_zero_fifteen_high_sixth_guarded_impossible

end Actual196C2BOneJZeroCaseThreeObstruction
