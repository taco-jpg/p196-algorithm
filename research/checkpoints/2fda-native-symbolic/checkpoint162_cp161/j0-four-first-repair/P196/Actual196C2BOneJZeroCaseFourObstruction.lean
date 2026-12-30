import P196.Actual196C2BOneJZeroCaseFourSixSupport
import P196.Actual196C2BOneJZeroSeventhFifteenObstruction
import P196.Actual196SourceNineE8HighFourthObstruction
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.GrowingZeroReverseNineTailObstruction

/-!
The fourth retained first-zero case is excluded with its complete outgoing
growing map and target reverse-sixth carry intact. The predecessor extraction
adapts the accepted actual_six_predecessor helper from 220947fe, retaining its
complete actual-word membership proof and additionally exposing its existing
width bound. It receives no separate helper novelty. The three other retained
first-zero forms and every first-one form are outside this theorem.
-/
namespace Actual196C2BOneJZeroCaseFourObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneJZeroCaseFourSixSupport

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

private theorem growing_of_head_nine_ten
    (q r : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hL : 0 < L)
    (hmap : ∀ i, i < L → nextColumns q K i = r i)
    (hfirst : q 0=9) (houtput : r 0=10) :
    DecimalDigits.carry q K=1 := by
  have hbounded := DecimalDigits.carry_bounded q K hq.2.2.1 K (by omega)
  by_cases hzero : DecimalDigits.carry q K=0
  · have htransition := (folded_carry_transition q K 0 hq.1 hq.2.2.2.1).2
    have hemit := folded_emission_no_overflow q K 0 hq.1 hq.2.2.2.1 hzero
    simp only [Nat.sub_zero,hzero,hfirst] at htransition
    rw [hmap 0 hL,houtput,hfirst,show DecimalDigits.carry q 0=0 from rfl] at hemit
    change 10=(9+0)%10+(9+DecimalDigits.carry q (K-1))%10 at hemit
    omega
  · omega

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

theorem actual_ten_three_four_zero_six_five_guarded_impossible
    (t K L : Nat) (p c : Nat → Nat) (hK : 9 ≤ K)
    (hp : Canonical (orbit 196 t) p K)
    (hc : Canonical (orbit 196 (t+1)) c L)
    (hwidth : K+1=L)
    (hmap : ∀ i, i < L →
      nextColumns (columnSum p K) K i=columnSum c L i)
    (hmode : DecimalDigits.carry (columnSum p K) K=1)
    (hprefix : wordPrefix (columnSum p K) 6=[10,3,4,0,6,5])
    (hreverse : DecimalDigits.carry (columnSum c L) (L-6)=0) : False := by
  let qp := columnSum p K
  let qc := columnSum c L
  have hap : Admissible K qp := canonical_admissible _ _ _ hp
  have hac : Admissible L qc := canonical_admissible _ _ _ hc
  change wordPrefix qp 6=[10,3,4,0,6,5] at hprefix
  change (∀ i, i < L → nextColumns qp K i=qc i) at hmap
  change DecimalDigits.carry qp K=1 at hmode
  change DecimalDigits.carry qc (L-6)=0 at hreverse
  obtain ⟨hp0,hp1,hp2,hp3,hp4,hp5⟩ :=
    six_prefix_fields qp 10 3 4 0 6 5 hprefix
  have hpl6 : DecimalDigits.carry qp 6=0 := by
    simp only [DecimalDigits.carry,hp0,hp1,hp2,hp3,hp4,hp5,
      Nat.reduceAdd,Nat.reduceDiv]

  obtain ⟨a,J,ha,_hJ6,hJwidth,hAnext,hAmap,hAmem⟩ :=
    actual_six_predecessor_with_width t K p [10,3,4,0,6,5]
      (by omega) hp hprefix
  have hJ : 8 ≤ J := by omega
  let qa := columnSum a J
  have haa : Admissible J qa := canonical_admissible _ _ _ ha
  change nextWidth qa J=K at hAnext
  change (∀ i, i<K → nextColumns qa J i=qp i) at hAmap
  change wordPrefix qa 6 ∈ prefixPredecessors [10,3,4,0,6,5] at hAmem
  have hAbranches : prefixPredecessors [10,3,4,0,6,5] =
      [[9,13,0,0,15,9],[9,13,9,9,15,9]] := by
    decide +kernel
  rw [hAbranches] at hAmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hAmem
  have hAprefix : wordPrefix qa 6=[9,13,9,9,15,9] := by
    rcases hAmem with hbad | hgood
    · exact False.elim (six_ancestor_dead_actual_impossible
        nine_thirteen_zero_zero_fifteen_nine_dead (t-1) J a (by omega) ha hbad)
    · exact hgood
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5⟩ :=
    six_prefix_fields qa 9 13 9 9 15 9 hAprefix
  have hAmode : DecimalDigits.carry qa J=1 :=
    growing_of_head_nine_ten qa qp J K haa (by omega) hAmap ha0 hp0
  have hAK : J+1=K := by
    simpa only [nextWidth,hAmode,Nat.one_ne_zero,if_false] using hAnext
  have hal5 : DecimalDigits.carry qa 5=1 := by
    simp only [DecimalDigits.carry,ha0,ha1,ha2,ha3,ha4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hal6 : DecimalDigits.carry qa 6=1 := by
    change (qa 5+DecimalDigits.carry qa 5)/10=1
    rw [ha5,hal5]
  have hiA4 : J-1-4=J-5 := by omega
  have hiA5 : J-1-5=J-6 := by omega
  have hAdelay5 := folded_delay_update qa J 4 (by omega) haa.2.2.2.1
  simp only [Nat.reduceAdd,hiA4,ha4] at hAdelay5
  have hAemit5 := folded_emission_overflow qa J 5 (by omega) hAmode
  rw [hAmap 5 (by omega),hp5,ha5,hal5,hAdelay5] at hAemit5
  have hAr5bound := DecimalDigits.carry_bounded qa J haa.2.2.1 (J-5) (by omega)
  have hAr5 : DecimalDigits.carry qa (J-5)=0 := by omega
  have hAtransition5 := (folded_carry_transition qa J 5
    (by omega) haa.2.2.2.1).2
  rw [hiA5,ha5,hAr5] at hAtransition5
  have hAr6 : DecimalDigits.carry qa (J-6)=0 := by omega
  have hPr6bound := DecimalDigits.carry_bounded qp K hap.2.2.1 (K-6) (by omega)
  have hPr6 : DecimalDigits.carry qp (K-6)=1 := by
    by_cases hzero : DecimalDigits.carry qp (K-6)=0
    · exact False.elim
        (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
          qa qp J K 6 haa hap hAK hAmap hAmode (by omega) (by omega)
          ha5 hal6 hAr6 hzero)
    · omega

  have hCtransition6 := (folded_carry_transition qc L 6
    (by omega) hac.2.2.2.1).2
  rw [hreverse] at hCtransition6
  have hc6small : qc 6≤9 := by omega
  have hiP5 : K-1-5=K-6 := by omega
  have hPdelay6 := folded_delay_update qp K 5 (by omega) hap.2.2.2.1
  simp only [Nat.reduceAdd,Nat.reduceMod,hiP5,hp5,hPr6] at hPdelay6
  have hPemit6 := folded_emission_overflow qp K 6 (by omega) hmode
  rw [hmap 6 (by omega),hpl6,hPdelay6] at hPemit6
  have hPtransition6 := (folded_carry_transition qp K 6
    (by omega) hap.2.2.2.1).2
  rw [hPr6] at hPtransition6
  have hPnextbound := DecimalDigits.carry_bounded qp K hap.2.2.1 (K-1-6) (by omega)
  have hp6bound := hap.2.2.1 6 (by omega)
  have hp6range : 10≤qp 6 ∧ qp 6≤13 := by omega
  have hAtransition6 := (folded_carry_transition qa J 6
    (by omega) haa.2.2.2.1).2
  rw [hAr6] at hAtransition6
  have ha6bound : qa 6≤9 := by omega
  have hAdelay6 := folded_delay_update qa J 5 (by omega) haa.2.2.2.1
  simp only [Nat.reduceAdd,Nat.reduceMod,hiA5,ha5,hAr6] at hAdelay6
  have hAemit6 := folded_emission_overflow qa J 6 (by omega) hAmode
  rw [hAmap 6 (by omega),hal6,hAdelay6] at hAemit6
  have ha6small : qa 6≤3 := by omega

  obtain ⟨d,M,hd,_hM6,hMwidth,hDnext,hDmap,hDmem⟩ :=
    actual_six_predecessor_with_width (t-1) J a [9,13,9,9,15,9]
      (by omega) ha hAprefix
  let qd := columnSum d M
  have had : Admissible M qd := canonical_admissible _ _ _ hd
  have hM7 : 7≤M := by omega
  change nextWidth qd M=J at hDnext
  change (∀ i, i<J → nextColumns qd M i=qa i) at hDmap
  change wordPrefix qd 6 ∈ prefixPredecessors [9,13,9,9,15,9] at hDmem
  have hDbranches : prefixPredecessors [9,13,9,9,15,9] =
      [[4,16,14,4,7,9],[4,16,14,4,7,14],[4,16,14,9,7,4]] := by
    decide +kernel
  rw [hDbranches] at hDmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hDmem
  have hDprefix : wordPrefix qd 6=[4,16,14,4,7,9] := by
    rcases hDmem with hgood | hbad | hbad
    · exact hgood
    · exact False.elim (six_ancestor_dead_actual_impossible
        Actual196C2BOneJZeroFirstZeroCertificate.chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ((t-1)-1) M d (by omega) hd hbad)
    · exact False.elim (six_ancestor_dead_actual_impossible
        Actual196C2BOneJZeroFirstZeroCertificate.chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ((t-1)-1) M d (by omega) hd hbad)
  obtain ⟨hd0,hd1,hd2,hd3,hd4,hd5⟩ :=
    six_prefix_fields qd 4 16 14 4 7 9 hDprefix
  have hDmode : DecimalDigits.carry qd M=0 :=
    nongrowing_of_small_head qd qa M J 4 9 had (by omega)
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
  have hDr6 : DecimalDigits.carry qd (M-6)=1 := by omega
  have hDemit6 := folded_emission_no_overflow qd M 6
    (by omega) had.2.2.2.1 hDmode
  rw [hDmap 6 (by omega),hdl6] at hDemit6
  have hDtransition6 := (folded_carry_transition qd M 6
    (by omega) had.2.2.2.1).2
  rw [hDr6] at hDtransition6
  have hDnextbound := DecimalDigits.carry_bounded qd M had.2.2.1 (M-1-6) (by omega)
  have hd6bound := had.2.2.1 6 (by omega)
  have hd6range : 10≤qd 6 ∧ qd 6≤11 := by omega

  obtain ⟨e,N,he,_hN6,hNwidth,hEnext,hEmap,hEmem⟩ :=
    actual_six_predecessor_with_width ((t-1)-1) M d [4,16,14,4,7,9]
      (by omega) hd hDprefix
  let qe := columnSum e N
  have hae : Admissible N qe := canonical_admissible _ _ _ he
  have hN7 : 7≤N := by omega
  change nextWidth qe N=M at hEnext
  change (∀ i, i<M → nextColumns qe N i=qd i) at hEmap
  change wordPrefix qe 6 ∈ prefixPredecessors [4,16,14,4,7,9] at hEmem
  have hEbranches : prefixPredecessors [4,16,14,4,7,9] =
      [[2,8,7,2,3,9],[2,8,7,2,3,14]] := by
    decide +kernel
  rw [hEbranches] at hEmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEmem
  have hEprefix : wordPrefix qe 6=[2,8,7,2,3,9] := by
    rcases hEmem with hgood | hbad
    · exact hgood
    · exact False.elim (six_ancestor_dead_actual_impossible
        two_eight_seven_two_three_fourteen_dead (((t-1)-1)-1) N e (by omega) he hbad)
  obtain ⟨he0,he1,he2,he3,he4,he5⟩ :=
    six_prefix_fields qe 2 8 7 2 3 9 hEprefix
  have hEmode : DecimalDigits.carry qe N=0 :=
    nongrowing_of_small_head qe qd N M 2 4 hae (by omega)
      hEmap he0 hd0 (by decide) (by decide)
  have hNM : N=M := by
    simpa only [nextWidth,hEmode,if_pos rfl] using hEnext
  have hel5 : DecimalDigits.carry qe 5=0 := by
    simp only [DecimalDigits.carry,he0,he1,he2,he3,he4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hel6 : DecimalDigits.carry qe 6=0 := by
    change (qe 5+DecimalDigits.carry qe 5)/10=0
    rw [he5,hel5]
  have hiE5 : N-1-5=N-6 := by omega
  have hEemit5 := folded_emission_no_overflow qe N 5
    (by omega) hae.2.2.2.1 hEmode
  rw [hEmap 5 (by omega),hd5,he5,hel5,hiE5] at hEemit5
  have hEr6bound := DecimalDigits.carry_bounded qe N hae.2.2.1 (N-6) (by omega)
  have hEr6 : DecimalDigits.carry qe (N-6)=1 := by omega
  have hEemit6 := folded_emission_no_overflow qe N 6
    (by omega) hae.2.2.2.1 hEmode
  rw [hEmap 6 (by omega),hel6] at hEemit6
  have hEtransition6 := (folded_carry_transition qe N 6
    (by omega) hae.2.2.2.1).2
  rw [hEr6] at hEtransition6
  have hEnextbound := DecimalDigits.carry_bounded qe N hae.2.2.1 (N-1-6) (by omega)
  have he6bound := hae.2.2.1 6 (by omega)
  have he6 : qe 6=15 := by omega
  have hEseven : wordPrefix qe 7=[2,8,7,2,3,9,15] := by
    change [qe 0,qe 1,qe 2,qe 3,qe 4,qe 5,qe 6]=[2,8,7,2,3,9,15]
    rw [he0,he1,he2,he3,he4,he5,he6]
  exact Actual196C2BOneJZeroSeventhFifteenObstruction.actual_two_eight_seven_two_three_nine_fifteen_impossible
    (((t-1)-1)-1) N e (by omega) he hEseven

#print axioms actual_ten_three_four_zero_six_five_guarded_impossible

end Actual196C2BOneJZeroCaseFourObstruction
