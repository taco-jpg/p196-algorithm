import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
An actual fifth-column obstruction for the source-second-three arm.
Every earlier row is the canonical predecessor of the supplied actual row.
The existing head-one, uncons, inverse-uniqueness and growing-balance APIs
are reused directly. The first three small helpers are attributed unchanged
to the source-only15e0 packet and its existing ZeroReturnStructure layout.
No inverse enumeration or numerical trajectory is used.
-/
namespace Actual196TwelveThreeLowFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5=[q 0,q 1,q 2,q 3,q 4] := by
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 5=[v,a,b,c,d]) :
    q 0=v+9 ∧ OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[v,a,b,c] at hp4
  have hzero := (growing_four_frame v a b c hv1 hv9 q K ha
    (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4=[a,b,c,d] at hrest
  have hlow : SevenColumn.carry (v+9) 0=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hrest,hzero,hlow] at htail
  exact ⟨hzero,htail⟩


private theorem one_ten_source
    (a z r : Nat) (ha : a<19) (hz : z<2) (hr : r<2)
    (he : 10=SevenColumn.lowDigit a 1+SevenColumn.lowDigit 10 z)
    (hy : SevenColumn.carry a r=z) :
    a=18 ∧ z=1 ∧ SevenColumn.carry a 1=1 := by
  have _ha_preserved := ha
  have hz1 : z=1 := by
    unfold SevenColumn.lowDigit at he
    omega
  have ha18 : a=18 := by
    rw [hz1] at he hy
    unfold SevenColumn.lowDigit at he
    unfold SevenColumn.carry at hy
    omega
  refine ⟨ha18,hz1,?_⟩
  rw [ha18]
  all_goals decide +kernel

private theorem one_ten_third_lower
    (v w x : Nat) (s : List Nat)
    (h : OverflowTail [10,v,w,x] s 10 1 1) : 8≤v := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨_B,r,_s2,_hs1,_hB,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨ha,_hp1,hlow⟩ := one_ten_source A p r hA hp hr hv0 hy1
  rw [hlow,ha] at hv1
  have hl : SevenColumn.lowDigit 18 r=8+r := by
    unfold SevenColumn.lowDigit
    omega
  rw [hl] at hv1
  omega

private theorem one_ten_eight_eighteen_fifth_lower
    (v : Nat) (s : List Nat)
    (h : OverflowTail [10,8,18,v] s 10 1 1) : 8≤v := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,r,_s2,_hs1,hB,hr,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,z,_s3,_hs2,hC,hz,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,n,_s4,_hs3,_hD,hn,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨ha,_hp1,halow⟩ := one_ten_source A p r hA hp hr hv0 hy1
  have hbvalue : B=9 ∧ r=0 := by
    rw [halow,ha] at hv1
    unfold SevenColumn.lowDigit at hv1
    omega
  have hblow : SevenColumn.carry B 1=1 := by
    rw [hbvalue.1]
    all_goals decide +kernel
  have hz0 : z=0 := by
    rw [hbvalue.1,hbvalue.2] at hy2
    unfold SevenColumn.carry at hy2
    omega
  have hcvalue : C=8 := by
    rw [halow,hblow,hbvalue.1,hz0] at hv2
    rw [hz0] at hy3
    unfold SevenColumn.lowDigit at hv2
    unfold SevenColumn.carry at hy3
    omega
  have hclow : SevenColumn.carry C 1=0 := by
    rw [hcvalue]
    all_goals decide +kernel
  have he : v=SevenColumn.lowDigit D 0+SevenColumn.lowDigit 8 n := by
    rw [halow,hblow,hclow,hcvalue] at hv3
    exact hv3
  have hl : SevenColumn.lowDigit 8 n=8+n := by
    unfold SevenColumn.lowDigit
    omega
  rw [hl] at he
  omega

private theorem actual_one_ten_five_tail
    (t L a b c : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,10,a,b,c]) :
    ∃ s, OverflowTail [10,a,b,c] s 10 1 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hK : 5≤K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  exact ⟨segment q 1 4,(growing_five_frame 1 10 a b c (by decide)
    (by decide) q K ha hK ho hip).2⟩

private theorem actual_nongrowing_five_relation
    (t L a b c d e : Nat) (f : Nat → Nat) (hL : 6≤L)
    (hf : Canonical (orbit 196 t) f L)
    (hp : wordPrefix (columnSum f L) 5=[a,b,c,d,e])
    (hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[a,b,c,d,e] →
      DecimalDigits.carry q K=0) :
    ∃ g K, Canonical (orbit 196 (t-1)) g K ∧ K=L ∧
      NoOverflow [a,b,c,d,e] (wordPrefix (columnSum g K) 5) 0 0 := by
  have ht := actual_width_four_positive t L f (by omega) hf
  obtain ⟨g,K,hg,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L f ht hf
  let q := columnSum g K
  have ha : Admissible K q := canonical_admissible _ _ _ hg
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_five q K L f (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  exact ⟨g,K,hg,hKL,nongrowing_prefix q K 5 [a,b,c,d,e] ha hK ho hip⟩

private theorem forward_small_second_nongrowing
    (v w : Nat) (p : List Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (hgap : w+1<v) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+2≤K)
    (hp : wordPrefix (nextColumns q K) (p.length+2)=v::w::p) :
    DecimalDigits.carry q K=0 := by
  apply short_forward_nongrowing v (w::p) hv1 hv9 ?_ q K ha hK hp
  intro s hs
  obtain ⟨A,z,_rest,_hshape,_hA,hz,hy,he,_tail⟩ := overflow_uncons hs
  have hb := growing_output_bounds v 1 w A z (by decide) hz hy he
  omega

private theorem nongrowing_six_bit
    (q A z : Nat) (hq : q<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 6+9*q=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=13+4*q ∧ z=q ∧ SevenColumn.carry A 0=1 := by
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (6+9*q) A 0 1 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=13+4*q := by omega
  have hz' : z=q := by omega
  exact ⟨ha',hz',hlow⟩

private theorem nongrowing_seven_bit
    (q r A z : Nat) (hq : q<2) (hr : r<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=q)
    (he : 7+9*r=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=3+4*r+10*q ∧ z=r ∧ SevenColumn.carry A 1=q := by
  have _hq_preserved := hq
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (7+9*r) A 1 q z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=3+4*r+10*q := by omega
  have hz' : z=r := by omega
  exact ⟨ha',hz',hlow⟩

private theorem twelve_three_nongrowing_source
    (q r D : Nat) (hq : q<2) (hr : r<2) (s : List Nat)
    (h : NoOverflow [12,3,6+9*q,7+9*r,D] s 0 0) :
    ∃ A z, s=[6,1,13+4*q,3+4*r+10*q,A] ∧
      A<19 ∧ z<2 ∧ SevenColumn.carry A z=r ∧
      D=SevenColumn.lowDigit A q+SevenColumn.lowDigit A z := by
  obtain ⟨A0,p0,s1,hs0,hA0,hp0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=6 ∧ p0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 12 A0 0 0 p0
      (by decide) (by decide) (by decide) hA0 (by decide) hp0 hy0 hv0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,p1,s2,hs1,hA1,hp1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=1 ∧ p1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 3 A1 0 0 p1
      (by decide) (by decide) (by decide) hA1 (by decide) hp1 hy1 hv1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,p2,s3,hs2,hA2,hp2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_six_bit q A2 p2 hq hA2 hp2 hy2 hv2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,p3,s4,hs3,hA3,hp3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_seven_bit q r A3 p3 hq hr hA3 hp3 hy3 hv3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A,z,_s5,hs4,hA,hz,hy,hv,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  refine ⟨A,z,?_,hA,hz,hy,hv⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem nongrowing_thirteen_bit
    (q A z : Nat) (hq : q<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 13+4*q=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=16+2*q ∧ z=1 ∧ SevenColumn.carry A 0=1 := by
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (13+4*q) A 0 1 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=16+2*q := by omega
  have hz' : z=1 := by omega
  exact ⟨ha',hz',hlow⟩

private theorem nongrowing_three_four_ten_bits
    (q r A z : Nat) (hq : q<2) (hr : r<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 3+4*r+10*q=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=11+2*r+5*q ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
  obtain ⟨ha,hzv,hlow⟩ := nongrowing_inverse_unique (3+4*r+10*q) A 1 1 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have ha' : A=11+2*r+5*q := by omega
  have hz' : z=0 := by omega
  exact ⟨ha',hz',hlow⟩

private theorem six_one_nongrowing_source
    (q r A : Nat) (hq : q<2) (hr : r<2) (s : List Nat)
    (h : NoOverflow [6,1,13+4*q,3+4*r+10*q,A] s 0 0) :
    ∃ B z, s=[3,0,16+2*q,11+2*r+5*q,B] ∧
      B<19 ∧ z<2 ∧ SevenColumn.carry B z=0 ∧
      A=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B z := by
  obtain ⟨A0,p0,s1,hs0,hA0,hp0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=3 ∧ p0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 6 A0 0 0 p0
      (by decide) (by decide) (by decide) hA0 (by decide) hp0 hy0 hv0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,p1,s2,hs1,hA1,hp1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=0 ∧ p1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 1 A1 0 0 p1
      (by decide) (by decide) (by decide) hA1 (by decide) hp1 hy1 hv1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,p2,s3,hs2,hA2,hp2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_thirteen_bit q A2 p2 hq hA2 hp2 hy2 hv2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,p3,s4,hs3,hA3,hp3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_three_four_ten_bits q r A3 p3 hq hr hA3 hp3 hy3 hv3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨B,z,_s5,hs4,hB,hz,hy,hv,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  refine ⟨B,z,?_,hB,hz,hy,hv⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem nongrowing_zero_reverse_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 0=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=10 ∧ z=0 ∧ SevenColumn.carry A 0=1 := by
  have _hA_preserved := hA
  have hvalues : A=10 ∧ z=0 := by
    unfold SevenColumn.lowDigit at he
    unfold SevenColumn.carry at hy
    omega
  refine ⟨hvalues.1,hvalues.2,?_⟩
  rw [hvalues.1]
  all_goals decide +kernel

private theorem nongrowing_sixteen_bit
    (q A z : Nat) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 16+2*q=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=7+q ∧ z=1 ∧ SevenColumn.carry A 1=0 := by
  have hAz : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA9 : A≤9 := by omega
  have hA8 : A≤8 := by
    by_cases h9 : A=9
    · rw [h9] at he
      unfold SevenColumn.lowDigit at he
      omega
    · omega
  have hA1 : A+1<10 := by omega
  have hlinear : 16+2*q=(A+1)+(A+z) := by
    simpa only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hA1,
      Nat.mod_eq_of_lt hAz] using he
  have hvalues : A=7+q ∧ z=1 := by omega
  refine ⟨hvalues.1,hvalues.2,?_⟩
  exact Nat.div_eq_of_lt hA1

private theorem nongrowing_reverse_one_upper
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1) :
    SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z≤17 := by
  have hsum : 10≤A+z := by
    unfold SevenColumn.carry at hy
    omega
  have hAlo : 9≤A := by omega
  by_cases h9 : A=9
  · have hz1 : z=1 := by omega
    subst A
    subst z
    decide +kernel
  · have hten : 10≤A := by omega
    unfold SevenColumn.lowDigit
    omega

private theorem nongrowing_lower_one_source_bound
    (v A z n : Nat)
    (hy : SevenColumn.carry A z=0)
    (he : v=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z)
    (hv : v≤2*n+1) (hne : v≠9) : A≤n := by
  have hAz : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA9 : A≤9 := by omega
  have hAne : A≠9 := by
    intro h9
    have hz0 : z=0 := by omega
    have hv9 : v=9 := by simpa [h9,hz0,SevenColumn.lowDigit] using he
    exact hne hv9
  have hA1 : A+1<10 := by omega
  have hlinear : v=(A+1)+(A+z) := by
    simpa only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hA1,
      Nat.mod_eq_of_lt hAz] using he
  omega

private theorem three_zero_nongrowing_source
    (q r B : Nat) (s : List Nat)
    (h : NoOverflow [3,0,16+2*q,11+2*r+5*q,B] s 0 0) :
    ∃ rest, s=1::10::(7+q)::rest ∧
      NoOverflow [11+2*r+5*q,B] rest 0 1 := by
  obtain ⟨A0,p0,s1,hs0,hA0,hp0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ p0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 3 A0 0 0 p0
      (by decide) (by decide) (by decide) hA0 (by decide) hp0 hy0 hv0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,p1,s2,hs1,hA1,hp1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_zero_reverse_one A1 p1 hA1 hp1 hy1 hv1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,p2,s3,hs2,_hA2,hp2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_sixteen_bit q A2 p2 hp2 hy2 hv2
  rw [h2.2.2,h2.2.1] at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,h0.1,h1.1,h2.1]

theorem actual_twelve_three_low_fifth_impossible
    (t L q r D : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hq : q<2) (hr : r<2) (hD : D≤15) (hDne : D≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[12,3,6+9*q,7+9*r,D]) : False := by
  have hmodeT : ∀ z K, Admissible K z → 5≤K →
      wordPrefix (nextColumns z K) 5=[12,3,6+9*q,7+9*r,D] →
      DecimalDigits.carry z K=0 := by
    intro z K ha _hK hip
    have hh := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns z K 0=12 at hh
    exact forward_head_gt_ten_nongrowing z K ha (by omega)
  obtain ⟨u,U,hu,hUL,hTU⟩ := actual_nongrowing_five_relation t L
    12 3 (6+9*q) (7+9*r) D d hL hd hp hmodeT
  obtain ⟨A,pa,hup,_hA,_hpa,hyA,heA⟩ :=
    twelve_three_nongrowing_source q r D hq hr (wordPrefix (columnSum u U) 5) hTU
  have hU : 6≤U := by omega
  have hmodeU : ∀ z K, Admissible K z → 5≤K →
      wordPrefix (nextColumns z K) 5=[6,1,13+4*q,3+4*r+10*q,A] →
      DecimalDigits.carry z K=0 := by
    intro z K ha hK hip
    exact forward_small_second_nongrowing 6 1 [13+4*q,3+4*r+10*q,A]
      (by decide) (by decide) (by decide) z K ha hK hip
  obtain ⟨v,V,hv,hVU,hUV⟩ := actual_nongrowing_five_relation (t-1) U
    6 1 (13+4*q) (3+4*r+10*q) A u hU hu hup hmodeU
  obtain ⟨B,pb,hvp,_hB,_hpb,hyB,heB⟩ :=
    six_one_nongrowing_source q r A hq hr (wordPrefix (columnSum v V) 5) hUV
  have hV : 6≤V := by omega
  have hmodeV : ∀ z K, Admissible K z → 5≤K →
      wordPrefix (nextColumns z K) 5=[3,0,16+2*q,11+2*r+5*q,B] →
      DecimalDigits.carry z K=0 := by
    intro z K ha hK hip
    exact forward_small_second_nongrowing 3 0 [16+2*q,11+2*r+5*q,B]
      (by decide) (by decide) (by decide) z K ha hK hip
  obtain ⟨w,W,hw,hWV,hVW⟩ := actual_nongrowing_five_relation ((t-1)-1) V
    3 0 (16+2*q) (11+2*r+5*q) B v hV hv hvp hmodeV
  obtain ⟨rest,hwp,htail⟩ :=
    three_zero_nongrowing_source q r B (wordPrefix (columnSum w W) 5) hVW
  obtain ⟨C,z,s1,hs0,hC,hz,hyC,hvC,tailC⟩ := nongrowing_uncons htail
  obtain ⟨E,n,_s2,hs1,_hE,_hn,hyE,hvE,tailE⟩ := nongrowing_uncons tailC
  cases tailE
  have hword : wordPrefix (columnSum w W) 5=[1,10,7+q,C,E] := by
    rw [hwp,hs0,hs1]
  have hW : 6≤W := by omega
  obtain ⟨s,hs⟩ := actual_one_ten_five_tail (((t-1)-1)-1) W (7+q) C E
    w hW hw hword
  have hthird := one_ten_third_lower (7+q) C E s hs
  have hq1 : q=1 := by omega
  have hupper := nongrowing_reverse_one_upper C z hC hz hyC
  rw [← hvC] at hupper
  have hr0 : r=0 := by omega
  have hv16 : 16=SevenColumn.lowDigit C 0+SevenColumn.lowDigit C z := by
    simpa [hq1,hr0] using hvC
  have hCports : C=18 ∧ z=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 16 C 0 1 z
      (by decide) (by decide) (by decide) hC (by decide) hz hyC hv16
  have hyA0 : SevenColumn.carry A pa=0 := by simpa [hr0] using hyA
  have heA1 : D=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A pa := by
    simpa [hq1] using heA
  have hAsmall : A≤7 := nongrowing_lower_one_source_bound D A pa 7
    hyA0 heA1 (by omega) hDne
  have hBsmall : B≤3 := nongrowing_lower_one_source_bound A B pb 3
    hyB heB (by omega) (by omega)
  have hyE0 : SevenColumn.carry E n=0 := by
    simpa only [hCports.2.1] using hyE
  have hvE1 : B=SevenColumn.lowDigit E 1+SevenColumn.lowDigit E n := by
    simpa only [hCports.2.2] using hvE
  have hEsmall : E≤1 := nongrowing_lower_one_source_bound B E n 1
    hyE0 hvE1 (by omega) (by omega)
  have hs' : OverflowTail [10,8,18,E] s 10 1 1 := by
    simpa [hq1,hCports.1] using hs
  have hElower := one_ten_eight_eighteen_fifth_lower E s hs'
  omega

end Actual196TwelveThreeLowFifthObstruction

#print axioms Actual196TwelveThreeLowFifthObstruction.actual_twelve_three_low_fifth_impossible
