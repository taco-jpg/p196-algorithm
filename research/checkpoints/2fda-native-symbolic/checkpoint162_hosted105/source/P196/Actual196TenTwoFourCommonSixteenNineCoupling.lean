import P196.Actual196TenTwoFourCommonGrowingSourceFrame

/-!
Two SAME growing maps q -> j -> i in the selected sixteen/nine branch.
The exact target eight-prefix derives width at least sixteen by reflection
and odd-center parity. No extra age or width premise is introduced.
The original six-column source frame is retained in the new eight-column frame.
Both private carry/emission utilities are exact accepted925d copies.
All source bits and the final next reverse port remain independent.
-/
namespace Actual196TenTwoFourCommonSixteenNineCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196TenTwoFourCommonGrowingSourceFrame

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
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

private theorem selected_sixteen_nine_width
    (i : Nat → Nat) (M : Nat) (hi : Admissible M i) (hM : 8≤M)
    (hp : wordPrefix i 8=[1,3,6,8,13,17,16,9]) : 16≤M := by
  have h0 : i 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : i 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : i 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : i 3=8 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : i 4=13 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : i 5=17 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have h6 : i 6=16 := congrArg (fun xs : List Nat => xs.getD 6 0) hp
  have h7 : i 7=9 := congrArg (fun xs : List Nat => xs.getD 7 0) hp
  by_cases hlarge : 16≤M
  · exact hlarge
  · have hcases : M=8 ∨ M=9 ∨ M=10 ∨ M=11 ∨
        M=12 ∨ M=13 ∨ M=14 ∨ M=15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs := hi.2.2.2.1 0 (by decide)
      change i 0=i 7 at hs
      omega
    · have hs := hi.2.2.2.1 1 (by decide)
      change i 1=i 7 at hs
      omega
    · have hs := hi.2.2.2.1 2 (by decide)
      change i 2=i 7 at hs
      omega
    · have hs := hi.2.2.2.1 3 (by decide)
      change i 3=i 7 at hs
      omega
    · have hs := hi.2.2.2.1 4 (by decide)
      change i 4=i 7 at hs
      omega
    · have hs := hi.2.2.2.1 5 (by decide)
      change i 5=i 7 at hs
      omega
    · have hs := hi.2.2.2.1 6 (by decide)
      change i 6=i 7 at hs
      omega
    · have hc := hi.2.2.2.2 7 (by decide) (by decide)
      rw [h7] at hc
      exact False.elim ((by decide : (9 : Nat)%2≠0) hc)

structure CommonGrowingEightFrame (K : Nat) (q : Nat → Nat)
    (a b c d e f g : Nat) : Prop where
  previous : CommonGrowingSixFrame K q a b c d e
  f_bit : f<2
  g_bit : g<2
  source_prefix_eight :
    wordPrefix q 8=[9,12,1+9*a,3+9*b,6+9*c,2+9*d,6+9*e,4+9*f]
  lower_seven : DecimalDigits.carry q 7=e
  lower_eight : DecimalDigits.carry q 8=f
  reverse_seven : DecimalDigits.carry q (K-7)=f
  reverse_eight : DecimalDigits.carry q (K-8)=g
  last_reverse : SevenColumn.carry (q 7) g=f

theorem common_growing_sixteen_nine_columns
    (q j i : Nat → Nat) (K L M : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqg : DecimalDigits.carry q K=1)
    (hjg : DecimalDigits.carry j L=1)
    (hqj : ∀ n, n<L → nextColumns q K n=j n)
    (hji : ∀ n, n<M → nextColumns j L n=i n)
    (hjp : wordPrefix j 6=[10,2,4,4,9,8])
    (hip : wordPrefix i 8=[1,3,6,8,13,17,16,9]) :
    16≤M ∧ j 6=8 ∧ j 7=10 ∧
    DecimalDigits.carry j 6=0 ∧ DecimalDigits.carry j 7=0 ∧
    DecimalDigits.carry j 8=1 ∧
    DecimalDigits.carry j (L-6)=0 ∧ DecimalDigits.carry j (L-7)=1 ∧
    ∃ a b c d e f g, CommonGrowingEightFrame K q a b c d e f g := by
  have hM16 := selected_sixteen_nine_width i M hi hM hip
  have hL : 15≤L := by omega
  have hK : 14≤K := by omega
  obtain ⟨a,b,c,d,e,hs⟩ :=
    ten_two_four_four_nine_eight_growing_source q j K L hq (by omega)
      hKL hqg hqj hjp
  have hj0 : j 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hjp
  have hj1 : j 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hjp
  have hj2 : j 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) hjp
  have hj3 : j 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hjp
  have hj4 : j 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hjp
  have hj5 : j 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) hjp
  have hi6 : i 6=16 := congrArg (fun xs : List Nat => xs.getD 6 0) hip
  have hi7 : i 7=9 := congrArg (fun xs : List Nat => xs.getD 7 0) hip
  have hjlo6 : DecimalDigits.carry j 6=0 := by
    simp only [DecimalDigits.carry,hj0,hj1,hj2,hj3,hj4,hj5,
      Nat.reduceAdd,Nat.reduceDiv]
  let x := DecimalDigits.carry j (L-6)
  let y := DecimalDigits.carry j (L-7)
  let z := DecimalDigits.carry j (L-8)
  have hx : x<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-6) (Nat.sub_le L 6)
    dsimp [x]
    omega
  have hy : y<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-7) (Nat.sub_le L 7)
    dsimp [y]
    omega
  have hz : z<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-8) (Nat.sub_le L 8)
    dsimp [z]
    omega
  have jrev6 := reverse_frame j L 6 hj (by omega)
  change SevenColumn.carry (j 6) y=x at jrev6
  have jrev7 := reverse_frame j L 7 hj (by omega)
  change SevenColumn.carry (j 7) z=y at jrev7
  have jem6 := growing_emission j L 6 hj (by omega) (by decide) hjg
  change nextColumns j L 6=SevenColumn.lowDigit (j 6) (DecimalDigits.carry j 6)+
    SevenColumn.lowDigit (j 5) x at jem6
  rw [hji 6 (by omega),hi6,hjlo6,hj5] at jem6
  have jprev6 : SevenColumn.carry (8+9*0) x=0 := by
    change (8+x)/10=0
    omega
  obtain ⟨hj6,hcarry7⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      8 8 0 (j 6) x y (by decide) (by decide) (by decide)
      (by have hb := hj.2.2.1 6 (by omega); omega) hx hy
      jprev6 jem6 jrev6
  have hjlo7 : DecimalDigits.carry j 7=x := by
    change SevenColumn.carry (j 6) (DecimalDigits.carry j 6)=x
    rw [hjlo6]
    exact hcarry7
  have jem7 := growing_emission j L 7 hj (by omega) (by decide) hjg
  change nextColumns j L 7=SevenColumn.lowDigit (j 7) (DecimalDigits.carry j 7)+
    SevenColumn.lowDigit (j 6) y at jem7
  rw [hji 7 (by omega),hi7,hjlo7,hj6] at jem7
  have jprev7 : SevenColumn.carry (8+9*x) y=x := by
    rw [←hj6]
    exact jrev6
  obtain ⟨hj7,hcarry8⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      8 1 x (j 7) y z (by decide) (by decide) hx
      (by have hb := hj.2.2.1 7 (by omega); omega) hy hz
      jprev7 jem7 jrev7
  have hjlo8 : DecimalDigits.carry j 8=y := by
    change SevenColumn.carry (j 7) (DecimalDigits.carry j 7)=y
    rw [hjlo7]
    exact hcarry8
  have hq5 : q 5=2+9*d :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hs.source_prefix
  have qem6 := growing_emission q K 6 hq (by omega) (by decide) hqg
  change nextColumns q K 6=SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (K-6)) at qem6
  rw [hqj 6 (by omega),hs.lower_six,hq5,hs.reverse_six] at qem6
  have hdelay6 : SevenColumn.lowDigit (2+9*d) e≤3 := by
    have hd := hs.d_bit
    have he := hs.e_bit
    rcases (show d=0 ∨ d=1 by omega) with rfl | rfl <;>
      simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] <;> omega
  have hlow6 : SevenColumn.lowDigit (q 6) d≤9 := by
    unfold SevenColumn.lowDigit
    omega
  have hj6le : j 6≤12 := by omega
  have hx0 : x=0 := by omega
  have hJ6 : j 6=8 := by omega
  let f := DecimalDigits.carry q (K-7)
  let g := DecimalDigits.carry q (K-8)
  have hf : f<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-7) (Nat.sub_le K 7)
    dsimp [f]
    omega
  have hg : g<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-8) (Nat.sub_le K 8)
    dsimp [g]
    omega
  have qrev6 := reverse_frame q K 6 hq (by omega)
  change SevenColumn.carry (q 6) f=DecimalDigits.carry q (K-6) at qrev6
  rw [hs.reverse_six] at qrev6
  have qrev7 := reverse_frame q K 7 hq (by omega)
  change SevenColumn.carry (q 7) g=f at qrev7
  have qprev6 : SevenColumn.carry (2+9*d) e=d := by
    rw [←hq5]
    exact hs.last_reverse
  rw [hJ6] at qem6
  obtain ⟨hq6,hqcarry7⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      2 6 d (q 6) e f (by decide) (by decide) hs.d_bit
      (by have hb := hq.2.2.1 6 (by omega); omega) hs.e_bit hf
      qprev6 qem6 qrev6
  have hqlo7 : DecimalDigits.carry q 7=e := by
    change SevenColumn.carry (q 6) (DecimalDigits.carry q 6)=e
    rw [hs.lower_six]
    exact hqcarry7
  have qem7 := growing_emission q K 7 hq (by omega) (by decide) hqg
  change nextColumns q K 7=SevenColumn.lowDigit (q 7) (DecimalDigits.carry q 7)+
    SevenColumn.lowDigit (q 6) f at qem7
  rw [hqj 7 (by omega),hqlo7,hq6] at qem7
  have hdelay7 : 5≤SevenColumn.lowDigit (6+9*e) f := by
    have he := hs.e_bit
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;>
      simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] <;> omega
  have hj7ge : 5≤j 7 := by omega
  have hy1 : y=1 := by omega
  have hJ7 : j 7=10 := by omega
  have qprev7 : SevenColumn.carry (6+9*e) f=e := by
    rw [←hq6]
    exact qrev6
  rw [hJ7] at qem7
  obtain ⟨hq7,hqcarry8⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      6 4 e (q 7) f g (by decide) (by decide) hs.e_bit
      (by have hb := hq.2.2.1 7 (by omega); omega) hf hg
      qprev7 qem7 qrev7
  have hqlo8 : DecimalDigits.carry q 8=f := by
    change SevenColumn.carry (q 7) (DecimalDigits.carry q 7)=f
    rw [hqlo7]
    exact hqcarry8
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs.source_prefix
  have hq1 : q 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hs.source_prefix
  have hq2 : q 2=1+9*a :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hs.source_prefix
  have hq3 : q 3=3+9*b :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hs.source_prefix
  have hq4 : q 4=6+9*c :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hs.source_prefix
  have hsource : wordPrefix q 8=
      [9,12,1+9*a,3+9*b,6+9*c,2+9*d,6+9*e,4+9*f] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7]=_
    rw [hq0,hq1,hq2,hq3,hq4,hq5,hq6,hq7]
  exact ⟨hM16,hJ6,hJ7,hjlo6,hjlo7.trans hx0,hjlo8.trans hy1,hx0,hy1,
    a,b,c,d,e,f,g,⟨hs,hf,hg,hsource,hqlo7,hqlo8,rfl,rfl,qrev7⟩⟩

#print axioms common_growing_sixteen_nine_columns

end Actual196TenTwoFourCommonSixteenNineCoupling
