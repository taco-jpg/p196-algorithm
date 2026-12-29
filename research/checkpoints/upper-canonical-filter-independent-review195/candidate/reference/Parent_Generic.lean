import OneEightLow111FourteenSixExclusion

namespace P196.Research.OneEightLow111UpperFourCanonicalReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111ZeroNineFutureEntry
open P196.Research.OneEightLow111ZeroPositiveMatchedReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
open P196.Research.OneEightLow111ZeroPositiveFutureFilter

open P196.Research.OneEightLow111FourteenUpperReturn



open P196.Research.OneEightLow111FourteenSixExclusion

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

private theorem future_after_canonical
    (q : Nat → Nat) (L k b : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (room : k+1<L) (hg : carry q L=1)
    (hcB : carry (nextColumns q L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ s, s<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) s≤9)
    (hb : b≤1) (state : CanonicalNineFuture q L k b) :
    UpperMatchedExitFuture q L (k+1) b := by
  obtain ⟨qNine,qLow,qBack,bValue,bLow,cLow⟩ := state
  obtain ⟨support,qLowNext,qBackNext,bFormula,bLowNext,cLowNext⟩ :=
    same_canonical_nine_future_complete_step q L k b hq hB room hg hcB hcC hsmall
      hb qNine qLow qBack bValue bLow cLow
  refine ⟨qLowNext,qBackNext,bFormula,bLowNext,cLowNext,
    support.1,support.2.1,support.2.2.1,support.2.2.2.1,?_⟩
  intro nine
  obtain ⟨qLow',qBack',bValue',bLow',cLow'⟩ := support.2.2.2.2 nine
  refine ⟨nine,qLow',qBack',bValue',bLow',?_⟩
  intro zero
  simpa only [zero,Nat.sub_zero] using cLow'

private theorem zero_low_high_triple_values
    (u t r e f g : Nat) (ub : u ≤ 18)
    (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (uh : 1 = (u + e) / 10)
    (tv : t = u % 10 + (u + e) % 10)
    (th : 1 = (t + f) / 10)
    (rv : r = t % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10) :
    u = 9 ∨ u = 14 ∨ u = 17 ∨ u = 18 := by
  by_cases uSmall : u < 10
  · exact Or.inl (by omega)
  · have uMod : u % 10 = u - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u)]
      exact Nat.mod_eq_of_lt (by omega)
    have ueMod : (u + e) % 10 = u + e - 10 := by
      rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ u + e)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [uMod,ueMod] at tv
    by_cases tSmall : t < 10
    · have tNine : t = 9 := by omega
      exact Or.inr (Or.inl (by omega))
    · have tMod : t % 10 = t - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t)]
        exact Nat.mod_eq_of_lt (by omega)
      have tfMod : (t + f) % 10 = t + f - 10 := by
        rw [Nat.mod_eq_sub_mod (by omega : 10 ≤ t + f)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [tMod,tfMod] at rv
      have uHigh : 17 ≤ u := by omega
      exact Or.inr (Or.inr (by omega))

private theorem nine_or_fourteen_zero_profile
    (u t r q e f g : Nat)
    (eb : e ≤ 1) (fb : f ≤ 1) (gb : g ≤ 1)
    (uh : 1 = (u + e) / 10)
    (tv : t = u % 10 + (u + e) % 10)
    (th : 1 = (t + f) / 10)
    (rv : r = t % 10 + (t + f) % 10)
    (rh : 1 = (r + g) / 10)
    (qv : q = r % 10 + (r + g) % 10)
    (values : u = 9 ∨ u = 14) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ e = 1 ∧ f = 1 ∧ g = 1 := by
  have current : t = 9 ∧ e = 1 := by
    rcases values with uNine | uFourteen
    · have eOne : e = 1 := by omega
      rw [uNine,eOne] at tv
      exact ⟨by omega,eOne⟩
    · have eMod : (14 + e) % 10 = 4 + e := by
        have reordered : 14 + e = (4 + e) + 10 := by omega
        rw [reordered,Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [uFourteen,eMod] at tv
      exact ⟨by omega,by omega⟩
  obtain ⟨tNine,eOne⟩ := current
  have fOne : f = 1 := by omega
  rw [tNine,fOne] at rv
  have rNine : r = 9 := by omega
  have gOne : g = 1 := by omega
  rw [rNine,gOne] at qv
  exact ⟨tNine,rNine,by omega,eOne,fOne,gOne⟩

private theorem low000_high011_small_rows
    (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : 0=(u+a)/10) (th : 1=(t+b)/10) (rh : 1=(r+c)/10)
    (et : t=u%10+(u+a)%10)
    (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=14+a ∧ r=8+2*a+b ∧ q=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
    (u=8 ∧ t=16+a ∧ r=12+2*a+b ∧ q=4+4*a+2*b+c) ∨
    (u=9 ∧ t=18 ∧ r=16+b ∧ q=12+2*b+c ∧ a=0) := by
  have sumSmall : u+a<10 := by omega
  have uSmall : u<10 := by omega
  have tValue : t=2*u+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt sumSmall] at et
    omega
  have uLower : 4≤u := by omega
  by_cases four : u=4
  · have aOne : a=1 := by omega
    have bOne : b=1 := by omega
    have tNine : t=9 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    have cOne : c=1 := by omega
    have qNine : q=9 := by
      simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inl ⟨four,tNine,rNine,qNine,aOne,bOne,cOne⟩
  · have uFive : 5≤u := by omega
    have tLower : 10≤t := by omega
    have tUpper : t≤18 := by omega
    have tDiv : t/10=1 := by omega
    have tbDiv : (t+b)/10=1 := by omega
    have tBalance := Nat.mod_add_div t 10
    have tbBalance := Nat.mod_add_div (t+b) 10
    rw [tDiv] at tBalance
    rw [tbDiv] at tbBalance
    have rValue : r+20=2*t+b := by omega
    have rLower : 9≤r := by omega
    have uCases : u=7 ∨ u=8 ∨ u=9 := by omega
    rcases uCases with seven | eight | nine
    · have tExact : t=14+a := by omega
      have rExact : r=8+2*a+b := by omega
      have qExact : q=(8+2*a+b)%10+(8+2*a+b+c)%10 := by
        simpa only [rExact] using eq
      exact Or.inr (Or.inl ⟨seven,tExact,rExact,qExact⟩)
    · have tExact : t=16+a := by omega
      have rExact : r=12+2*a+b := by omega
      have rDiv : r/10=1 := by omega
      have rcDiv : (r+c)/10=1 := by omega
      have rBalance := Nat.mod_add_div r 10
      have rcBalance := Nat.mod_add_div (r+c) 10
      rw [rDiv] at rBalance
      rw [rcDiv] at rcBalance
      have qExact : q=4+4*a+2*b+c := by omega
      exact Or.inr (Or.inr (Or.inl ⟨eight,tExact,rExact,qExact⟩))
    · have aZero : a=0 := by omega
      have tExact : t=18 := by omega
      have rExact : r=16+b := by omega
      have rDiv : r/10=1 := by omega
      have rcDiv : (r+c)/10=1 := by omega
      have rBalance := Nat.mod_add_div r 10
      have rcBalance := Nat.mod_add_div (r+c) 10
      rw [rDiv] at rBalance
      rw [rcDiv] at rcBalance
      have qExact : q=12+2*b+c := by omega
      exact Or.inr (Or.inr (Or.inr ⟨nine,tExact,rExact,qExact,aZero⟩))


def UpperFourLowZeroRows (U : Nat → Nat) (L k : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=14+a ∧ R k=8+2*a+b ∧ Q k=(8+2*a+b)%10+(8+2*a+b+c)%10) ∨
  (U k=8 ∧ T k=16+a ∧ R k=12+2*a+b ∧ Q k=4+4*a+2*b+c) ∨
  (U k=9 ∧ T k=18 ∧ R k=16+b ∧ Q k=12+2*b+c ∧ a=0)

def LowerFourNineRow (U : Nat → Nat) (L k : Nat) : Prop :=
  (U k=4 ∨ U k=9) ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=1

def LowerFourNinePorts (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k+1<W ∧ LowerMismatch P W k ∧ LowerFourNineRow U L k

def UpperFourLowZeroArrival (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k+1<W ∧ carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  UpperFourLowZeroRows U L k ∧
  ((LowerMismatch P W k ∧ U k=4) ∨
    (∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ Matched P W k base ∧ U k=5+base)) ∧
  (U k=4 → LowerFourNinePorts P U W L k)

private theorem upper_four_rows_values (U : Nat → Nat) (L k : Nat)
    (rows : UpperFourLowZeroRows U L k) :
    U k=4 ∨ U k=7 ∨ U k=8 ∨ U k=9 := by
  rcases rows with four | seven | eight | nine
  · exact Or.inl four.1
  · exact Or.inr (Or.inl seven.1)
  · exact Or.inr (Or.inr (Or.inl eight.1))
  · exact Or.inr (Or.inr (Or.inr nine.1))

private theorem upper_four_rows_four (U : Nat → Nat) (L k : Nat)
    (rows : UpperFourLowZeroRows U L k) (four : U k=4) :
    nextColumns U L k=9 ∧ nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1 := by
  rcases rows with row | seven | eight | nine
  · exact row.2
  · have value := seven.1; omega
  · have value := eight.1; omega
  · have value := nine.1; omega

private theorem upper_return_rows_four (U : Nat → Nat) (L k : Nat)
    (rows : UpperLow100NextRows U L k) (four : U k=4) :
    nextColumns U L k=9 ∧ nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1 := by
  rcases rows with row | six | seven | eight | nine
  · exact row.2
  · have value := six.1; omega
  · have value := seven.1; omega
  · have value := eight.1; omega
  · have value := nine.1; omega


theorem same_upper_four_low_zero_successor
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : k+1<W) (matched : Matched P W k 5)
    (rows : UpperLow100NextRows U L k) (four : U k=4)
    (lows : carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
      carry (nextColumns (nextColumns U L) L) k=0) :
    UpperFourLowZeroArrival P U W L (k+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨tNine,rNine,_qNine,uAfter,tAfter,rAfter⟩ :=
    upper_return_rows_four U L k rows four
  change T k=9 at tNine
  change R k=9 at rNine
  change carry T (L-(k+1))=1 at tAfter
  change carry R (L-(k+1))=1 at rAfter
  obtain ⟨ul,tl,rl⟩ := lows
  change carry T k=0 at tl
  change carry R k=0 at rl
  have nextUl : carry U (k+1)=0 := by rw [row_low U k,four,ul]
  have nextTl : carry T (k+1)=0 := by rw [row_low T k,tNine,tl]
  have nextRl : carry R (k+1)=0 := by rw [row_low R k,rNine,rl]
  have inside : k+1<L := by omega
  have ab := row_bit U L (L-(k+2)) hU (Nat.sub_le _ _)
  have bb := row_bit T L (L-(k+2)) hT (Nat.sub_le _ _)
  have cb := row_bit R L (L-(k+2)) hR (Nat.sub_le _ _)
  have uh := row_high U L (k+1) hU inside
  have th := row_high T L (k+1) hT inside
  have rh := row_high R L (k+1) hR inside
  simp only [Nat.add_assoc,Nat.reduceAdd,uAfter] at uh
  simp only [Nat.add_assoc,Nat.reduceAdd,tAfter] at th
  simp only [Nat.add_assoc,Nat.reduceAdd,rAfter] at rh
  have et := row_ng U L (k+1) hU inside hcU
  have er := row_ng T L (k+1) hT inside hcT
  have eq := row_ng R L (k+1) hR inside hcR
  change T (k+1)=_ at et
  change R (k+1)=_ at er
  change Q (k+1)=_ at eq
  simp only [Nat.add_assoc,Nat.reduceAdd,nextUl,Nat.add_zero] at et
  simp only [Nat.add_assoc,Nat.reduceAdd,nextTl,Nat.add_zero] at er
  simp only [Nat.add_assoc,Nat.reduceAdd,nextRl,Nat.add_zero] at eq
  have classified := low000_high011_small_rows
    (U (k+1)) (T (k+1)) (R (k+1)) (Q (k+1))
    (carry U (L-(k+2))) (carry T (L-(k+2))) (carry R (L-(k+2)))
    ab bb cb uh th rh et er eq
  have nextRows : UpperFourLowZeroRows U L (k+1) := by
    simpa only [UpperFourLowZeroRows,Nat.add_assoc,Nat.reduceAdd] using classified
  have support := upper_four_rows_values U L (k+1) nextRows
  have step := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W k 5 hP room hGrowP hPU (by decide) matched
  have outcome : (LowerMismatch P W (k+1) ∧ U (k+1)=4) ∨
      (∃ base, (base=2 ∨ base=3 ∨ base=4) ∧
        Matched P W (k+1) base ∧ U (k+1)=5+base) := by
    rcases step.2 with ⟨base,_bounded,nextMatch,value⟩ | ⟨lower,value⟩ |
      ⟨_upper,value⟩
    · exact Or.inr ⟨base,by omega,nextMatch,value⟩
    · exact Or.inl ⟨lower,by omega⟩
    · omega
  have pBit := row_bit P W (W-(k+1)) hP (Nat.sub_le _ _)
  have nonhead : P (k+1)≠10 := by
    rcases outcome with ⟨lower,_four⟩ | ⟨base,bases,nextMatch,_value⟩
    · have value := lower.1
      omega
    · have value := nextMatch.1
      omega
  have nextRoom := room_after_nonhead P W (k+1) hP room hP0 nonhead
  refine ⟨nextRoom,nextUl,nextTl,nextRl,uAfter,tAfter,rAfter,nextRows,outcome,?_⟩
  intro nextFour
  have lower : LowerMismatch P W (k+1) := by
    rcases outcome with ⟨atLower,_four⟩ | ⟨base,bases,_matched,value⟩
    · exact atLower
    · omega
  obtain ⟨tNext,rNext,qNext,ua,ta,ra⟩ := upper_four_rows_four U L (k+1) nextRows nextFour
  exact ⟨nextRoom,lower,Or.inl nextFour,tNext,rNext,qNext,
    nextUl,nextTl,nextRl,ua,ta,ra⟩


private theorem same_lower_four_nine_triple_transition
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i+1<L) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerFourNineRow U L i) : ZeroNineNextRows U L (i+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change (U i=4 ∨ U i=9) ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry U i=0 ∧ carry T i=0 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=1 at state
  obtain ⟨uValues,tNine,rNine,_qNine,uLow,tLow,rLow,uHigh,tHigh,rHigh⟩ := state
  have nextUl : carry U (i+1)=0 := by
    rcases uValues with four | nine
    · rw [row_low U i,four,uLow]
    · rw [row_low U i,nine,uLow]
  have nextTl : carry T (i+1)=0 := by rw [row_low T i,tNine,tLow]
  have nextRl : carry R (i+1)=0 := by rw [row_low R i,rNine,rLow]
  have ub := hU.2.2.1 (i+1) hi
  have eb := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have fb := row_bit T L (L-(i+2)) hT (Nat.sub_le _ _)
  have gb := row_bit R L (L-(i+2)) hR (Nat.sub_le _ _)
  have nextUHigh := row_high U L (i+1) hU hi
  have nextTHigh := row_high T L (i+1) hT hi
  have nextRHigh := row_high R L (i+1) hR hi
  simp only [Nat.add_assoc,Nat.reduceAdd,uHigh] at nextUHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,tHigh] at nextTHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rHigh] at nextRHigh
  have emitT := row_ng U L (i+1) hU hi hcU
  have emitR := row_ng T L (i+1) hT hi hcT
  have emitQ := row_ng R L (i+1) hR hi hcR
  change T (i+1)=_ at emitT
  change R (i+1)=_ at emitR
  change Q (i+1)=_ at emitQ
  simp only [Nat.add_assoc,Nat.reduceAdd,nextUl,Nat.add_zero] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,nextTl,Nat.add_zero] at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,nextRl,Nat.add_zero] at emitQ
  have values := zero_low_high_triple_values (U (i+1)) (T (i+1)) (R (i+1))
    (carry U (L-(i+2))) (carry T (L-(i+2))) (carry R (L-(i+2)))
    ub eb fb gb nextUHigh emitT nextTHigh emitR nextRHigh
  have profiles : (U (i+1)=9 ∨ U (i+1)=14) →
      T (i+1)=9 ∧ R (i+1)=9 ∧ Q (i+1)=9 ∧
      carry U (L-(i+2))=1 ∧ carry T (L-(i+2))=1 ∧
      carry R (L-(i+2))=1 := by
    intro value
    exact nine_or_fourteen_zero_profile (U (i+1)) (T (i+1)) (R (i+1)) (Q (i+1))
      (carry U (L-(i+2))) (carry T (L-(i+2))) (carry R (L-(i+2)))
      eb fb gb nextUHigh emitT nextTHigh emitR nextRHigh emitQ value
  refine ⟨values,nextUl,nextTl,nextRl,uHigh,tHigh,rHigh,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using emitT
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using emitR
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using emitQ
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using profiles

def LowerCanonicalMatchedReturn
    (A P U : Nat → Nat) (V W L start b : Nat) : Prop :=
  ∃ lowerExit lowerBase,
    (start<lowerExit ∧ lowerExit<W ∧ lowerBase≤8 ∧
      Matched P W lowerExit lowerBase ∧ U lowerExit=lowerBase+10 ∧
      (∀ s, start≤s → s<lowerExit →
        LowerMismatch P W s ∧ (start<s → U s=9))) ∧
    lowerExit+1<W ∧ lowerExit<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    P lowerExit=lowerBase ∧ carry P (lowerExit+1)=0 ∧ carry P (W-lowerExit)=0 ∧
    (U lowerExit=14 ∨ U lowerExit=17 ∨ U lowerExit=18) ∧
    ZeroNineNextRows U L lowerExit ∧ AncestorPhase A V lowerExit ∧
    UpperMatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L)
      L lowerExit b ∧
    (∀ s, start≤s → s<lowerExit →
      LowerFourNinePorts P U W L s ∧ AncestorPhase A V s ∧
      CanonicalNineFuture (nextColumns (nextColumns (nextColumns U L) L) L) L s b)


theorem same_lower_four_nine_canonical_finite_return
    (A P U : Nat → Nat) (V W L start b : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hb : b≤1) (state : LowerFourNinePorts P U W L start)
    (phase : AncestorPhase A V start)
    (future : CanonicalNineFuture (nextColumns (nextColumns (nextColumns U L) L) L) L start b) :
    LowerCanonicalMatchedReturn A P U V W L start b := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨finish,base,after,inside,bounded,matched,uExit,run⟩ :=
    same_lower_head_ten_finite_matched_return P U W start hP hGrowP hPU hP0
      (by have room := state.1; omega) state.2.1
  have transport : ∀ d, start+d<finish →
      LowerFourNinePorts P U W L (start+d) ∧ AncestorPhase A V (start+d) ∧
      CanonicalNineFuture Q L (start+d) b := by
    intro d
    induction d with
    | zero =>
      intro _before
      simpa only [Nat.add_zero] using And.intro state (And.intro phase future)
    | succ d ih =>
      intro nextBefore
      obtain ⟨previousPorts,previousPhase,previousFuture⟩ := ih (by omega)
      let k := start+d
      have kDef : k=start+d := rfl
      change LowerFourNinePorts P U W L k at previousPorts
      change AncestorPhase A V k at previousPhase
      change CanonicalNineFuture Q L k b at previousFuture
      have nextInRun : k+1<finish := by omega
      obtain ⟨nextLower,nextNineAfter⟩ := run (k+1) (by omega) nextInRun
      have nextNine : U (k+1)=9 := nextNineAfter (by omega)
      have nextInside : k+1<W := Nat.lt_trans nextInRun inside
      have nextRoom : (k+1)+1<W := room_after_nonhead P W (k+1)
        hP nextInside hP0 (by have value := nextLower.1; omega)
      have rows := same_lower_four_nine_triple_transition U L k hU hT hR
        (by have room := previousPorts.1; omega) hcU hcT hcR previousPorts.2.2
      obtain ⟨_values,nextUl,nextTl,nextRl,_oldUh,_oldTh,_oldRh,
        _emitT,_emitR,_emitQ,profiles⟩ := rows
      obtain ⟨tNext,rNext,qNext,uhNext,thNext,rhNext⟩ := profiles (Or.inl nextNine)
      have nextPorts : LowerFourNinePorts P U W L (k+1) :=
        ⟨nextRoom,nextLower,Or.inr nextNine,tNext,rNext,qNext,
          nextUl,nextTl,nextRl,uhNext,thNext,rhNext⟩
      have nextPhase := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
        A P V k hA (by omega) hGrowA hAP previousPhase
      have nextFuture := future_after_canonical Q L k b hQ hB
        (by omega) hcQ hcB hcC hsmall hb previousFuture
      have nextCanonical := nextFuture.2.2.2.2.2.2.2.2.2 qNext
      have result : LowerFourNinePorts P U W L (k+1) ∧
          AncestorPhase A V (k+1) ∧ CanonicalNineFuture Q L (k+1) b :=
        ⟨nextPorts,nextPhase,nextCanonical⟩
      simpa only [k,Nat.add_assoc,Nat.succ_eq_add_one] using result
  have allRun : ∀ s, start≤s → s<finish →
      LowerFourNinePorts P U W L s ∧ AncestorPhase A V s ∧
      CanonicalNineFuture Q L s b := by
    intro s lower upper
    have index : start+(s-start)=s := by omega
    have result := transport (s-start) (by simpa only [index] using upper)
    simpa only [index] using result
  let last := finish-1
  have lastEq : last+1=finish := by omega
  have lastLower : start≤last := by omega
  have lastUpper : last<finish := by omega
  obtain ⟨lastPorts,lastPhase,lastFuture⟩ := allRun last lastLower lastUpper
  have lowerStep := P196.Research.ActualAncestorPhaseClosure.same_lower_ancestor_phase_step
    P U W last hP (by omega) hGrowP hPU lastPorts.2.1
  have pBack : carry P (W-finish)=0 := by
    simpa only [lastEq] using lowerStep.1
  have pValue : P finish=base := by
    have value := matched.1
    rw [pBack] at value
    simpa only [Nat.mul_zero,Nat.add_zero] using value
  have pLow : carry P (finish+1)=0 := by
    calc
      carry P (finish+1) = carry P (W-finish) := matched.2
      _ = 0 := pBack
  have finishRoom : finish+1<W := room_after_nonhead P W finish
    hP inside hP0 (by omega)
  have finishV : finish<V := by omega
  have finalRows : ZeroNineNextRows U L finish := by
    have rows := same_lower_four_nine_triple_transition U L last hU hT hR
      (by omega) hcU hcT hcR lastPorts.2.2
    simpa only [lastEq] using rows
  have exitValues : U finish=14 ∨ U finish=17 ∨ U finish=18 := by
    rcases finalRows.1 with nine | remaining
    · omega
    · exact remaining
  have baseValues : base=4 ∨ base=7 ∨ base=8 := by
    rcases exitValues with fourteen | seventeen | eighteen <;> omega
  have finalPhase : AncestorPhase A V finish := by
    have next := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
      A P V last hA (by omega) hGrowA hAP lastPhase
    simpa only [lastEq] using next
  have finalFuture : UpperMatchedExitFuture Q L finish b := by
    have next := future_after_canonical Q L last b hQ hB
      (by omega) hcQ hcB hcC hsmall hb lastFuture
    simpa only [lastEq] using next
  exact ⟨finish,base,⟨after,inside,bounded,matched,uExit,run⟩,finishRoom,finishV,
    baseValues,pValue,pLow,pBack,exitValues,finalRows,finalPhase,finalFuture,allRun⟩


def UpperNoSixMatchedPorts (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k+1<W ∧
  ∃ base, (base=5 ∨ base=8 ∨ base=9) ∧ Matched P W k base ∧
    P k=base+9 ∧ carry P (k+1)=1 ∧ carry P (W-k)=1 ∧ U k+1=base ∧
    (U k=4 ∨ U k=7 ∨ U k=8) ∧
    carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    UpperLow100NextRows U L k

def UpperResolvedRows (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ((∃ base, (base=8 ∨ base=9) ∧ Matched P W k base ∧ P k=base+9 ∧
      carry P (k+1)=1 ∧ carry P (W-k)=1 ∧ U k+1=base) ∧
    (U k=7 ∨ U k=8) ∧
    carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    UpperLow100NextRows U L k) ∨
  ((∃ base, (base=2 ∨ base=3 ∨ base=4) ∧ Matched P W k base ∧ U k=5+base) ∧
    carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
    carry (nextColumns (nextColumns U L) L) k=0 ∧
    carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
    UpperFourLowZeroRows U L k) ∨
  ((∃ base, (base=7 ∨ base=8) ∧ Matched P W k base ∧ P k=base ∧
      carry P (k+1)=0 ∧ carry P (W-k)=0 ∧ U k=base+10) ∧
    (U k=17 ∨ U k=18) ∧ ZeroNineNextRows U L k)

def UpperResolvedExit (A P U : Nat → Nat) (V W L start b : Nat) : Prop :=
  ∃ resolved, start≤resolved ∧ resolved+1<W ∧ resolved<V ∧
    AncestorPhase A V resolved ∧
    UpperMatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L)
      L resolved b ∧ UpperResolvedRows P U W L resolved


theorem same_upper_no_six_finite_resolved_exit
    (A P U : Nat → Nat) (V W L start b : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hb : b≤1) (state : UpperNoSixMatchedPorts P U W L start)
    (phase : AncestorPhase A V start)
    (future : UpperMatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L) L start b) :
    UpperResolvedExit A P U V W L start b := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  have descend : ∀ fuel k, W-k=fuel →
      UpperNoSixMatchedPorts P U W L k → AncestorPhase A V k →
      UpperMatchedExitFuture Q L k b → UpperResolvedExit A P U V W L k b := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro k measured current currentPhase currentFuture
      obtain ⟨room,base,bases,matched,pValue,pLow,pBack,emitted,values,
        ul,tl,rl,uh,th,rh,rows⟩ := current
      by_cases four : U k=4
      · have baseFive : base=5 := by omega
        have matchedFive : Matched P W k 5 := by simpa only [baseFive] using matched
        have arrival := same_upper_four_low_zero_successor P U W L k
          hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR room matchedFive rows four
          ⟨ul,tl,rl⟩
        obtain ⟨nextRoom,nextUl,nextTl,nextRl,nextUh,nextTh,nextRh,nextRows,
          nextOutcome,lowerPorts⟩ := arrival
        have qNine := (upper_return_rows_four U L k rows four).2.2.1
        have currentCanonical := currentFuture.2.2.2.2.2.2.2.2.2 qNine
        have nextFuture := future_after_canonical Q L k b hQ hB
          (by omega) hcQ hcB hcC hsmall hb currentCanonical
        have nextPhase := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
          A P V k hA (by omega) hGrowA hAP currentPhase
        by_cases nextFour : U (k+1)=4
        · have nextQ := (upper_four_rows_four U L (k+1) nextRows nextFour).2.2.1
          have nextCanonical := nextFuture.2.2.2.2.2.2.2.2.2 nextQ
          have lowerReturn := same_lower_four_nine_canonical_finite_return
            A P U V W L (k+1) b hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP
            hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hb
            (lowerPorts nextFour) nextPhase nextCanonical
          obtain ⟨lowerExit,lowerBase,retained,lowerRoom,lowerInside,lowerBases,
            lowerP,lowerPLow,lowerPBack,lowerValues,lowerRows,lowerPhase,
            lowerFuture,_lowerStates⟩ := lowerReturn
          obtain ⟨afterLower,_insideLower,_lowerBound,lowerMatched,lowerEmitted,
            _lowerRun⟩ := retained
          by_cases fourteen : U lowerExit=14
          · have lowerBaseFour : lowerBase=4 := by omega
            have matchedFour : Matched P W lowerExit 4 := by
              simpa only [lowerBaseFour] using lowerMatched
            obtain ⟨_upperFourteen,upperPorts⟩ := same_positive_fourteen_upper_entry
              P U W L lowerExit hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
              lowerRoom matchedFour lowerRows fourteen
            have upperRoom := upperPorts.1
            obtain ⟨_supports,_ul,_tl,_rl,_uh,_th,_rh,_et,_er,_eq,profiles⟩ :=
              lowerRows
            have lowerQ := (profiles (Or.inr fourteen)).2.2.1
            have lowerCanonical := lowerFuture.2.2.2.2.2.2.2.2.2 lowerQ
            have upperFuture := future_after_canonical Q L lowerExit b hQ hB
              (by omega) hcQ hcB hcC hsmall hb lowerCanonical
            have upperQ : Q (lowerExit+1)=9 := upperPorts.2.2.2.2.2.1
            have upperCanonical := upperFuture.2.2.2.2.2.2.2.2.2 upperQ
            have upperPhase := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
              A P V lowerExit hA (by omega) hGrowA hAP lowerPhase
            have upperReturn := same_upper_low100_finite_matched_return
              A P U V W L (lowerExit+1) b hA hP hU hT hR hQ hB hWV hLW hGrowA
              hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hb
              upperPorts upperPhase upperCanonical
            have upperNoSix := same_upper_low100_six_excluded_return
              A P U V W L (lowerExit+1) b hP hU hT hR hLW hGrowP hPU hcU hcT
              upperReturn
            obtain ⟨upperExit,upperBase,oldUpper,_notSix,upperBases,upperValues⟩ :=
              upperNoSix
            obtain ⟨upperAfter,upperNextRoom,_upperInside,_oldBases,upperMatched,
              upperP,upperPLow,upperPBack,upperEmitted,_oldValues,
              upperUl,upperTl,upperRl,upperUh,upperTh,upperRh,upperRows,
              upperAtPhase,upperAtFuture,_upperRun,_upperNines⟩ := oldUpper
            have upperState : UpperNoSixMatchedPorts P U W L upperExit :=
              ⟨upperNextRoom,upperBase,upperBases,upperMatched,upperP,upperPLow,
                upperPBack,upperEmitted,upperValues,upperUl,upperTl,upperRl,
                upperUh,upperTh,upperRh,upperRows⟩
            have smaller : W-upperExit<fuel := by omega
            obtain ⟨resolved,afterResolved,resolvedRoom,resolvedInside,resolvedPhase,
              resolvedFuture,resolvedRows⟩ :=
              ih (W-upperExit) smaller upperExit rfl upperState upperAtPhase upperAtFuture
            exact ⟨resolved,by omega,resolvedRoom,resolvedInside,resolvedPhase,
              resolvedFuture,resolvedRows⟩
          · have finalValues : U lowerExit=17 ∨ U lowerExit=18 := by omega
            have finalBases : lowerBase=7 ∨ lowerBase=8 := by omega
            exact ⟨lowerExit,by omega,lowerRoom,lowerInside,lowerPhase,lowerFuture,
              Or.inr (Or.inr ⟨⟨lowerBase,finalBases,lowerMatched,lowerP,lowerPLow,
                lowerPBack,lowerEmitted⟩,finalValues,lowerRows⟩)⟩
        · have positive : ∃ nextBase, (nextBase=2 ∨ nextBase=3 ∨ nextBase=4) ∧
              Matched P W (k+1) nextBase ∧ U (k+1)=5+nextBase := by
            rcases nextOutcome with ⟨_lower,value⟩ | nextMatched
            · exact False.elim (nextFour value)
            · exact nextMatched
          exact ⟨k+1,by omega,nextRoom,by omega,nextPhase,nextFuture,
            Or.inr (Or.inl ⟨positive,nextUl,nextTl,nextRl,nextUh,nextTh,nextRh,nextRows⟩)⟩
      · have remaining : U k=7 ∨ U k=8 := by omega
        have remainingBases : base=8 ∨ base=9 := by omega
        exact ⟨k,Nat.le_refl k,room,by omega,currentPhase,currentFuture,
          Or.inl ⟨⟨base,remainingBases,matched,pValue,pLow,pBack,emitted⟩,
            remaining,ul,tl,rl,uh,th,rh,rows⟩⟩
  exact descend (W-start) start rfl state phase future


def SameUpperLow100ResolvedReturn
    (A P U : Nat → Nat) (V W L start b : Nat) : Prop :=
  ∃ noSixFinish noSixBase, ((start<noSixFinish ∧ noSixFinish+1<W ∧ noSixFinish<V ∧
    (noSixBase=5 ∨ noSixBase=7 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    Matched P W noSixFinish noSixBase ∧ P noSixFinish=noSixBase+9 ∧
    carry P (noSixFinish+1)=1 ∧ carry P (W-noSixFinish)=1 ∧ U noSixFinish+1=noSixBase ∧
    (U noSixFinish=4 ∨ U noSixFinish=6 ∨ U noSixFinish=7 ∨ U noSixFinish=8) ∧
    carry U noSixFinish=1 ∧ carry (nextColumns U L) noSixFinish=0 ∧
    carry (nextColumns (nextColumns U L) L) noSixFinish=0 ∧
    carry U (L-noSixFinish)=0 ∧ carry (nextColumns U L) (L-noSixFinish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-noSixFinish)=1 ∧
    UpperLow100NextRows U L noSixFinish ∧ AncestorPhase A V noSixFinish ∧
    UpperMatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L) L noSixFinish b ∧
    (∀ s, start≤s → s<noSixFinish →
      UpperLow100Ports P U W L s ∧ AncestorPhase A V s ∧
      CanonicalNineFuture (nextColumns (nextColumns (nextColumns U L) L) L) L s b) ∧
    (∀ s, start<s → s<noSixFinish → U s=9)) ∧
    U noSixFinish≠6 ∧
    (noSixBase=5 ∨ noSixBase=8 ∨ noSixBase=9) ∧
    (U noSixFinish=4 ∨ U noSixFinish=7 ∨ U noSixFinish=8)) ∧
    UpperResolvedExit A P U V W L noSixFinish b


theorem same_upper_no_six_return_resolves
    (A P U : Nat → Nat) (V W L start b : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hReturn : SameUpperLow100NoSixReturn A P U V W L start b) :
    SameUpperLow100ResolvedReturn A P U V W L start b := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨finish,base,retained,notSix,bases,values⟩ := hReturn
  have data := retained
  obtain ⟨_after,room,_inside,_oldBases,matched,pValue,pLow,pBack,emitted,
    _oldValues,ul,tl,rl,uh,th,rh,rows,phase,future,_run,_nines⟩ := data
  have hb : b≤1 := by
    have bit := row_bit Q L (L-finish) hQ (Nat.sub_le _ _)
    have back := future.2.1
    change carry Q (L-finish)=b at back
    simpa only [back] using bit
  have state : UpperNoSixMatchedPorts P U W L finish :=
    ⟨room,base,bases,matched,pValue,pLow,pBack,emitted,values,ul,tl,rl,uh,th,rh,rows⟩
  have resolved := same_upper_no_six_finite_resolved_exit
    A P U V W L finish b hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU
    hP0 hcU hcT hcR hcQ hcB hcC hsmall hb state phase future
  exact ⟨finish,base,⟨retained,notSix,bases,values⟩,resolved⟩


def SameLowerFourteenResolvedReturn
    (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
∃ lowerFinish lowerBase, ((i+2<lowerFinish ∧ lowerFinish+1<W ∧ lowerFinish<V ∧
    (lowerBase=4 ∨ lowerBase=7 ∨ lowerBase=8) ∧
    Matched P W lowerFinish lowerBase ∧ P lowerFinish=lowerBase ∧
    carry P (lowerFinish+1)=0 ∧ carry P (W-lowerFinish)=0 ∧
    U lowerFinish=lowerBase+10 ∧
    (U lowerFinish=14 ∨ U lowerFinish=17 ∨ U lowerFinish=18) ∧
    ZeroNineNextRows U L lowerFinish ∧ AncestorPhase A V lowerFinish ∧
    MatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L)
      L (i+2) lowerFinish
      (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
    (i+1<lowerFinish ∧ lowerFinish<W ∧ lowerBase≤8 ∧
      Matched P W lowerFinish lowerBase ∧ U lowerFinish=lowerBase+10 ∧
      (∀ s, i+1≤s → s<lowerFinish →
        LowerMismatch P W s ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<lowerFinish →
      LowerNinePorts P U W L s ∧ AncestorPhase A V s ∧
      (i+2<s →
        CanonicalNineFuture
          (nextColumns (nextColumns (nextColumns U L) L) L) L s
          (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))))) ∧
    PositiveMatchedFutureFilter U L lowerFinish) ∧
    (U lowerFinish=14 →
      SameUpperLow100ResolvedReturn A P U V W L (lowerFinish+1)
        (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))

theorem same_lower_fourteen_resolved_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hReturn : SameLowerFourteenNoSixReturn A P U V W L i) :
    SameLowerFourteenResolvedReturn A P U V W L i := by
  obtain ⟨finish,base,retained,upper⟩ := hReturn
  refine ⟨finish,base,retained,?_⟩
  intro fourteen
  exact same_upper_no_six_return_resolves
    A P U V W L (finish+1)
    (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))
    hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall (upper fourteen)


theorem same_complete_phase_b_zero_fourteen_canonical_resolved_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : AncestorPhase A V i)
    (hBoundary : NineBoundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    ((((((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (∃ j, (((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)))) ∧
    (∃ j, ((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))))) ∧
    (∃ j, (((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1))))) ∧
    (∃ j, ((((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1))) ∧
          ((((((((U (exit+1)=0 → ZeroExitReflectedRows P U W L (exit+1)) ∧
          (∀ k, exit+1≤k → k<W → TransientReflectedCarryPorts P U W L k)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → ZeroSameAncestorFutureReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerPositiveMatchedReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerPositiveFutureFilteredReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerFourteenUpperReturn A P U V W L exit) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerFourteenNoSixReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerFourteenResolvedReturn A P U V W L exit))))) := by
  have previous := P196.Research.OneEightLow111FourteenSixExclusion.same_complete_phase_b_zero_fourteen_six_excluded
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture
  refine ⟨previous.1,?_⟩
  obtain ⟨j,prior,exits⟩ := previous.2
  refine ⟨j,prior,?_⟩
  intro phaseB firstFourteen secondFourteen
  obtain ⟨exit,data⟩ := exits phaseB firstFourteen secondFourteen
  refine ⟨exit,data.1,data.2,?_⟩
  intro zero nine
  have selected := data.2.2.2 zero nine
  exact same_lower_fourteen_resolved_return A P U V W L exit
    hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall selected


#print axioms same_upper_four_low_zero_successor
#print axioms same_lower_four_nine_canonical_finite_return
#print axioms same_upper_no_six_finite_resolved_exit
#print axioms same_upper_no_six_return_resolves
#print axioms same_lower_fourteen_resolved_return
#print axioms same_complete_phase_b_zero_fourteen_canonical_resolved_return
end P196.Research.OneEightLow111UpperFourCanonicalReturn
