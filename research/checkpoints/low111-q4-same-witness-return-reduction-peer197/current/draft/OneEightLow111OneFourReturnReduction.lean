import OneEightLow111OneFourOddReturn
import OneEightLow111UpperCanonicalFilter
import NormalSixteenSixRowsFutureCut

namespace P196.Research.OneEightLow111OneFourReturnReduction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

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

private theorem low100_high011_bounded_nine
    (u t r q a b c : Nat)
    (hu : u≤9) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : 0=(u+a)/10) (th : 1=(t+b)/10) (rh : 1=(r+c)/10)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=6 ∧ t=14 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=15+a ∧ r=10+2*a+b ∧ q=4*a+2*b+c) ∨
    (u=8 ∧ t=17+a ∧ r=14+2*a+b ∧ q=8+4*a+2*b+c) ∨
    (u=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) := by
  have backSmall : u+a<10 := by omega
  by_cases nine : u=9
  · have aZero : a=0 := by omega
    have tNine : t=9 := by
      simpa only [nine,aZero,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    have cOne : c=1 := by omega
    have qNine : q=9 := by
      simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨nine,tNine,rNine,qNine,aZero,bOne,cOne⟩)))
  · have uSmall : u+1<10 := by omega
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt backSmall] at et
    have tBound : t≤18 := by omega
    have tLower : 9≤t := by omega
    by_cases tNine : t=9
    · have bOne : b=1 := by omega
      have rNine : r=9 := by
        simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
      have cOne : c=1 := by omega
      have qNine : q=9 := by
        simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
      exact Or.inl ⟨by omega,tNine,rNine,qNine,by omega,bOne,cOne⟩
    · have tTen : 10≤t := by omega
      have tDiv : t/10=1 := by omega
      have tbDiv : (t+b)/10=1 := by omega
      have tMod := Nat.mod_add_div t 10
      have tbMod := Nat.mod_add_div (t+b) 10
      rw [tDiv] at tMod
      rw [tbDiv] at tbMod
      have rBalance : r+20=2*t+b := by omega
      have rBound : r≤17 := by omega
      have rLower : 9≤r := by omega
      have values : u=6 ∨ u=7 ∨ u=8 := by omega
      rcases values with uSix | uSeven | uEight
      · have aOne : a=1 := by omega
        have tFourteen : t=14 := by omega
        have bOne : b=1 := by omega
        have rNine : r=9 := by omega
        have cOne : c=1 := by omega
        have qNine : q=9 := by
          simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
        exact Or.inr (Or.inl ⟨uSix,tFourteen,rNine,qNine,aOne,bOne,cOne⟩)
      · have rTen : 10≤r := by omega
        have rDiv : r/10=1 := by omega
        have rcDiv : (r+c)/10=1 := by omega
        have rMod := Nat.mod_add_div r 10
        have rcMod := Nat.mod_add_div (r+c) 10
        rw [rDiv] at rMod
        rw [rcDiv] at rcMod
        exact Or.inr (Or.inr (Or.inl ⟨uSeven,by omega,by omega,by omega⟩))
      · have rTen : 10≤r := by omega
        have rDiv : r/10=1 := by omega
        have rcDiv : (r+c)/10=1 := by omega
        have rMod := Nat.mod_add_div r 10
        have rcMod := Nat.mod_add_div (r+c) 10
        rw [rDiv] at rMod
        rw [rcDiv] at rcMod
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨uEight,by omega,by omega,by omega⟩)))

private def Q4FutureCut (q : Nat → Nat) (L s : Nat) : Prop :=
  carry q (s+1)=0 ∧ carry (nextColumns q L) (s+1)=1 ∧
  (carry (nextColumns q L) ((L+1)-(s+1))=0 →
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(s+1))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (s+1)=0)

private theorem q4_future_cut_step
    (q : Nat → Nat) (L s : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (room : s+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (values : q s=4 ∨ q s=9) (nextNine : q (s+1)=9)
    (qBack : carry q (L-(s+1))=1) (cut : Q4FutureCut q L s)
    (fourPorts : q s=4 →
      carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(s+1))=1 ∧
      carry (nextColumns (nextColumns q L) (L+1)) (s+1)=0) :
    Q4FutureCut q L (s+1) ∧
    (q s=9 → carry (nextColumns (nextColumns q L) (L+1)) (s+2)=0) := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry q (s+1)=0 ∧ carry B (s+1)=1 ∧
    (carry B ((L+1)-(s+1))=0 →
      carry C ((L+1)-(s+1))=1 ∧ carry C (s+1)=0) at cut
  change q s=4 → carry C ((L+1)-(s+1))=1 ∧ carry C (s+1)=0 at fourPorts
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  let e := carry B ((L+1)-(s+2))
  let g := carry C ((L+1)-(s+2))
  have eBit : e≤1 := row_bit B (L+1) _ hB (Nat.sub_le _ _)
  have gBit : g≤1 := row_bit C (L+1) _ hC (Nat.sub_le _ _)
  have bValue : B (s+1)=9+(q s+1)%10 := by
    have step := row_grow q L s hq room hg
    simpa only [nextNine,cut.1,qBack,Nat.add_zero,Nat.reduceMod] using step
  have cValue : C (s+1)=(B (s+1)+1)%10+(B (s+1)+e)%10 := by
    have step := row_ng B (L+1) (s+1) hB (by omega) hB0
    change C (s+1)=(B (s+1)+carry B (s+1))%10+
      (B (s+1)+carry B ((L+1)-((s+1)+1)))%10 at step
    simpa only [Nat.add_assoc,Nat.reduceAdd,cut.2.1,e] using step
  have bHigh : carry B ((L+1)-(s+1))=(B (s+1)+e)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,e] using
      row_high B (L+1) (s+1) hB (by omega)
  have cHigh : carry C ((L+1)-(s+1))=(C (s+1)+g)/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,g] using
      row_high C (L+1) (s+1) hC (by omega)
  have bCases : B (s+1)=14 ∨ B (s+1)=9 := by
    rcases values with four | nine
    · exact Or.inl (by simpa only [four,Nat.reduceAdd,Nat.reduceMod] using bValue)
    · exact Or.inr (by simpa only [nine,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using bValue)
  have nextQLow : carry q (s+2)=0 := by
    have step := row_low q (s+1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,nextNine,cut.1,Nat.reduceDiv] using step
  have nextBLow : carry B (s+2)=1 := by
    have step := row_low B (s+1)
    rcases bCases with fourteen | nine
    · simpa only [Nat.add_assoc,Nat.reduceAdd,fourteen,cut.2.1,Nat.reduceDiv] using step
    · simpa only [Nat.add_assoc,Nat.reduceAdd,nine,cut.2.1,Nat.reduceDiv] using step
  have conditional : e=0 → g=1 ∧ carry C (s+2)=0 := by
    intro eZero
    have incoming : carry C ((L+1)-(s+1))=1 ∧ carry C (s+1)=0 := by
      rcases values with four | nine
      · exact fourPorts four
      · have bNine : B (s+1)=9 := by
          simpa only [nine,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using bValue
        have incomingB : carry B ((L+1)-(s+1))=0 := by
          simpa only [bNine,eZero,Nat.add_zero,Nat.reduceDiv] using bHigh
        exact cut.2.2 incomingB
    have cNine : C (s+1)=9 := by
      rcases bCases with fourteen | nine
      · simpa only [fourteen,eZero,Nat.reduceAdd,Nat.reduceMod] using cValue
      · simpa only [nine,eZero,Nat.reduceAdd,Nat.reduceMod] using cValue
    have gOne : g=1 := by
      rw [incoming.1,cNine] at cHigh
      omega
    have nextCLow : carry C (s+2)=0 := by
      have step := row_low C (s+1)
      simpa only [Nat.add_assoc,Nat.reduceAdd,cNine,incoming.2,Nat.reduceDiv] using step
    exact ⟨gOne,nextCLow⟩
  have nextCut : Q4FutureCut q L (s+1) := by
    change carry q ((s+1)+1)=0 ∧ carry B ((s+1)+1)=1 ∧
      (carry B ((L+1)-((s+1)+1))=0 →
        carry C ((L+1)-((s+1)+1))=1 ∧ carry C ((s+1)+1)=0)
    simpa only [Nat.add_assoc,Nat.reduceAdd,e,g] using
      (show carry q (s+2)=0 ∧ carry B (s+2)=1 ∧
        (e=0 → g=1 ∧ carry C (s+2)=0) from ⟨nextQLow,nextBLow,conditional⟩)
  refine ⟨nextCut,?_⟩
  intro nine
  have bNine : B (s+1)=9 := by
    simpa only [nine,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using bValue
  by_cases eZero : e=0
  · exact (conditional eZero).2
  · have eOne : e=1 := by omega
    have cZero : C (s+1)=0 := by
      simpa only [bNine,eOne,Nat.reduceAdd,Nat.reduceMod] using cValue
    have lowBit := row_bit C (L+1) (s+1) hC (by omega)
    have step := row_low C (s+1)
    simp only [Nat.add_assoc,Nat.reduceAdd,cZero,Nat.zero_add] at step
    omega

private theorem upper_high_trq_next_q_nine
    (P U : Nat → Nat) (W L s : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : s+1<W) (current : UpperHighTRQFrame P U W L s)
    (next : UpperHighTRQFrame P U W L (s+1)) :
    nextColumns (nextColumns (nextColumns U L) L) L (s+1)=9 := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨upper,uLow,tLow,rLow,tBack,rBack,_qBack⟩ := current
  have nextUpper := next.1
  have uNine : U (s+1)=9 := by
    have step := row_grow P W s hP room hGrowP
    rw [hPU (s+1) (by omega)] at step
    simpa only [upper.1,nextUpper.1,upper.2.1,nextUpper.2.2,
      Nat.reduceAdd,Nat.reduceMod] using step
  have uZero : carry U (L-(s+2))=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      same_head_ten_upper_reflected_zero P U W L (s+1)
        hP hU hLW hGrowP hPU hP0 room nextUpper
  have tNine : T (s+1)=9 := by
    have step := row_ng U L (s+1) hU (by omega) hcU
    simpa only [T,Nat.add_assoc,Nat.reduceAdd,uNine,uLow,uZero,
      Nat.reduceMod,Nat.zero_add] using step
  have bBit := row_bit T L (L-(s+2)) hT (Nat.sub_le _ _)
  have bOne : carry T (L-(s+2))=1 := by
    have step := row_high T L (s+1) hT (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,tBack,tNine] at step
    omega
  have rNine : R (s+1)=9 := by
    have step := row_ng T L (s+1) hT (by omega) hcT
    simpa only [R,Nat.add_assoc,Nat.reduceAdd,tNine,tLow,bOne,
      Nat.reduceMod,Nat.add_zero] using step
  have cBit := row_bit R L (L-(s+2)) hR (Nat.sub_le _ _)
  have cOne : carry R (L-(s+2))=1 := by
    have step := row_high R L (s+1) hR (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd,rBack,rNine] at step
    omega
  have step := row_ng R L (s+1) hR (by omega) hcR
  simpa only [Q,R,T,Nat.add_assoc,Nat.reduceAdd,rNine,rLow,cOne,
    Nat.reduceMod,Nat.add_zero] using step

private theorem immediate_four_future_q_nine
    (q e g : Nat) (qLower : 9≤q) (qUpper : q≤15)
    (eBit : e≤1) (gBit : g≤1)
    (highB : 1=(q%10+5+e)/10)
    (highC : 1=(((q%10+5+1)%10+(q%10+5+e)%10)+g)/10) :
    q=9 := by
  by_cases notNine : q=9
  · exact notNine
  · exfalso
    have qTen : 10≤q := by omega
    have bBound : q%10+5≤10 := by omega
    have bLower : 9≤q%10+5 := by omega
    have possibilities : q%10+5=9 ∨ q%10+5=10 := by omega
    rcases possibilities with nine | ten
    · have eOne : e=1 := by omega
      rw [nine,eOne] at highC
      omega
    · rw [ten] at highC
      omega

private theorem delayed_four_future_support
    (q e g h : Nat) (qLower : 9≤q) (qUpper : q≤15)
    (eBit : e≤1) (gBit : g≤1)
    (highB : h=(q%10+e)/10)
    (zeroPort : h=0 → 1=(((q%10+1)%10+(q%10+e)%10)+g)/10) :
    q=9 ∨ q=14 ∨ q=15 := by
  by_cases nine : q=9
  · exact Or.inl nine
  by_cases high : 14≤q
  · exact Or.inr (by omega)
  have rest : 10≤q ∧ q≤13 := by omega
  have hZero : h=0 := by omega
  have impossible := zeroPort hZero
  omega

private def Q4EndpointRows (U : Nat → Nat) (L n base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(n+1))
  let b := carry T (L-(n+1))
  let c := carry R (L-(n+1))
  (base=5 ∧ U n=4 ∧ T n=9 ∧ R n=9 ∧ Q n=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (base=9 ∧ U n=8 ∧ T n=17+a ∧ R n=14+2*a+b ∧
    Q n=8+4*a+2*b+c ∧ 10≤Q n ∧ Q n≤15)

private theorem q4_endpoint_rows
    (P U : Nat → Nat) (W L finish base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : finish+1<W) (bases : base=5 ∨ base=7 ∨ base=9)
    (matched : Matched P W (finish+1) base)
    (emission : U (finish+1)+1=base)
    (frame : UpperHighTRQFrame P U W L finish) :
    finish+2<W ∧ P (finish+1)=base+9 ∧
    carry P (finish+2)=1 ∧ carry P (W-(finish+1))=1 ∧
    Q4EndpointRows U L (finish+1) base := by
  let n := finish+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(n+1))
  let b := carry T (L-(n+1))
  let c := carry R (L-(n+1))
  let d := carry Q (L-(n+1))
  obtain ⟨upper,uLow,tLow,rLow,tBack,rBack,qBack⟩ := frame
  have baseBound : base≤9 := by omega
  have baseSmall : base<10 := by omega
  have uBound : U n≤8 := by omega
  have alphaBit := row_bit P W (W-n) hP (Nat.sub_le _ _)
  have emitP : U n=(P n+0)%10+(9+carry P (W-n))%10 := by
    have step := row_grow P W finish hP room hGrowP
    rw [hPU (finish+1) (by omega)] at step
    simpa only [n,upper.1,upper.2.1] using step
  have alphaOne : carry P (W-n)=1 := by
    by_cases one : carry P (W-n)=1
    · exact one
    · have zero : carry P (W-n)=0 := by omega
      have pBase : P n=base := by
        have balance := matched.1
        simpa only [n,zero,Nat.mul_zero,Nat.add_zero] using balance
      have wrong : U n=base+9 := by
        simpa only [pBase,zero,Nat.add_zero,Nat.mod_eq_of_lt baseSmall,Nat.reduceMod] using emitP
      omega
  have pValue : P n=base+9 := by
    have balance := matched.1
    simpa only [n,alphaOne,Nat.mul_one] using balance
  have pLow : carry P (n+1)=1 := by
    have balance := matched.2
    simpa only [n,alphaOne] using balance
  have nonhead : P n≠10 := by omega
  have nextRoom : n+1<W := room_after_nonhead P W n hP room hP0 nonhead
  have inside : n<L := by omega
  have aBit : a≤1 := row_bit U L _ hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L _ hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L _ hR (Nat.sub_le _ _)
  have dBit : d≤1 := row_bit Q L _ hQ (Nat.sub_le _ _)
  have uIncoming : carry U (L-n)=0 := by
    simpa only [n] using same_head_ten_upper_reflected_zero
      P U W L finish hP hU hLW hGrowP hPU hP0 (by omega) upper
  have uHigh : 0=(U n+a)/10 := by
    simpa only [uIncoming,a] using row_high U L n hU inside
  have tHigh : 1=(T n+b)/10 := by
    simpa only [n,tBack,b] using row_high T L n hT inside
  have rHigh : 1=(R n+c)/10 := by
    simpa only [n,rBack,c] using row_high R L n hR inside
  have qHigh : 1=(Q n+d)/10 := by
    simpa only [n,qBack,d] using row_high Q L n hQ inside
  have emitT : T n=(U n+1)%10+(U n+a)%10 := by
    simpa only [T,n,uLow,a] using row_ng U L n hU inside hcU
  have emitR : R n=T n%10+(T n+b)%10 := by
    simpa only [R,n,tLow,b,Nat.add_zero] using row_ng T L n hT inside hcT
  have emitQ : Q n=R n%10+(R n+c)%10 := by
    simpa only [Q,n,rLow,c,Nat.add_zero] using row_ng R L n hR inside hcR
  have rows := low100_high011_bounded_nine
    (U n) (T n) (R n) (Q n) a b c (by omega) aBit bBit cBit
    uHigh tHigh rHigh emitT emitR emitQ
  have reduced : Q4EndpointRows U L n base := by
    change (base=5 ∧ U n=4 ∧ T n=9 ∧ R n=9 ∧ Q n=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (base=9 ∧ U n=8 ∧ T n=17+a ∧ R n=14+2*a+b ∧
        Q n=8+4*a+2*b+c ∧ 10≤Q n ∧ Q n≤15)
    rcases rows with four | six | seven | eight | nine
    · obtain ⟨u4,t9,r9,q9,a0,b1,c1⟩ := four
      exact Or.inl ⟨by omega,u4,t9,r9,q9,a0,b1,c1⟩
    · obtain ⟨u6,t14,_r9,_q9,a1,b1,c1⟩ := six
      have baseSeven : base=7 := by omega
      have matchedSeven : Matched P W n 7 := by simpa only [n,baseSeven] using matched
      have pSixteen : P n=16 := by omega
      exact False.elim
        (P196.Research.OneEightLow111FourteenSixExclusion.same_six_matched_seven_high111_impossible
          P U W L n hP hU hT hR hLW hGrowP hPU nextRoom matchedSeven pSixteen
          u6 t14 uLow tLow a1 b1 c1 hcU hcT)
    · have u7 := seven.1
      omega
    · obtain ⟨u8,tValue,rValue,qValue⟩ := eight
      have baseNine : base=9 := by omega
      have qLower : 9≤Q n := by omega
      have qUpper : Q n≤15 := by omega
      have notNine : Q n≠9 := by
        intro q9
        have aZero : a=0 := by omega
        have bZero : b=0 := by omega
        have matchedNine : Matched P W n 9 := by simpa only [n,baseNine] using matched
        have lowAfter : carry U (n+1)=0 := by
          have step := row_low U n
          simpa only [u8,uLow,Nat.reduceAdd,Nat.reduceDiv] using step
        exact P196.Research.OneEightLow111UpperCanonicalFilter.same_matched_large_zero_low_two_high_zero_impossible
          P U W L n 9 hP hU hT hLW hGrowP hPU hcU nextRoom
          (by omega) (by omega) matchedNine lowAfter aZero bZero
      exact Or.inr ⟨baseNine,u8,tValue,rValue,qValue,by omega,qUpper⟩
    · have u9 := nine.1
      omega
  simpa only [n,Nat.add_assoc,Nat.reduceAdd] using
    (show n+1<W ∧ P n=base+9 ∧ carry P (n+1)=1 ∧ carry P (W-n)=1 ∧
      Q4EndpointRows U L n base from ⟨nextRoom,pValue,pLow,alphaOne,reduced⟩)

def Q4ReturnProfiles (P U : Nat → Nat) (W L k finish base : Nat) : Prop :=
  let n := finish+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  finish+2<W ∧ P n=base+9 ∧ carry P (finish+2)=1 ∧ carry P (W-n)=1 ∧
  carry U n=1 ∧ carry T n=0 ∧ carry R n=0 ∧
  carry Q n=0 ∧ carry Q (L-n)=1 ∧ carry B n=1 ∧ carry C n=0 ∧
  ((base=5 ∧ U n=4 ∧ T n=9 ∧ R n=9 ∧ Q n=9 ∧
    carry U (L-(n+1))=0 ∧ carry T (L-(n+1))=1 ∧
    carry R (L-(n+1))=1 ∧
    ((finish=k ∧ B n=14 ∧ C n=9+carry B ((L+1)-(n+1))) ∨
     (k<finish ∧ B n=9 ∧ C n=9 ∧
       carry B ((L+1)-(n+1))=0 ∧ carry C ((L+1)-(n+1))=1))) ∨
   (base=9 ∧ k<finish ∧ U n=8 ∧ T n=18 ∧ R n=17 ∧
    carry U (L-(n+1))=1 ∧ carry T (L-(n+1))=1 ∧
    carry B ((L+1)-n)=0 ∧ carry C ((L+1)-n)=1 ∧
    ((Q n=14 ∧ carry R (L-(n+1))=0 ∧ B n=4 ∧
        C n=9+carry B ((L+1)-(n+1))) ∨
     (Q n=15 ∧ carry R (L-(n+1))=1 ∧ B n=5 ∧
        C n=11+carry B ((L+1)-(n+1))))))

private theorem q4_refine_existing_witness
    (P U : Nat → Nat) (W L k finish base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (after : k≤finish) (room : finish+1<W)
    (bases : base=5 ∨ base=7 ∨ base=9)
    (matched : Matched P W (finish+1) base) (emission : U (finish+1)+1=base)
    (run : ∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s)
    (qFour : nextColumns (nextColumns (nextColumns U L) L) L k=4)
    (seedLowQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) (k+1)=0)
    (seedLowB : carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=1)
    (seedLowC : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0)
    (seedBackB : carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(k+1))=1)
    (seedBackC : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(k+1))=1) :
    Q4ReturnProfiles P U W L k finish base := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  let n := finish+1
  change Q k=4 at qFour
  change carry Q (k+1)=0 at seedLowQ
  change carry B (k+1)=1 at seedLowB
  change carry C (k+1)=0 at seedLowC
  change carry B ((L+1)-(k+1))=1 at seedBackB
  change carry C ((L+1)-(k+1))=1 at seedBackC
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hcB,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have seedCut : Q4FutureCut Q L k := by
    refine ⟨seedLowQ,seedLowB,?_⟩
    intro zero
    change carry B ((L+1)-(k+1))=0 at zero
    omega
  have propagation : ∀ offset, k+offset≤finish →
      (Q (k+offset)=4 ∨ Q (k+offset)=9) ∧
      (k<k+offset → Q (k+offset)=9) ∧ Q4FutureCut Q L (k+offset) ∧
      (Q (k+offset)=4 →
        carry C ((L+1)-((k+offset)+1))=1 ∧ carry C ((k+offset)+1)=0) := by
    intro offset
    induction offset with
    | zero =>
      intro _bound
      simp only [Nat.add_zero]
      exact ⟨Or.inl qFour,(by intro impossible; omega),seedCut,
        (by intro _four; exact ⟨seedBackC,seedLowC⟩)⟩
    | succ offset ih =>
      intro bound
      have previous := ih (by omega)
      have atCurrent := run (k+offset) (by omega) (by omega)
      have atNext := run ((k+offset)+1) (by omega) (by omega)
      have qNine : Q ((k+offset)+1)=9 :=
        upper_high_trq_next_q_nine P U W L (k+offset)
          hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR (by omega) atCurrent atNext
      have nextCut := q4_future_cut_step Q L (k+offset) hQ hB (by omega)
        hcQ hcB previous.1 qNine atCurrent.2.2.2.2.2.2
        previous.2.2.1 previous.2.2.2
      have nextData :
          (Q ((k+offset)+1)=4 ∨ Q ((k+offset)+1)=9) ∧
          (k<(k+offset)+1 → Q ((k+offset)+1)=9) ∧
          Q4FutureCut Q L ((k+offset)+1) ∧
          (Q ((k+offset)+1)=4 →
            carry C ((L+1)-(((k+offset)+1)+1))=1 ∧
            carry C (((k+offset)+1)+1)=0) :=
        ⟨Or.inr qNine,(by intro _; exact qNine),nextCut.1,(by intro four; omega)⟩
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using nextData
  have atFinish := propagation (finish-k) (by omega)
  have finishIndex : k+(finish-k)=finish := by omega
  rw [finishIndex] at atFinish
  have qAfter : k<finish → Q finish=9 := atFinish.2.1
  have cutFinish := atFinish.2.2.1
  change carry Q n=0 ∧ carry B n=1 ∧
    (carry B ((L+1)-n)=0 → carry C ((L+1)-n)=1 ∧ carry C n=0) at cutFinish
  have frameFinish := run finish after (by omega)
  obtain ⟨_upper,uLow,tLow,rLow,_tBack,_rBack,qIncoming⟩ := frameFinish
  have endpoint := q4_endpoint_rows P U W L finish base
    hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR room bases matched emission
    (run finish after (by omega))
  obtain ⟨nextRoom,pValue,pLow,pBack,rows⟩ := endpoint
  change Q4EndpointRows U L n base at rows
  let e := carry B ((L+1)-(n+1))
  let g := carry C ((L+1)-(n+1))
  have eBit : e≤1 := row_bit B (L+1) _ hB (Nat.sub_le _ _)
  have gBit : g≤1 := row_bit C (L+1) _ hC (Nat.sub_le _ _)
  have bValue : B n=Q n%10+(Q finish+1)%10 := by
    have step := row_grow Q L finish hQ (by omega) hcQ
    simpa only [n,cutFinish.1,qIncoming,Nat.add_zero] using step
  have cValue : C n=(B n+1)%10+(B n+e)%10 := by
    have step := row_ng B (L+1) n hB (by omega) hcB
    simpa only [C,cutFinish.2.1,e] using step
  have bHigh : carry B ((L+1)-n)=(B n+e)/10 := by
    simpa only [e] using row_high B (L+1) n hB (by omega)
  have cHigh : carry C ((L+1)-n)=(C n+g)/10 := by
    simpa only [g] using row_high C (L+1) n hC (by omega)
  change
    (base=5 ∧ U n=4 ∧ T n=9 ∧ R n=9 ∧ Q n=9 ∧
      carry U (L-(n+1))=0 ∧ carry T (L-(n+1))=1 ∧ carry R (L-(n+1))=1) ∨
    (base=9 ∧ U n=8 ∧ T n=17+carry U (L-(n+1)) ∧
      R n=14+2*carry U (L-(n+1))+carry T (L-(n+1)) ∧
      Q n=8+4*carry U (L-(n+1))+2*carry T (L-(n+1))+carry R (L-(n+1)) ∧
      10≤Q n ∧ Q n≤15) at rows
  have result : carry C n=0 ∧
      ((base=5 ∧ U n=4 ∧ T n=9 ∧ R n=9 ∧ Q n=9 ∧
        carry U (L-(n+1))=0 ∧ carry T (L-(n+1))=1 ∧ carry R (L-(n+1))=1 ∧
        ((finish=k ∧ B n=14 ∧ C n=9+e) ∨
         (k<finish ∧ B n=9 ∧ C n=9 ∧ e=0 ∧ g=1))) ∨
       (base=9 ∧ k<finish ∧ U n=8 ∧ T n=18 ∧ R n=17 ∧
        carry U (L-(n+1))=1 ∧ carry T (L-(n+1))=1 ∧
        carry B ((L+1)-n)=0 ∧ carry C ((L+1)-n)=1 ∧
        ((Q n=14 ∧ carry R (L-(n+1))=0 ∧ B n=4 ∧ C n=9+e) ∨
         (Q n=15 ∧ carry R (L-(n+1))=1 ∧ B n=5 ∧ C n=11+e)))) := by
    rcases rows with five | nine
    · obtain ⟨base5,u4,t9,r9,q9,a0,b1,c1⟩ := five
      by_cases immediate : finish=k
      · have qFinishFour : Q finish=4 := by simpa only [immediate] using qFour
        have bFourteen : B n=14 := by
          simpa only [q9,qFinishFour,Nat.reduceAdd,Nat.reduceMod] using bValue
        have cFormula : C n=9+e := by rw [bFourteen] at cValue; omega
        have lowC : carry C n=0 := by simpa only [n,immediate] using seedLowC
        exact ⟨lowC,Or.inl ⟨base5,u4,t9,r9,q9,a0,b1,c1,
          Or.inl ⟨immediate,bFourteen,cFormula⟩⟩⟩
      · have delayed : k<finish := by omega
        have qFinishNine := qAfter delayed
        have bNine : B n=9 := by
          simpa only [q9,qFinishNine,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using bValue
        have fiveField : P196.Research.NormalSixteenSixRowsFutureCut.Frame Q L n :=
          ⟨q9,cutFinish.1,qIncoming,bNine,cutFinish.2.1⟩
        have cuts := P196.Research.NormalSixteenSixRowsFutureCut.frame_future_cuts
          Q L n hQ hB (by omega) hcQ hcB hcC hsmall fiveField
        have eZero : e=0 := cuts.1
        have bIncomingZero : carry B ((L+1)-n)=0 := by
          simpa only [bNine,eZero,Nat.add_zero,Nat.reduceDiv] using bHigh
        have lowC : carry C n=0 := (cutFinish.2.2 bIncomingZero).2
        have cNine : C n=9 := cuts.2.1
        have gOne : g=1 := cuts.2.2.2.2 lowC
        exact ⟨lowC,Or.inl ⟨base5,u4,t9,r9,q9,a0,b1,c1,
          Or.inr ⟨delayed,bNine,cNine,eZero,gOne⟩⟩⟩
    · obtain ⟨base9,u8,tFormula,rFormula,qFormula,qLower,qUpper⟩ := nine
      have delayed : k<finish := by
        by_cases notDelayed : k<finish
        · exact notDelayed
        · exfalso
          have immediate : finish=k := by omega
          have qFinishFour : Q finish=4 := by simpa only [immediate] using qFour
          have bFormula : B n=Q n%10+5 := by
            simpa only [qFinishFour,Nat.reduceAdd,Nat.reduceMod] using bValue
          have highB : 1=(Q n%10+5+e)/10 := by
            have incoming : carry B ((L+1)-n)=1 := by
              simpa only [n,immediate] using seedBackB
            simpa only [incoming,bFormula] using bHigh
          have highC : 1=(((Q n%10+5+1)%10+(Q n%10+5+e)%10)+g)/10 := by
            have incoming : carry C ((L+1)-n)=1 := by
              simpa only [n,immediate] using seedBackC
            simpa only [incoming,cValue,bFormula] using cHigh
          have wrong := immediate_four_future_q_nine (Q n) e g (by omega) qUpper eBit gBit highB highC
          omega
      have qFinishNine := qAfter delayed
      have bFormula : B n=Q n%10 := by
        simpa only [qFinishNine,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using bValue
      have highB : carry B ((L+1)-n)=(Q n%10+e)/10 := by
        simpa only [bFormula] using bHigh
      have zeroPort : carry B ((L+1)-n)=0 →
          1=(((Q n%10+1)%10+(Q n%10+e)%10)+g)/10 := by
        intro zero
        have incoming := (cutFinish.2.2 zero).1
        simpa only [incoming,cValue,bFormula] using cHigh
      have support := delayed_four_future_support (Q n) e g (carry B ((L+1)-n))
        (by omega) qUpper eBit gBit highB zeroPort
      have qChoices : Q n=14 ∨ Q n=15 := by omega
      have aBit := row_bit U L (L-(n+1)) hU (Nat.sub_le _ _)
      have bBit := row_bit T L (L-(n+1)) hT (Nat.sub_le _ _)
      have cBit := row_bit R L (L-(n+1)) hR (Nat.sub_le _ _)
      have aOne : carry U (L-(n+1))=1 := by omega
      have bOne : carry T (L-(n+1))=1 := by omega
      have tEighteen : T n=18 := by omega
      have rSeventeen : R n=17 := by omega
      have bSmall : B n≤5 := by omega
      have bIncomingZero : carry B ((L+1)-n)=0 := by omega
      have cPorts := cutFinish.2.2 bIncomingZero
      refine ⟨cPorts.2,Or.inr ⟨base9,delayed,u8,tEighteen,rSeventeen,aOne,bOne,
        bIncomingZero,cPorts.1,?_⟩⟩
      rcases qChoices with fourteen | fifteen
      · have cZero : carry R (L-(n+1))=0 := by omega
        have bFour : B n=4 := by simpa only [fourteen,Nat.reduceMod] using bFormula
        have cFormula : C n=9+e := by rw [bFour] at cValue; omega
        exact Or.inl ⟨fourteen,cZero,bFour,cFormula⟩
      · have cOne : carry R (L-(n+1))=1 := by omega
        have bFive : B n=5 := by simpa only [fifteen,Nat.reduceMod] using bFormula
        have cFormula : C n=11+e := by rw [bFive] at cValue; omega
        exact Or.inr ⟨fifteen,cOne,bFive,cFormula⟩
  change Q4ReturnProfiles P U W L k finish base
  exact ⟨nextRoom,pValue,pLow,pBack,uLow,tLow,rLow,cutFinish.1,qIncoming,
    cutFinish.2.1,result.1,result.2⟩

def Q4RefinedFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s) ∧
    Q4ReturnProfiles P U W L k finish base

theorem same_low111_one_q_four_same_witness_reduction
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4RefinedFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_finite_odd_return
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run⟩ := previous qFour
  let k := i+2
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  change Q k=4 at qFour
  have hk : k<W := by omega
  have qNine : Q (i+1)=9 := by
    have rows := hExit.2.2.1.2.1
    rcases rows with ⟨u0,_⟩ | ⟨_u1,a0,_⟩ |
      ⟨_u1,_a1,_b0,_c0,_t4,_r9,q9⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
    · omega
    · omega
    · exact q9
    · omega
    · omega
  have support := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    Q L i hQ hB (by dsimp only [k] at hk; omega) hcQ hcB hcC hsmall
    hFuture.1 hFuture.2.1 hFuture.2.2.1 hFuture.2.2.2
  obtain ⟨_priorQLow,_priorQBack,bLow,cLow,_priorCases⟩ :=
    support.2.2.2.2.2 qNine
  have fourAt : Q ((i+1)+1)=4 := by
    simpa only [k,Nat.add_assoc,Nat.reduceAdd] using qFour
  have future := P196.Research.NineOneTwoFourFutureEntry.same_nine_one_two_four_future_entry
    Q L (i+1) hQ hB (by dsimp only [k] at hk; omega) hcQ hcB hcC hsmall
    qNine support.1
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cLow)
    (Or.inr (Or.inr fourAt))
  obtain ⟨_low,_back,_bValue,_cValue,futureCases,nextQLow,nextBLow,nextCLow⟩ := future
  have seedBacks : carry B ((L+1)-(k+1))=1 ∧ carry C ((L+1)-(k+1))=1 := by
    rcases futureCases with ⟨q1,_value⟩ | ⟨q2,_zero,_value⟩ |
      ⟨_q4,bOne,cOne,_value⟩
    · have one : Q k=1 := by simpa only [k,Nat.add_assoc,Nat.reduceAdd] using q1
      omega
    · have two : Q k=2 := by simpa only [k,Nat.add_assoc,Nat.reduceAdd] using q2
      omega
    · exact ⟨by simpa only [B,k,Nat.add_assoc,Nat.reduceAdd] using bOne,
        by simpa only [C,B,k,Nat.add_assoc,Nat.reduceAdd] using cOne⟩
  have refined := q4_refine_existing_witness P U W L k finish base
    hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall
    after room bases matched emission run qFour
    (by simpa only [k,Nat.add_assoc,Nat.reduceAdd] using nextQLow)
    (by simpa only [B,k,Nat.add_assoc,Nat.reduceAdd] using nextBLow)
    (by simpa only [C,B,k,Nat.add_assoc,Nat.reduceAdd] using nextCLow)
    seedBacks.1 seedBacks.2
  exact ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,refined⟩

theorem same_q4_delayed_five_future_frame
    (P U : Nat → Nat) (W L k finish base : Nat)
    (profiles : Q4ReturnProfiles P U W L k finish base)
    (delayed : k<finish) (five : base=5) :
    P196.Research.FutureNineFrame.Frame
      (nextColumns (nextColumns (nextColumns U L) L) L) L (finish+1) := by
  obtain ⟨_room,_pValue,_pLow,_pBack,_uLow,_tLow,_rLow,qLow,qBack,bLow,cLow,rows⟩ := profiles
  rcases rows with ⟨_base5,_u4,_t9,_r9,q9,_a0,_b1,_c1,split⟩ | nine
  · rcases split with ⟨immediate,_b14,_cFormula⟩ | ⟨_after,b9,_c9,_bZero,_cOne⟩
    · omega
    · exact ⟨q9,qLow,qBack,b9,bLow,cLow⟩
  · have baseNine := nine.1
    omega

theorem same_q4_five_existing_return_step
    (P U : Nat → Nat) (W L k finish base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (profiles : Q4ReturnProfiles P U W L k finish base) (five : base=5) :
    P196.Research.OneEightLow111UpperFourCanonicalReturn.UpperFourLowZeroArrival
      P U W L (finish+2) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=9 →
      P196.Research.FutureNineFrame.Frame
        (nextColumns (nextColumns (nextColumns U L) L) L) L (finish+2)) := by
  let n := finish+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  obtain ⟨room,pValue,pLow,pBack,uLow,tLow,rLow,qLow,qBack,bLow,cLow,rows⟩ := profiles
  rcases rows with ⟨_base5,u4,t9,r9,q9,a0,b1,c1,split⟩ | nine
  · have matched : Matched P W n 5 := by
      change P n=5+9*carry P (W-n) ∧ carry P (n+1)=carry P (W-n)
      exact ⟨by omega,by omega⟩
    have nextRows : P196.Research.OneEightLow111FourteenUpperReturn.UpperLow100NextRows U L n :=
      Or.inl ⟨u4,t9,r9,q9,a0,b1,c1⟩
    have arrival := P196.Research.OneEightLow111UpperFourCanonicalReturn.same_upper_four_low_zero_successor
      P U W L n hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR room matched
      nextRows u4 ⟨uLow,tLow,rLow⟩
    refine ⟨by simpa only [n,Nat.add_assoc,Nat.reduceAdd] using arrival,?_⟩
    intro nextNine
    change Q (n+1)=9 at nextNine
    have qAfter : carry Q (n+1)=0 := by
      simpa only [q9,qLow,Nat.reduceAdd,Nat.reduceDiv] using row_low Q n
    have qBit := row_bit Q L (L-(n+1)) hQ (Nat.sub_le _ _)
    have qBackAfter : carry Q (L-(n+1))=1 := by
      have step := row_high Q L n hQ (by omega)
      rw [qBack,q9] at step
      omega
    have bNext : B (n+1)=9 := by
      have step := row_grow Q L n hQ (by omega) hcQ
      simpa only [nextNine,qAfter,q9,qBackAfter,Nat.reduceAdd,Nat.reduceMod] using step
    have bCases : B n=14 ∨ B n=9 := by
      rcases split with ⟨_same,b14,_cFormula⟩ | ⟨_after,b9,_c9,_bCut,_cCut⟩
      · exact Or.inl b14
      · exact Or.inr b9
    have bAfter : carry B (n+1)=1 := by
      have step := row_low B n
      rcases bCases with fourteen | nine
      · simpa only [fourteen,bLow,Nat.reduceAdd,Nat.reduceDiv] using step
      · simpa only [nine,bLow,Nat.reduceAdd,Nat.reduceDiv] using step
    have nextFrame : P196.Research.NormalSixteenSixRowsFutureCut.Frame Q L (n+1) :=
      ⟨nextNine,qAfter,qBackAfter,bNext,bAfter⟩
    have cuts := P196.Research.NormalSixteenSixRowsFutureCut.frame_future_cuts
      Q L (n+1) hQ hB (by omega) hcQ hcB hcC hsmall nextFrame
    have bCurrentCut : carry B ((L+1)-(n+1))=0 := by
      have step := row_high B (L+1) (n+1) hB (by omega)
      simpa only [bNext,cuts.1,Nat.add_zero,Nat.reduceDiv] using step
    have cNine : C n=9 := by
      rcases split with ⟨_same,_b14,cFormula⟩ | ⟨_after,_b9,c9,_bCut,_cCut⟩
      · simpa only [bCurrentCut,Nat.add_zero] using cFormula
      · exact c9
    have cAfter : carry C (n+1)=0 := by
      simpa only [cNine,cLow,Nat.reduceAdd,Nat.reduceDiv] using row_low C n
    exact ⟨nextNine,qAfter,qBackAfter,bNext,bAfter,cAfter⟩
  · have wrong := nine.1
    omega


#check same_low111_one_q_four_same_witness_reduction
#print axioms same_low111_one_q_four_same_witness_reduction
#check same_q4_delayed_five_future_frame
#print axioms same_q4_delayed_five_future_frame
#check same_q4_five_existing_return_step
#print axioms same_q4_five_existing_return_step
end P196.Research.OneEightLow111OneFourReturnReduction
