import OneEightLow111OneFourReturnReduction

namespace P196.Research.OneEightLow111OneFourNineContinuation
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
open P196.Research.OneEightLow111OneFourReturnReduction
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

def HighExitBad (m n : Nat) : Prop :=
  (m = 14 ∧ (n = 3 ∨ n = 8 ∨ n = 12 ∨ n = 17)) ∨
  (m = 15 ∧ (n = 2 ∨ n = 7 ∨ n = 11 ∨ n = 16)) ∨
  (m = 16 ∧ (n = 1 ∨ n = 6 ∨ n = 10 ∨ n = 15))

private theorem bad_high_exit_to_B (m n a y : Nat)
    (hbad : HighExitBad m n) (ha : a ≤ 1)
    (hy : y = (n + 1) % 10 + (m + (n + a) / 10) % 10) :
    y = 8 ∨ y = 13 := by
  have aa : a = 0 ∨ a = 1 := by clear hbad hy; omega
  rcases hbad with ⟨rfl,hn⟩ | ⟨rfl,hn⟩ | ⟨rfl,hn⟩ <;>
    rcases hn with rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> subst y <;> simp

private theorem bad_B_zero_lower_contradiction (b x low y z d : Nat)
    (hb : b = 8 ∨ b = 13) (hx : x ≤ 1) (hlow : low ≤ 1) (hy : y ≤ 1)
    (hz : z = b % 10 + (b + x) % 10)
    (hd : d = (z + low) % 10 + (z + y) % 10) (hs : d ≤ 9) : False := by
  have xx : x = 0 ∨ x = 1 := by clear hb hlow hy hz hd hs; omega
  have ll : low = 0 ∨ low = 1 := by clear hb hx hy hz hd hs xx; omega
  have yy : y = 0 ∨ y = 1 := by clear hb hx hlow hz hd hs xx ll; omega
  rcases hb with rfl | rfl <;> rcases xx with rfl | rfl <;>
    rcases ll with rfl | rfl <;> rcases yy with rfl | rfl <;>
    subst z d <;> simp at hs

private theorem low011_high11_bounds
    (u t r a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (uh : 1 = (u + a) / 10) (th : 1 = (t + b) / 10)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10) :
    (u = 9 ∨ 14 ≤ u) ∧
    (0 = (r + c) / 10 → u ≤ 17) ∧
    (1 = (r + c) / 10 → 17 ≤ u) ∧
    (u = 9 ∨ u = 14 → a = 1 ∧ t = 9 ∧ b = 1 ∧ r = 0) := by
  have uLower : 9 ≤ u := by omega
  by_cases uNine : u = 9
  · have aOne : a = 1 := by omega
    have tNine : t = 9 := by
      simpa only [uNine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b = 1 := by omega
    have rZero : r = 0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    refine ⟨Or.inl uNine, ?_, ?_, ?_⟩
    · intro _rh
      omega
    · intro rh
      omega
    · intro _early
      exact ⟨aOne,tNine,bOne,rZero⟩
  · have uTen : 10 ≤ u := by omega
    have uDiv : u / 10 = 1 := by omega
    have uMod := Nat.mod_add_div u 10
    have uaMod := Nat.mod_add_div (u+a) 10
    rw [uDiv] at uMod
    rw [← uh] at uaMod
    have tBalance : t+20 = 2*u+a := by omega
    have tLower : 9 ≤ t := by omega
    have uFourteen : 14 ≤ u := by omega
    have tUpper : t ≤ 17 := by omega
    by_cases tNine : t = 9
    · have uFourteenExact : u = 14 := by omega
      have aOne : a = 1 := by omega
      have bOne : b = 1 := by omega
      have rZero : r = 0 := by
        simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
      refine ⟨Or.inr uFourteen, ?_, ?_, ?_⟩
      · intro _rh
        omega
      · intro rh
        omega
      · intro _early
        exact ⟨aOne,tNine,bOne,rZero⟩
    · have tTen : 10 ≤ t := by omega
      have tOneDiv : (t+1) / 10 = 1 := by omega
      have tOneMod := Nat.mod_add_div (t+1) 10
      have tbMod := Nat.mod_add_div (t+b) 10
      rw [tOneDiv] at tOneMod
      rw [← th] at tbMod
      have rBalance : r+20 = 2*t+1+b := by omega
      refine ⟨Or.inr uFourteen, ?_, ?_, ?_⟩
      · intro rh
        omega
      · intro rh
        omega
      · intro early
        rcases early with nine | fourteen
        · omega
        · omega

theorem high_endpoint_future_restrictions
    (q : Nat → Nat) (L n : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : n+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hCurrent : carry q n=0 ∧ nextColumns q L n=q n%10 ∧
      carry (nextColumns q L) n=1) :
    ¬ HighExitBad (q n) (q (n+1)) := by
  intro bad
  have mc : q n=14 ∨ q n=15 ∨ q n=16 := by
    rcases bad with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change (∀ j, j<L+1 → nextColumns C (L+1) j≤9) at hsmall
  change carry q n=0 ∧ B n=q n%10 ∧ carry B n=1 at hCurrent
  obtain ⟨qLow,bValue,bLow⟩ := hCurrent
  have qNextLow : carry q (n+1)=1 := by
    have step := row_low q n
    rcases mc with h | h | h
    · simpa only [h,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
    · simpa only [h,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
    · simpa only [h,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
  have bSmall : B n+1<10 := by
    rcases mc with h | h | h
    · rw [h] at bValue
      omega
    · rw [h] at bValue
      omega
    · rw [h] at bValue
      omega
  have bNextLow : carry B (n+1)=0 := by
    have step := row_low B n
    rw [bLow,Nat.div_eq_of_lt bSmall] at step
    exact step
  have qNextBack : carry q (L-(n+1))=
      (q (n+1)+carry q (L-(n+2)))/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using row_high q L (n+1) hq hi
  have bNext : B (n+1)=(q (n+1)+1)%10+
      (q n+(q (n+1)+carry q (L-(n+2)))/10)%10 := by
    have step := row_grow q L n hq hi hg
    simpa only [qNextLow,qNextBack] using step
  have badB := bad_high_exit_to_B (q n) (q (n+1))
    (carry q (L-(n+2))) (B (n+1)) bad
    (row_bit q L (L-(n+2)) hq (Nat.sub_le _ _)) bNext
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have cNext : C (n+1)=B (n+1)%10+
      (B (n+1)+carry B ((L+1)-(n+2)))%10 := by
    simpa only [C,Nat.add_assoc,Nat.reduceAdd,bNextLow,Nat.add_zero] using
      row_ng B (L+1) (n+1) hB (by omega) hB0
  have dNext : nextColumns C (L+1) (n+1)=
      (C (n+1)+carry C (n+1))%10+
      (C (n+1)+carry C ((L+1)-(n+2)))%10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      row_ng C (L+1) (n+1) hC (by omega) hC0
  exact bad_B_zero_lower_contradiction (B (n+1))
    (carry B ((L+1)-(n+2))) (carry C (n+1))
    (carry C ((L+1)-(n+2))) (C (n+1))
    (nextColumns C (L+1) (n+1)) badB
    (row_bit B (L+1) ((L+1)-(n+2)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) (n+1) hC (by omega))
    (row_bit C (L+1) ((L+1)-(n+2)) hC (Nat.sub_le _ _))
    cNext dNext (hsmall (n+1) (by omega))

def Q4NineNextPorts (P U : Nat → Nat) (W L finish : Nat) : Prop :=
  let n := finish+1
  let m := n+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  ∃ nextBase, nextBase≤9 ∧ Matched P W m nextBase ∧ m+1<W ∧
    U m=9+nextBase ∧
    carry U m=0 ∧ carry T m=1 ∧ carry R m=1 ∧
    carry Q m=1 ∧ carry B m=0 ∧
    T m=U m%10+(U m+carry U (L-(m+1)))%10 ∧
    R m=(T m+1)%10+(T m+carry T (L-(m+1)))%10 ∧
    Q m=(R m+1)%10+(R m+carry R (L-(m+1)))%10 ∧
    B m=(Q m+1)%10+(Q n+carry Q (L-m))%10 ∧
    carry Q (L-m)=(Q m+carry Q (L-(m+1)))/10 ∧
    ¬ HighExitBad (Q n) (Q m) ∧
    ((Q n=14 ∧ (U m=9 ∨ (14≤U m ∧ U m≤17)) ∧
      carry C m=carry B ((L+1)-m) ∧
      (U m=9 ∨ U m=14 →
        carry U (L-(m+1))=1 ∧ carry T (L-(m+1))=1 ∧
        T m=9 ∧ R m=0 ∧ Q m=1+carry R (L-(m+1)) ∧
        carry B ((L+1)-m)=0)) ∨
     (Q n=15 ∧ 17≤U m ∧ U m≤18 ∧ carry C m=1))

def Q4NineContinuedFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s) ∧
    Q4ReturnProfiles P U W L k finish base ∧
    (base=9 → Q4NineNextPorts P U W L finish)

theorem same_q4_nine_existing_next_ports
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
    (profiles : Q4ReturnProfiles P U W L k finish base) (nine : base=9) :
    Q4NineNextPorts P U W L finish := by
  let n := finish+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  obtain ⟨room,pValue,pLow,pBack,uLow,tLow,rLow,qLow,_qBack,bLow,cLow,rows⟩ := profiles
  rcases rows with fiveRows | nineRows
  · have five := fiveRows.1
    omega
  · obtain ⟨_baseNine,_delayed,uEight,tEighteen,rSeventeen,uHigh,tHigh,_bBack,_cBack,split⟩ := nineRows
    have hUBound : U (n+1)≤18 := hU.2.2.1 (n+1) (by omega)
    have uNextLow : carry U (n+1)=0 := by
      simpa only [uEight,uLow,Nat.reduceAdd,Nat.reduceDiv] using row_low U n
    have tNextLow : carry T (n+1)=1 := by
      simpa only [tEighteen,tLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T n
    have rNextLow : carry R (n+1)=1 := by
      simpa only [rSeventeen,rLow,Nat.reduceAdd,Nat.reduceDiv] using row_low R n
    have qCases : Q n=14 ∨ Q n=15 := by
      rcases split with ⟨fourteen,_⟩ | ⟨fifteen,_⟩
      · exact Or.inl fourteen
      · exact Or.inr fifteen
    have bValue : B n=Q n%10 := by
      rcases split with ⟨fourteen,_r0,b4,_c⟩ | ⟨fifteen,_r1,b5,_c⟩
      · simpa only [fourteen,Nat.reduceMod] using b4
      · simpa only [fifteen,Nat.reduceMod] using b5
    have qNextLow : carry Q (n+1)=1 := by
      have step := row_low Q n
      rcases qCases with fourteen | fifteen
      · simpa only [fourteen,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
      · simpa only [fifteen,qLow,Nat.reduceAdd,Nat.reduceDiv] using step
    have bNextLow : carry B (n+1)=0 := by
      have step := row_low B n
      rcases split with ⟨_q,_r,b4,_c⟩ | ⟨_q,_r,b5,_c⟩
      · simpa only [b4,bLow,Nat.reduceAdd,Nat.reduceDiv] using step
      · simpa only [b5,bLow,Nat.reduceAdd,Nat.reduceDiv] using step
    have aBit := row_bit U L (L-(n+2)) hU (Nat.sub_le _ _)
    have bBit := row_bit T L (L-(n+2)) hT (Nat.sub_le _ _)
    have cBit := row_bit R L (L-(n+2)) hR (Nat.sub_le _ _)
    have eBit := row_bit B (L+1) ((L+1)-(n+1)) hB (Nat.sub_le _ _)
    have uNextHigh : 1=(U (n+1)+carry U (L-(n+2)))/10 := by
      have step := row_high U L (n+1) hU (by omega)
      simpa only [Nat.add_assoc,Nat.reduceAdd,uHigh] using step
    have tNextHigh : 1=(T (n+1)+carry T (L-(n+2)))/10 := by
      have step := row_high T L (n+1) hT (by omega)
      simpa only [Nat.add_assoc,Nat.reduceAdd,tHigh] using step
    have tEmit : T (n+1)=U (n+1)%10+
        (U (n+1)+carry U (L-(n+2)))%10 := by
      simpa only [T,Nat.add_assoc,Nat.reduceAdd,uNextLow,Nat.add_zero] using
        row_ng U L (n+1) hU (by omega) hcU
    have rEmit : R (n+1)=(T (n+1)+1)%10+
        (T (n+1)+carry T (L-(n+2)))%10 := by
      simpa only [R,Nat.add_assoc,Nat.reduceAdd,tNextLow] using
        row_ng T L (n+1) hT (by omega) hcT
    have qEmit : Q (n+1)=(R (n+1)+1)%10+
        (R (n+1)+carry R (L-(n+2)))%10 := by
      simpa only [Q,Nat.add_assoc,Nat.reduceAdd,rNextLow] using
        row_ng R L (n+1) hR (by omega) hcR
    have bEmit : B (n+1)=(Q (n+1)+1)%10+
        (Q n+carry Q (L-(n+1)))%10 := by
      simpa only [B,qNextLow] using row_grow Q L n hQ (by omega) hcQ
    have qBackNext : carry Q (L-(n+1))=
        (Q (n+1)+carry Q (L-(n+2)))/10 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        row_high Q L (n+1) hQ (by omega)
    have bounds := low011_high11_bounds
      (U (n+1)) (T (n+1)) (R (n+1))
      (carry U (L-(n+2))) (carry T (L-(n+2))) (carry R (L-(n+2)))
      hUBound aBit bBit cBit uNextHigh tNextHigh tEmit rEmit
    have matched : Matched P W n 9 := by
      change P n=9+9*carry P (W-n) ∧ carry P (n+1)=carry P (W-n)
      exact ⟨by omega,by omega⟩
    have step := same_matched_ancestor_phase_step P U W n 9
      hP room hGrowP hPU (by decide) matched
    have nextMatched : ∃ nextBase, nextBase≤9 ∧ Matched P W (n+1) nextBase ∧
        U (n+1)=9+nextBase := by
      rcases step.2 with normal | lower | upper
      · exact normal
      · have emission := lower.2
        have lowerU := bounds.1
        rcases lowerU with nineU | largeU
        · omega
        · omega
      · have emission := upper.2
        omega
    obtain ⟨nextBase,baseBound,matchedNext,emissionNext⟩ := nextMatched
    have notHead : P (n+1)≠10 := by
      intro ten
      have balance := matchedNext.1
      have bit := row_bit P W (W-(n+1)) hP (Nat.sub_le _ _)
      have nextSupport := bounds.1
      rcases nextSupport with nineU | largeU
      · omega
      · omega
    have roomAfter : (n+1)+1<W :=
      room_after_nonhead P W (n+1) hP room hP0 notHead
    have noBad : ¬ HighExitBad (Q n) (Q (n+1)) :=
      high_endpoint_future_restrictions Q L n hQ hB (by omega)
        hcQ hcB hcC hsmall ⟨qLow,bValue,bLow⟩
    refine ⟨nextBase,baseBound,matchedNext,roomAfter,emissionNext,
      uNextLow,tNextLow,rNextLow,qNextLow,bNextLow,
      tEmit,rEmit,qEmit,bEmit,qBackNext,noBad,?_⟩
    rcases split with ⟨fourteen,rHighZero,_bFour,cFormula⟩ |
      ⟨fifteen,rHighOne,_bFive,cFormula⟩
    · have rNextHigh : 0=(R (n+1)+carry R (L-(n+2)))/10 := by
        simpa only [Nat.add_assoc,Nat.reduceAdd,rHighZero] using
          row_high R L (n+1) hR (by omega)
      have upperU := bounds.2.1 rNextHigh
      have supportU : U (n+1)=9 ∨ (14≤U (n+1) ∧ U (n+1)≤17) := by
        rcases bounds.1 with nineU | largeU
        · exact Or.inl nineU
        · exact Or.inr ⟨largeU,upperU⟩
      have cNextLow : carry C (n+1)=carry B ((L+1)-(n+1)) := by
        have step := row_low C n
        rw [cFormula,cLow,Nat.add_zero] at step
        omega
      refine Or.inl ⟨fourteen,supportU,cNextLow,?_⟩
      intro early
      obtain ⟨aOne,tNine,bOne,rZero⟩ := bounds.2.2.2 early
      have qShort : Q (n+1)=1+carry R (L-(n+2)) := by
        have small : carry R (L-(n+2))<10 := by omega
        simpa only [rZero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,
          Nat.mod_eq_of_lt small] using qEmit
      have qBit := row_bit Q L (L-(n+2)) hQ (Nat.sub_le _ _)
      have qBackZero : carry Q (L-(n+1))=0 := by omega
      have qSmall : Q (n+1)+1<10 := by omega
      have bShort : B (n+1)=Q (n+1)+5 := by
        simpa only [fourteen,qBackZero,Nat.add_zero,Nat.reduceMod,
          Nat.mod_eq_of_lt qSmall,Nat.add_assoc,Nat.reduceAdd] using bEmit
      have eAfter := row_bit B (L+1) ((L+1)-(n+2)) hB (Nat.sub_le _ _)
      have eStep := row_high B (L+1) (n+1) hB (by omega)
      have eZero : carry B ((L+1)-(n+1))=0 := by
        have normalized : carry B ((L+1)-(n+1))=
            (B (n+1)+carry B ((L+1)-(n+2)))/10 := by
          simpa only [Nat.add_assoc,Nat.reduceAdd] using eStep
        omega
      exact ⟨aOne,bOne,tNine,rZero,qShort,eZero⟩
    · have rNextHigh : 1=(R (n+1)+carry R (L-(n+2)))/10 := by
        simpa only [Nat.add_assoc,Nat.reduceAdd,rHighOne] using
          row_high R L (n+1) hR (by omega)
      have lowerU := bounds.2.2.1 rNextHigh
      have cNextLow : carry C (n+1)=1 := by
        have step := row_low C n
        rw [cFormula,cLow,Nat.add_zero] at step
        omega
      exact Or.inr ⟨fifteen,lowerU,hUBound,cNextLow⟩

theorem same_low111_one_q_four_nine_continuation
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
    ((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4RefinedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4NineContinuedFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_same_witness_reduction
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles⟩ :=
    previous.2 qFour
  refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,?_⟩
  intro nine
  exact same_q4_nine_existing_next_ports P U W L (i+2) finish base
    hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall profiles nine

#check high_endpoint_future_restrictions
#print axioms high_endpoint_future_restrictions
#check same_q4_nine_existing_next_ports
#print axioms same_q4_nine_existing_next_ports
#check same_low111_one_q_four_nine_continuation
#print axioms same_low111_one_q_four_nine_continuation
end P196.Research.OneEightLow111OneFourNineContinuation
