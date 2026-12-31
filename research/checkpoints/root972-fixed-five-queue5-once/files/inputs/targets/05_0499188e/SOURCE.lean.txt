import Lean
import P196.Direct196Overflow.COneAOneG42ThreeGrandparents
import P196.Direct196Overflow.COneAOneG42LowKBound

/-!
SOURCE_ONLY_UNCOMPILED.
Extend the SAME supplied G42/H/J history by one actual predecessor K.
Retain the whole old conclusion and all new canonical/width/map witnesses.
The two low K heads use the actual low-K cap; the middle head is retained.
This is a correlated finite-cell restriction, not a strict return.
-/
namespace Direct196Overflow.COneAOneG42KStepHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42ThreeGrandparents
open Direct196Overflow.COneAOneG42LowKBound
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42KStepLow[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG42LowKBound
  let space := `Direct196Overflow.COneAOneG42LowKBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def KStepState (K : Nat) (qK qJ : Nat → Nat) : Prop :=
  carry qK K=0 ∧ carry qK 6=0 ∧ carry qK (K-7)=1 ∧
  ((qK 6=8 ∧ qK 7=9 ∧ carry qK 7=0 ∧ carry qK (K-8)=1 ∧
    carry qK 8=0 ∧ carry qK (K-9)=1 ∧ carry qK 9=1 ∧
    ((qK 8=10 ∧ qJ 8=1) ∨ (qK 8=12 ∧ qJ 8=5))) ∨
   (qK 6=18 ∧ qK 7=14 ∧ carry qK 7=1 ∧ carry qK (K-8)=0 ∧
    carry qK 8=1 ∧ carry qK (K-9)=0 ∧ carry qK 9=0 ∧
    ((qK 8=0 ∧ qJ 8=1) ∨ (qK 8=2 ∧ qJ 8=5))))

set_option maxHeartbeats 0 in
private theorem raw_J_checked :
    fastPrefixPredecessors [14,2,8,9,4,3,17]=[[7,1,4,4,12,1,8]] ∧
    fastPrefixPredecessors [14,2,8,18,4,3,17]=[[7,1,4,9,2,1,18]] ∧
    fastPrefixPredecessors [14,11,17,18,13,3,17]=[[7,5,18,18,16,1,8]] := by
  decide +kernel

private theorem flat_nine_high
    (x b : Nat) (bounded : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : 9=(x+1)%10+(x+b)%10) :
    x=14 ∧ b=0 := by
  by_cases nine : x=9
  · rw [nine] at reverse emitted
    omega
  · have large : 10≤x := by omega
    exact ⟨by omega,by omega⟩

private theorem flat_next_low
    (x b out : Nat) (bounded : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : out=x%10+(x+b)%10)
    (alternatives : out=1 ∨ out=5) :
    ((x=10 ∧ out=1) ∨ (x=12 ∧ out=5)) ∧ b=1 := by
  have notNine : x≠9 := by
    intro nine
    rw [nine] at reverse emitted
    rcases alternatives with one | five <;> omega
  have large : 10≤x := by omega
  have bitOne : b=1 := by
    rcases alternatives with one | five <;> omega
  refine ⟨?_,bitOne⟩
  rcases alternatives with one | five
  · exact Or.inl ⟨by omega,one⟩
  · exact Or.inr ⟨by omega,five⟩

private theorem flat_next_high
    (x b out : Nat) (bounded : x≤18) (bit : b≤1)
    (reverse : 0=(x+b)/10)
    (emitted : out=(x+1)%10+(x+b)%10)
    (alternatives : out=1 ∨ out=5) :
    ((x=0 ∧ out=1) ∨ (x=2 ∧ out=5)) ∧ b=0 := by
  have notNine : x≠9 := by
    intro nine
    rw [nine] at reverse emitted
    rcases alternatives with one | five <;> omega
  have small : x≤8 := by omega
  have bitZero : b=0 := by
    rcases alternatives with one | five <;> omega
  refine ⟨?_,bitZero⟩
  rcases alternatives with one | five
  · exact Or.inl ⟨by omega,one⟩
  · exact Or.inr ⟨by omega,five⟩

private theorem flat_pair_step
    (K : Nat) (qK qJ : Nat → Nat) (room : 9≤K)
    (adK : Admissible K qK) (zeroK : carry qK K=0)
    (mapK : ∀ i,i<K → nextColumns qK K i=qJ i)
    (sixCases : qK 6=8 ∨ qK 6=18) (low6 : carry qK 6=0)
    (j6 : qJ 6=17) (j7 : qJ 7=9) (j8 : qJ 8=1 ∨ qJ 8=5)
    (lowBound : qK 6=8 → qK 7≤3 ∨ qK 7=9) :
    KStepState K qK qJ := by
  have bit7 := carry_bounded qK K adK.2.2.1 (K-7) (by omega)
  have bit8 := carry_bounded qK K adK.2.2.1 (K-8) (by omega)
  have bit9 := carry_bounded qK K adK.2.2.1 (K-9) (by omega)
  have emitted6 := folded_emission_no_overflow qK K 6
    (by omega) adK.2.2.2.1 zeroK
  rw [mapK 6 (by omega),j6,low6,show K-1-6=K-7 by omega] at emitted6
  simp only [Nat.add_zero] at emitted6
  have far7 : carry qK (K-7)=1 := by
    rcases sixCases with eight | eighteen
    · rw [eight] at emitted6
      omega
    · rw [eighteen] at emitted6
      omega
  have ordinary6 := (folded_carry_transition qK K 6
    (by omega) adK.2.2.2.1).1
  rw [low6] at ordinary6
  simp only [Nat.add_zero] at ordinary6
  have ordinary7 := (folded_carry_transition qK K 7
    (by omega) adK.2.2.2.1).1
  have ordinary8 := (folded_carry_transition qK K 8
    (by omega) adK.2.2.2.1).1
  have reverse7 := (folded_carry_transition qK K 7
    (by omega) adK.2.2.2.1).2
  rw [far7,show K-1-7=K-8 by omega] at reverse7
  have reverse8 := (folded_carry_transition qK K 8
    (by omega) adK.2.2.2.1).2
  rw [show K-1-8=K-9 by omega] at reverse8
  have emitted7 := folded_emission_no_overflow qK K 7
    (by omega) adK.2.2.2.1 zeroK
  rw [mapK 7 (by omega),j7,show K-1-7=K-8 by omega] at emitted7
  have emitted8 := folded_emission_no_overflow qK K 8
    (by omega) adK.2.2.2.1 zeroK
  rw [mapK 8 (by omega),show K-1-8=K-9 by omega] at emitted8
  refine ⟨zeroK,low6,far7,?_⟩
  rcases sixCases with eight | eighteen
  · have low7 : carry qK 7=0 := by
      rw [eight] at ordinary6
      omega
    have bounded7 := lowBound eight
    have seven : qK 7=9 := by
      rcases bounded7 with small | nine
      · omega
      · exact nine
    have far8 : carry qK (K-8)=1 := by
      rw [seven] at reverse7
      omega
    have low8 : carry qK 8=0 := by
      rw [seven,low7] at ordinary7
      omega
    rw [far8] at reverse8
    rw [low8] at emitted8
    simp only [Nat.add_zero] at emitted8
    obtain ⟨nextCases,far9⟩ := flat_next_low (qK 8) (carry qK (K-9)) (qJ 8)
      (adK.2.2.1 8 (by omega)) bit9 reverse8 emitted8 j8
    have low9 : carry qK 9=1 := by
      rw [low8] at ordinary8
      rcases nextCases with ⟨ten,_⟩ | ⟨twelve,_⟩
      · rw [ten] at ordinary8
        omega
      · rw [twelve] at ordinary8
        omega
    exact Or.inl ⟨eight,seven,low7,far8,low8,far9,low9,nextCases⟩
  · have low7 : carry qK 7=1 := by
      rw [eighteen] at ordinary6
      omega
    rw [low7] at emitted7
    obtain ⟨seven,far8⟩ := flat_nine_high (qK 7) (carry qK (K-8))
      (adK.2.2.1 7 (by omega)) bit8 reverse7 emitted7
    have low8 : carry qK 8=1 := by
      rw [seven,low7] at ordinary7
      omega
    rw [far8] at reverse8
    rw [low8] at emitted8
    obtain ⟨nextCases,far9⟩ := flat_next_high (qK 8) (carry qK (K-9)) (qJ 8)
      (adK.2.2.1 8 (by omega)) bit9 reverse8 emitted8 j8
    have low9 : carry qK 9=0 := by
      rw [low8] at ordinary8
      rcases nextCases with ⟨zero,_⟩ | ⟨two,_⟩
      · rw [zero] at ordinary8
        omega
      · rw [two] at ordinary8
        omega
    exact Or.inr ⟨eighteen,seven,low7,far8,low8,far9,low9,nextCases⟩

theorem actual_g42_k_step
    (t n H J : Nat) (d h j : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (g7 : columnSum d n 7=16)
    (g8 : columnSum d n 8=2 ∨ columnSum d n 8=11) :
    ((13≤n ∧ 19≤t ∧
    wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] ∧
    carry (columnSum h H) H=0 ∧ H=n ∧
    carry (columnSum j J) J=1 ∧ J+1=H ∧
    columnSum j J 0=14 ∧ columnSum j J 6=17 ∧
    columnSum j J 7=9 ∧ columnSum h H 7=7 ∧
    carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
    carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
    carry (columnSum j J) 7=1 ∧ carry (columnSum j J) (J-7)=0 ∧
    carry (columnSum j J) 8=1 ∧ carry (columnSum j J) (J-8)=0 ∧
    ((columnSum j J 8=1 ∧ columnSum h H 8=11 ∧
      columnSum d n 8=2 ∧ carry (columnSum h H) (H-9)=0) ∨
     (columnSum j J 8=5 ∧ columnSum h H 8=15 ∧
      columnSum d n 8=11 ∧ carry (columnSum h H) (H-9)=1)) ∧
    carry (columnSum j J) 9=0 ∧ carry (columnSum h H) 9=1) ∧
    19≤n ∧ 31≤t ∧
    wordPrefix (columnSum j J) 7 ∈ ThreeJHeads) ∧
    ∃ k K, Canonical (orbit 196 (t-3)) k K ∧
      nextWidth (columnSum k K) K=J ∧
      (∀ i,i<J → nextColumns (columnSum k K) K i=columnSum j J i) ∧
      K=J ∧
      ((wordPrefix (columnSum j J) 7=[14,2,8,9,4,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,1,4,4,12,1,8]) ∨
       (wordPrefix (columnSum j J) 7=[14,2,8,18,4,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,1,4,9,2,1,18]) ∨
       (wordPrefix (columnSum j J) 7=[14,11,17,18,13,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,5,18,18,16,1,8])) ∧
      KStepState K (columnSum k K) (columnSum j J) := by
  have retained := actual_g42_three_grandparents
    t n H J d h j canG canH canJ headG nextH nextJ mapH mapJ g7 g8
  have room := retained.2.1
  have clock := retained.2.2.1
  have headMember := retained.2.2.2
  have original := retained.1
  rcases original with
    ⟨_room,_clock,_headH,_zeroH,exactH,_oneJ,exactJ,_j0,j6,j7,remaining⟩
  rcases remaining with
    ⟨_h7,_low7H,_far7H,_low8H,_far8H,_low7J,_far7J,_low8J,_far8J,
      triples,_low9J,_low9H⟩
  have j8Cases : columnSum j J 8=1 ∨ columnSum j J 8=5 := by
    rcases triples with ⟨one,_,_,_⟩ | ⟨five,_,_,_⟩
    · exact Or.inl one
    · exact Or.inr five
  obtain ⟨k,K,canK,nextK,mapK,upperK,memberK⟩ :=
    reuseG42KStepLow[previous_raw] (t-2) J j (by omega) (by omega) canJ
  rw [show t-2-1=t-3 by omega] at canK
  have pairs : ((wordPrefix (columnSum j J) 7=[14,2,8,9,4,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,1,4,4,12,1,8]) ∨
       (wordPrefix (columnSum j J) 7=[14,2,8,18,4,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,1,4,9,2,1,18]) ∨
       (wordPrefix (columnSum j J) 7=[14,11,17,18,13,3,17] ∧
        wordPrefix (columnSum k K) 7=[7,5,18,18,16,1,8])) := by
    have alternatives := headMember
    simp only [ThreeJHeads,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at alternatives
    rcases alternatives with first | middle | last
    · have selected := memberK
      rw [first,raw_J_checked.1] at selected
      have headK : wordPrefix (columnSum k K) 7=[7,1,4,4,12,1,8] := by
        simpa only [List.mem_singleton] using selected
      exact Or.inl ⟨first,headK⟩
    · have selected := memberK
      rw [middle,raw_J_checked.2.1] at selected
      have headK : wordPrefix (columnSum k K) 7=[7,1,4,9,2,1,18] := by
        simpa only [List.mem_singleton] using selected
      exact Or.inr (Or.inl ⟨middle,headK⟩)
    · have selected := memberK
      rw [last,raw_J_checked.2.2] at selected
      have headK : wordPrefix (columnSum k K) 7=[7,5,18,18,16,1,8] := by
        simpa only [List.mem_singleton] using selected
      exact Or.inr (Or.inr ⟨last,headK⟩)
  have k0 : columnSum k K 0=7 := by
    rcases pairs with ⟨_,headK⟩ | ⟨_,headK⟩ | ⟨_,headK⟩
    all_goals exact congrArg (fun w : List Nat => w.getD 0 0) headK
  have sixCases : columnSum k K 6=8 ∨ columnSum k K 6=18 := by
    rcases pairs with ⟨_,headK⟩ | ⟨_,headK⟩ | ⟨_,headK⟩
    · exact Or.inl (congrArg (fun w : List Nat => w.getD 6 0) headK)
    · exact Or.inr (congrArg (fun w : List Nat => w.getD 6 0) headK)
    · exact Or.inl (congrArg (fun w : List Nat => w.getD 6 0) headK)
  have low6 : carry (columnSum k K) 6=0 := by
    rcases pairs with ⟨_,headK⟩ | ⟨_,headK⟩ | ⟨_,headK⟩
    · have c0 : columnSum k K 0=7 :=
        congrArg (fun w : List Nat => w.getD 0 0) headK
      have c1 : columnSum k K 1=1 :=
        congrArg (fun w : List Nat => w.getD 1 0) headK
      have c2 : columnSum k K 2=4 :=
        congrArg (fun w : List Nat => w.getD 2 0) headK
      have c3 : columnSum k K 3=4 :=
        congrArg (fun w : List Nat => w.getD 3 0) headK
      have c4 : columnSum k K 4=12 :=
        congrArg (fun w : List Nat => w.getD 4 0) headK
      have c5 : columnSum k K 5=1 :=
        congrArg (fun w : List Nat => w.getD 5 0) headK
      simp only [DecimalDigits.carry,c0,c1,c2,c3,c4,c5]
    · have c0 : columnSum k K 0=7 :=
        congrArg (fun w : List Nat => w.getD 0 0) headK
      have c1 : columnSum k K 1=1 :=
        congrArg (fun w : List Nat => w.getD 1 0) headK
      have c2 : columnSum k K 2=4 :=
        congrArg (fun w : List Nat => w.getD 2 0) headK
      have c3 : columnSum k K 3=9 :=
        congrArg (fun w : List Nat => w.getD 3 0) headK
      have c4 : columnSum k K 4=2 :=
        congrArg (fun w : List Nat => w.getD 4 0) headK
      have c5 : columnSum k K 5=1 :=
        congrArg (fun w : List Nat => w.getD 5 0) headK
      simp only [DecimalDigits.carry,c0,c1,c2,c3,c4,c5]
    · have c0 : columnSum k K 0=7 :=
        congrArg (fun w : List Nat => w.getD 0 0) headK
      have c1 : columnSum k K 1=5 :=
        congrArg (fun w : List Nat => w.getD 1 0) headK
      have c2 : columnSum k K 2=18 :=
        congrArg (fun w : List Nat => w.getD 2 0) headK
      have c3 : columnSum k K 3=18 :=
        congrArg (fun w : List Nat => w.getD 3 0) headK
      have c4 : columnSum k K 4=16 :=
        congrArg (fun w : List Nat => w.getD 4 0) headK
      have c5 : columnSum k K 5=1 :=
        congrArg (fun w : List Nat => w.getD 5 0) headK
      simp only [DecimalDigits.carry,c0,c1,c2,c3,c4,c5]
  have lowBound : columnSum k K 6=8 →
      columnSum k K 7≤3 ∨ columnSum k K 7=9 := by
    intro eight
    rcases pairs with ⟨_,headK⟩ | ⟨_,headK⟩ | ⟨_,headK⟩
    · exact actual_low_k_eighth_bound false (t-3) K k canK (by exact headK)
    · have eighteen : columnSum k K 6=18 :=
        congrArg (fun w : List Nat => w.getD 6 0) headK
      omega
    · exact actual_low_k_eighth_bound true (t-3) K k canK (by exact headK)
  have adK := canonical_admissible _ _ _ canK
  have zeroK := outer_small_no_overflow (columnSum k K) K adK (by omega)
  have exactK : K=J := by
    simpa only [nextWidth,zeroK,if_true] using nextK
  have maps : ∀ i,i<K →
      nextColumns (columnSum k K) K i=columnSum j J i := by
    intro i hi
    exact mapK i (by omega)
  have state := flat_pair_step K (columnSum k K) (columnSum j J)
    (by omega) adK zeroK maps sixCases low6 j6 j7 j8Cases lowBound
  exact ⟨retained,k,K,canK,nextK,mapK,exactK,pairs,state⟩

#print axioms KStepState
#print axioms actual_g42_k_step
end Direct196Overflow.COneAOneG42KStepHistory
