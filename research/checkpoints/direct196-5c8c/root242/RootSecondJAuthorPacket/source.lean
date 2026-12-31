import P196.Direct196Overflow.COneAOneG47LastHeadNine

/-!
SOURCE_ONLY_UNCOMPILED.
The complementary actual J6=15 branch retains the SAME three predecessor
rows, complete maps, widths and own-width carry pairs.
Only saved raw06055[965] and63671[58,542,543] are used.
The original [1,15,5] invariant removes one L branch and two M candidates.
The surviving eight M heads are retained without an exclusion claim.
-/
namespace Direct196Overflow.COneAOneG47SecondJHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47SecondFactory[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47FirstLiveEighth
  let space := `Direct196Overflow.COneAOneG47FirstLiveEighth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47SecondOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47SecondLast[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47LastHeadNine
  let space := `Direct196Overflow.COneAOneG47LastHeadNine
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47SecondLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
private theorem raw_rows_checked :
    fastPrefixPredecessors [14,2,8,18,8,18,15] = [[7,1,4,9,4,9,7]] ∧
    fastPrefixPredecessors [7,1,4,9,4,9,7] =
      [[3,10,11,14,1,9,13],[3,10,11,14,1,14,13]] ∧
    fastPrefixPredecessors [3,10,11,14,1,9,13] =
      [[1,15,5,7,0,9,16],[1,15,5,7,0,14,16],
       [12,7,4,9,11,7,6],
       [12,7,4,9,11,7,15],
       [12,7,4,9,11,16,6],
       [12,7,4,9,11,16,15],
       [12,16,4,9,11,7,6],
       [12,16,4,9,11,7,15],
       [12,16,4,9,11,16,6],
       [12,16,4,9,11,16,15]] ∧
    fastPrefixPredecessors [3,10,11,14,1,14,13] =
      [[1,15,5,7,0,17,6]] := by
  decide +kernel

private theorem room_of_head
    (n : Nat) (q : Nat → Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[14,2,8,18,8,18,15]) : 13≤n := by
  by_cases large : 13≤n
  · exact large
  have q0 : q 0=14 := congrArg (fun w : List Nat => w.getD 0 0) head
  have q1 : q 1=2 := congrArg (fun w : List Nat => w.getD 1 0) head
  have q2 : q 2=8 := congrArg (fun w : List Nat => w.getD 2 0) head
  have q3 : q 3=18 := congrArg (fun w : List Nat => w.getD 3 0) head
  have q4 : q 4=8 := congrArg (fun w : List Nat => w.getD 4 0) head
  have q5 : q 5=18 := congrArg (fun w : List Nat => w.getD 5 0) head
  have q6 : q 6=15 := congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,q0,q2] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,q0,q3] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,q0,q4] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,q0,q5] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,q0,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,q1,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,q2,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=6 by omega,q3,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,q4,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 5 (by omega)
    rw [show n-1-5=6 by omega,q5,q6] at symmetric
    omega

private theorem surviving_m_data
    (q : Nat → Nat)
    (head : wordPrefix q 7 ∈ [[12,7,4,9,11,7,6],[12,7,4,9,11,7,15],[12,7,4,9,11,16,6],[12,7,4,9,11,16,15],[12,16,4,9,11,7,6],[12,16,4,9,11,7,15],[12,16,4,9,11,16,6],[12,16,4,9,11,16,15]]) :
    q 0=12 ∧ (q 6=6 ∨ q 6=15) := by
  have headCases : wordPrefix q 7=[12,7,4,9,11,7,6] ∨
      wordPrefix q 7=[12,7,4,9,11,7,15] ∨
      wordPrefix q 7=[12,7,4,9,11,16,6] ∨
      wordPrefix q 7=[12,7,4,9,11,16,15] ∨
      wordPrefix q 7=[12,16,4,9,11,7,6] ∨
      wordPrefix q 7=[12,16,4,9,11,7,15] ∨
      wordPrefix q 7=[12,16,4,9,11,16,6] ∨
      wordPrefix q 7=[12,16,4,9,11,16,15] := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using head
  rcases headCases with h | h | h | h | h | h | h | h
  all_goals
    have zero : q 0=12 := congrArg (fun w : List Nat => w.getD 0 0) h
    first
    | exact ⟨zero,Or.inl (congrArg (fun w : List Nat => w.getD 6 0) h)⟩
    | exact ⟨zero,Or.inr (congrArg (fun w : List Nat => w.getD 6 0) h)⟩


private theorem flat_one_one_emits_ten
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 10=(x+1)%10+(x+b)%10) : x=14 ∧ b=1 := by
  omega

private theorem flat_one_one_emits_fourteen
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 14=(x+1)%10+(x+b)%10) : x=16 ∧ b=1 := by
  omega

private theorem growing_fourteen
    (v x b : Nat) (previous : v=6 ∨ v=15)
    (bound : x≤18) (bit : b≤1)
    (emitted : 14=(x+v/10)%10+(v+(x+b)/10)%10) :
    x=8 ∨ x=17 := by
  rcases previous with h | h <;> subst v <;> omega

private theorem growing_sixteen
    (v x b : Nat) (previous : v=8 ∨ v=17)
    (bound : x≤18) (bit : b≤1)
    (emitted : 16=(x+v/10)%10+(v+(x+b)/10)%10) :
    x=8 ∨ x=17 := by
  rcases previous with h | h <;> subst v <;> omega

theorem actual_second_j_ancestors
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,2,8,18,8,18,15]) :
    13≤n ∧ 19≤t ∧
    ∃ a A b B c C,
      Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      wordPrefix (columnSum a A) 7=[7,1,4,9,4,9,7] ∧
      wordPrefix (columnSum b B) 7=[3,10,11,14,1,9,13] ∧
      wordPrefix (columnSum c C) 7 ∈ [[12,7,4,9,11,7,6],[12,7,4,9,11,7,15],[12,7,4,9,11,16,6],[12,7,4,9,11,16,15],[12,16,4,9,11,7,6],[12,16,4,9,11,7,15],[12,16,4,9,11,16,6],[12,16,4,9,11,16,15]] ∧
      A=n ∧ B=A ∧ C+1=B ∧
      carry (columnSum a A) A=0 ∧
      carry (columnSum b B) B=0 ∧
      carry (columnSum c C) C=1 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 13≤n := room_of_head n (columnSum d n) three adD head
  have clock : 19≤t := by omega
  obtain ⟨a,A,canA,nextA,mapA,upperA,memberA⟩ :=
    reuseG47SecondFactory[previous_raw] t n d (by omega) (by omega) can
  obtain ⟨b,B,canB,nextB,mapB,upperB,memberB⟩ :=
    reuseG47SecondFactory[previous_raw] (t-1) A a (by omega) (by omega) canA
  rw [show t-1-1=t-2 by omega] at canB
  obtain ⟨c,C,canC,nextC,mapC,upperC,memberC⟩ :=
    reuseG47SecondFactory[previous_raw] (t-2) B b (by omega) (by omega) canB
  rw [show t-2-1=t-3 by omega] at canC
  rw [head,raw_rows_checked.1] at memberA
  have headA : wordPrefix (columnSum a A) 7=[7,1,4,9,4,9,7] := by
    simpa only [List.mem_singleton] using memberA
  rw [headA,raw_rows_checked.2.1] at memberB
  have casesB :
      wordPrefix (columnSum b B) 7=[3,10,11,14,1,9,13] ∨
      wordPrefix (columnSum b B) 7=[3,10,11,14,1,14,13] := by
    simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using memberB
  have noBad : ∀ w : List Nat, wordPrefix (columnSum c C) 7=w →
      w.take 3=[1,15,5] → False := by
    intro w eq shortW
    have shortC := congrArg (fun v : List Nat => v.take 3) eq
    change (wordPrefix (columnSum c C) 7).take 3=w.take 3 at shortC
    rw [shortW,reuseG47SecondOriginal[take_prefix]
      (columnSum c C) 7 3 (by decide)] at shortC
    have invariant :=
      (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
        (t-3) C c canC (by omega)).2
    rw [shortC] at invariant
    exact reuseG47SecondFactory[one_fifteen_five_absent] invariant
  have headB : wordPrefix (columnSum b B) 7=[3,10,11,14,1,9,13] := by
    rcases casesB with good | bad
    · exact good
    · rw [bad,raw_rows_checked.2.2.2] at memberC
      have badC : wordPrefix (columnSum c C) 7=[1,15,5,7,0,17,6] := by
        simpa only [List.mem_singleton] using memberC
      exact False.elim (noBad _ badC (by decide))
  rw [headB,raw_rows_checked.2.2.1] at memberC
  have headC : wordPrefix (columnSum c C) 7 ∈ [[12,7,4,9,11,7,6],[12,7,4,9,11,7,15],[12,7,4,9,11,16,6],[12,7,4,9,11,16,15],[12,16,4,9,11,7,6],[12,16,4,9,11,7,15],[12,16,4,9,11,16,6],[12,16,4,9,11,16,15]] := by
    simp only [List.mem_cons] at memberC
    rcases memberC with bad | bad | good
    · exact False.elim (noBad _ bad (by decide))
    · exact False.elim (noBad _ bad (by decide))
    · simpa only [List.mem_cons] using good
  have a0 : columnSum a A 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) headA
  have b0 : columnSum b B 0=3 :=
    congrArg (fun w : List Nat => w.getD 0 0) headB
  have c0 := (surviving_m_data (columnSum c C) headC).1
  have adA := canonical_admissible _ _ _ canA
  have adB := canonical_admissible _ _ _ canB
  have adC := canonical_admissible _ _ _ canC
  have zeroA := outer_small_no_overflow (columnSum a A) A adA (by omega)
  have zeroB := outer_small_no_overflow (columnSum b B) B adB (by omega)
  have oneC := OverflowNormalizationNine.outer_large_overflow
    (columnSum c C) C adC (by omega)
  have exactA : A=n := by simpa only [nextWidth,zeroA,if_true] using nextA
  have exactB : B=A := by simpa only [nextWidth,zeroB,if_true] using nextB
  have exactC : C+1=B := by
    simpa only [nextWidth,oneC,show ¬(1:Nat)=0 by decide,if_false] using nextC
  exact ⟨room,clock,a,A,b,B,c,C,canA,canB,canC,nextA,nextB,nextC,
    mapA,mapB,mapC,headA,headB,headC,exactA,exactB,exactC,zeroA,zeroB,oneC⟩

theorem actual_second_j_history
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[14,2,8,18,8,18,15])
    (one : columnSum d n 7=1) (nine : columnSum d n 8=9) :
    17≤n ∧ 27≤t ∧
    ∃ a A b B c C,
      Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      wordPrefix (columnSum a A) 7=[7,1,4,9,4,9,7] ∧
      wordPrefix (columnSum b B) 7=[3,10,11,14,1,9,13] ∧
      wordPrefix (columnSum c C) 7 ∈ [[12,7,4,9,11,7,6],[12,7,4,9,11,7,15],[12,7,4,9,11,16,6],[12,7,4,9,11,16,15],[12,16,4,9,11,7,6],[12,16,4,9,11,7,15],[12,16,4,9,11,16,6],[12,16,4,9,11,16,15]] ∧
      A=n ∧ B=A ∧ C+1=B ∧
      carry (columnSum a A) A=0 ∧
      carry (columnSum b B) B=0 ∧
      carry (columnSum c C) C=1 ∧
      columnSum a A 7=10 ∧ columnSum a A 8=14 ∧
      carry (columnSum a A) 7=0 ∧ carry (columnSum a A) (A-7)=1 ∧
      carry (columnSum a A) 8=1 ∧ carry (columnSum a A) (A-8)=1 ∧
      carry (columnSum a A) 9=1 ∧ carry (columnSum a A) (A-9)=0 ∧
      columnSum b B 7=14 ∧ columnSum b B 8=16 ∧
      carry (columnSum b B) 7=1 ∧ carry (columnSum b B) (B-7)=1 ∧
      carry (columnSum b B) 8=1 ∧ carry (columnSum b B) (B-8)=1 ∧
      carry (columnSum b B) 9=1 ∧ carry (columnSum b B) (B-9)=1 ∧
      (columnSum c C 7=8 ∨ columnSum c C 7=17) ∧
      (columnSum c C 8=8 ∨ columnSum c C 8=17) ∧
      carry (columnSum c C) 7=columnSum c C 6/10 ∧
      carry (columnSum c C) (C-7)=columnSum c C 7/10 ∧
      carry (columnSum c C) 8=columnSum c C 7/10 ∧
      carry (columnSum c C) (C-8)=columnSum c C 8/10 ∧
      carry (columnSum c C) 9=columnSum c C 8/10 := by
  obtain ⟨room,clock,a,A,b,B,c,C,canA,canB,canC,nextA,nextB,nextC,
    mapA,mapB,mapC,headA,headB,headC,exactA,exactB,exactC,zeroA,zeroB,oneC⟩ :=
    actual_second_j_ancestors t n d can head
  have adD := canonical_admissible _ _ _ can
  have d4 : columnSum d n 4=8 :=
    congrArg (fun w : List Nat => w.getD 4 0) head
  have d5 : columnSum d n 5=18 :=
    congrArg (fun w : List Nat => w.getD 5 0) head
  have d6 : columnSum d n 6=15 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have room17 : 17≤n := by
    by_cases big : 17≤n
    · exact big
    have choices : n=13 ∨ n=14 ∨ n=15 ∨ n=16 := by omega
    rcases choices with hn | hn | hn | hn
    · have s := adD.2.2.2.1 8 (by omega)
      rw [show n-1-8=4 by omega,nine,d4] at s
      omega
    · have s := adD.2.2.2.1 8 (by omega)
      rw [show n-1-8=5 by omega,nine,d5] at s
      omega
    · have s := adD.2.2.2.1 8 (by omega)
      rw [show n-1-8=6 by omega,nine,d6] at s
      omega
    · have s := adD.2.2.2.1 8 (by omega)
      rw [show n-1-8=7 by omega,nine,one] at s
      omega
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have clock27 : 27≤t := by omega
  have a0 : columnSum a A 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) headA
  have a1 : columnSum a A 1=1 :=
    congrArg (fun w : List Nat => w.getD 1 0) headA
  have a2 : columnSum a A 2=4 :=
    congrArg (fun w : List Nat => w.getD 2 0) headA
  have a3 : columnSum a A 3=9 :=
    congrArg (fun w : List Nat => w.getD 3 0) headA
  have a4 : columnSum a A 4=4 :=
    congrArg (fun w : List Nat => w.getD 4 0) headA
  have a5 : columnSum a A 5=9 :=
    congrArg (fun w : List Nat => w.getD 5 0) headA
  have a6 : columnSum a A 6=7 :=
    congrArg (fun w : List Nat => w.getD 6 0) headA
  have b0 : columnSum b B 0=3 :=
    congrArg (fun w : List Nat => w.getD 0 0) headB
  have b1 : columnSum b B 1=10 :=
    congrArg (fun w : List Nat => w.getD 1 0) headB
  have b2 : columnSum b B 2=11 :=
    congrArg (fun w : List Nat => w.getD 2 0) headB
  have b3 : columnSum b B 3=14 :=
    congrArg (fun w : List Nat => w.getD 3 0) headB
  have b4 : columnSum b B 4=1 :=
    congrArg (fun w : List Nat => w.getD 4 0) headB
  have b5 : columnSum b B 5=9 :=
    congrArg (fun w : List Nat => w.getD 5 0) headB
  have b6 : columnSum b B 6=13 :=
    congrArg (fun w : List Nat => w.getD 6 0) headB
  have cSix := (surviving_m_data (columnSum c C) headC).2
  have adA := canonical_admissible _ _ _ canA
  have adB := canonical_admissible _ _ _ canB
  have adC := canonical_admissible _ _ _ canC
  have low6A : carry (columnSum a A) 6=0 := by
    simp only [DecimalDigits.carry,a0,a1,a2,a3,a4,a5]
  have low7A : carry (columnSum a A) 7=0 := by
    change (columnSum a A 6+carry (columnSum a A) 6)/10=0
    rw [a6,low6A]
  have low6B : carry (columnSum b B) 6=0 := by
    simp only [DecimalDigits.carry,b0,b1,b2,b3,b4,b5]
  have low7B : carry (columnSum b B) 7=1 := by
    change (columnSum b B 6+carry (columnSum b B) 6)/10=1
    rw [b6,low6B]
  have bit7A := carry_bounded (columnSum a A) A adA.2.2.1 (A-7) (by omega)
  have emitted6A := folded_emission_no_overflow (columnSum a A) A 6
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 6 (by omega),d6,a6,low6A,show A-1-6=A-7 by omega] at emitted6A
  have far7A : carry (columnSum a A) (A-7)=1 := by omega
  have bit7B := carry_bounded (columnSum b B) B adB.2.2.1 (B-7) (by omega)
  have emitted6B := folded_emission_no_overflow (columnSum b B) B 6
    (by omega) adB.2.2.2.1 zeroB
  rw [mapB 6 (by omega),a6,b6,low6B,show B-1-6=B-7 by omega] at emitted6B
  have far7B : carry (columnSum b B) (B-7)=1 := by omega
  have reverse7A := (folded_carry_transition (columnSum a A) A 7
    (by omega) adA.2.2.2.1).2
  rw [far7A,show A-1-7=A-8 by omega] at reverse7A
  have emitted7A := folded_emission_no_overflow (columnSum a A) A 7
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 7 (by omega),one,low7A,show A-1-7=A-8 by omega] at emitted7A
  simp only [Nat.add_zero] at emitted7A
  obtain ⟨aSeven,far8A⟩ := reuseG47SecondLast[flat_zero_one_emits_one]
    (columnSum a A 7) (carry (columnSum a A) (A-8))
    (adA.2.2.1 7 (by omega))
    (carry_bounded (columnSum a A) A adA.2.2.1 (A-8) (by omega))
    reverse7A.symm emitted7A
  have low8A : carry (columnSum a A) 8=1 := by
    change (columnSum a A 7+carry (columnSum a A) 7)/10=1
    rw [aSeven,low7A]
  have reverse8A := (folded_carry_transition (columnSum a A) A 8
    (by omega) adA.2.2.2.1).2
  rw [far8A,show A-1-8=A-9 by omega] at reverse8A
  have emitted8A := folded_emission_no_overflow (columnSum a A) A 8
    (by omega) adA.2.2.2.1 zeroA
  rw [mapA 8 (by omega),nine,low8A,show A-1-8=A-9 by omega] at emitted8A
  obtain ⟨aEight,far9A⟩ := reuseG47SecondLast[flat_one_one_emits_nine]
    (columnSum a A 8) (carry (columnSum a A) (A-9))
    (adA.2.2.1 8 (by omega))
    (carry_bounded (columnSum a A) A adA.2.2.1 (A-9) (by omega))
    reverse8A.symm emitted8A
  have low9A : carry (columnSum a A) 9=1 := by
    change (columnSum a A 8+carry (columnSum a A) 8)/10=1
    rw [aEight,low8A]
  have reverse7B := (folded_carry_transition (columnSum b B) B 7
    (by omega) adB.2.2.2.1).2
  rw [far7B,show B-1-7=B-8 by omega] at reverse7B
  have emitted7B := folded_emission_no_overflow (columnSum b B) B 7
    (by omega) adB.2.2.2.1 zeroB
  rw [mapB 7 (by omega),aSeven,low7B,show B-1-7=B-8 by omega] at emitted7B
  obtain ⟨bSeven,far8B⟩ := flat_one_one_emits_ten
    (columnSum b B 7) (carry (columnSum b B) (B-8))
    (adB.2.2.1 7 (by omega))
    (carry_bounded (columnSum b B) B adB.2.2.1 (B-8) (by omega))
    reverse7B.symm emitted7B
  have low8B : carry (columnSum b B) 8=1 := by
    change (columnSum b B 7+carry (columnSum b B) 7)/10=1
    rw [bSeven,low7B]
  have reverse8B := (folded_carry_transition (columnSum b B) B 8
    (by omega) adB.2.2.2.1).2
  rw [far8B,show B-1-8=B-9 by omega] at reverse8B
  have emitted8B := folded_emission_no_overflow (columnSum b B) B 8
    (by omega) adB.2.2.2.1 zeroB
  rw [mapB 8 (by omega),aEight,low8B,show B-1-8=B-9 by omega] at emitted8B
  obtain ⟨bEight,far9B⟩ := flat_one_one_emits_fourteen
    (columnSum b B 8) (carry (columnSum b B) (B-9))
    (adB.2.2.1 8 (by omega))
    (carry_bounded (columnSum b B) B adB.2.2.1 (B-9) (by omega))
    reverse8B.symm emitted8B
  have low9B : carry (columnSum b B) 9=1 := by
    change (columnSum b B 8+carry (columnSum b B) 8)/10=1
    rw [bEight,low8B]
  have bitLow6C := carry_bounded (columnSum c C) C adC.2.2.1 6 (by omega)
  have low7C : carry (columnSum c C) 7=columnSum c C 6/10 := by
    change (columnSum c C 6+carry (columnSum c C) 6)/10=columnSum c C 6/10
    rcases cSix with six | fifteen
    · rw [six]
      omega
    · rw [fifteen]
      omega
  have reverse7C := (folded_carry_transition (columnSum c C) C 7
    (by omega) adC.2.2.2.1).2
  rw [show C-1-7=C-8 by omega] at reverse7C
  have emitted7C := reuseG47SecondLift[growing_emission]
    (columnSum c C) C 7 adC (by decide) (by omega) oneC
  rw [mapC 7 (by omega),bSeven,low7C,show (7:Nat)-1=6 by decide,reverse7C] at emitted7C
  have cSeven := growing_fourteen
    (columnSum c C 6) (columnSum c C 7) (carry (columnSum c C) (C-8))
    cSix (adC.2.2.1 7 (by omega))
    (carry_bounded (columnSum c C) C adC.2.2.1 (C-8) (by omega)) emitted7C
  have bitLow7C := carry_bounded (columnSum c C) C adC.2.2.1 7 (by omega)
  have bit8C := carry_bounded (columnSum c C) C adC.2.2.1 (C-8) (by omega)
  have low8C : carry (columnSum c C) 8=columnSum c C 7/10 := by
    change (columnSum c C 7+carry (columnSum c C) 7)/10=columnSum c C 7/10
    rcases cSeven with eight | seventeen
    · rw [eight]
      omega
    · rw [seventeen]
      omega
  have far7C : carry (columnSum c C) (C-7)=columnSum c C 7/10 := by
    rw [reverse7C]
    rcases cSeven with eight | seventeen
    · rw [eight]
      omega
    · rw [seventeen]
      omega
  have reverse8C := (folded_carry_transition (columnSum c C) C 8
    (by omega) adC.2.2.2.1).2
  rw [show C-1-8=C-9 by omega] at reverse8C
  have emitted8C := reuseG47SecondLift[growing_emission]
    (columnSum c C) C 8 adC (by decide) (by omega) oneC
  rw [mapC 8 (by omega),bEight,low8C,show (8:Nat)-1=7 by decide,reverse8C] at emitted8C
  have cEight := growing_sixteen
    (columnSum c C 7) (columnSum c C 8) (carry (columnSum c C) (C-9))
    cSeven (adC.2.2.1 8 (by omega))
    (carry_bounded (columnSum c C) C adC.2.2.1 (C-9) (by omega)) emitted8C
  have bitLow8C := carry_bounded (columnSum c C) C adC.2.2.1 8 (by omega)
  have bit9C := carry_bounded (columnSum c C) C adC.2.2.1 (C-9) (by omega)
  have low9C : carry (columnSum c C) 9=columnSum c C 8/10 := by
    change (columnSum c C 8+carry (columnSum c C) 8)/10=columnSum c C 8/10
    rcases cEight with eight | seventeen
    · rw [eight]
      omega
    · rw [seventeen]
      omega
  have far8C : carry (columnSum c C) (C-8)=columnSum c C 8/10 := by
    rw [reverse8C]
    rcases cEight with eight | seventeen
    · rw [eight]
      omega
    · rw [seventeen]
      omega
  exact ⟨room17,clock27,a,A,b,B,c,C,canA,canB,canC,nextA,nextB,nextC,
    mapA,mapB,mapC,headA,headB,headC,exactA,exactB,exactC,zeroA,zeroB,oneC,
    aSeven,aEight,low7A,far7A,low8A,far8A,low9A,far9A,
    bSeven,bEight,low7B,far7B,low8B,far8B,low9B,far9B,
    cSeven,cEight,low7C,far7C,low8C,far8C,low9C⟩

#print axioms actual_second_j_ancestors
#print axioms actual_second_j_history
end Direct196Overflow.COneAOneG47SecondJHistory
