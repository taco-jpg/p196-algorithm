import P196.Direct196Overflow.BFiveMinimalGapParity

/-!
SOURCE_ONLY_UNCOMPILED. The smallest odd nonfull-B centre cannot have
a growing W predecessor. The existing five-row zero invariant is reused.
Only four local attachments can meet the centre; each contradicts the
preceding SAME W/V column. The original canonical attachment is separate.
-/
namespace Direct196Overflow.BGrowingWMinimalGap
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.BFiveMinimalGapParity
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def growingStates : List State := [⟨1,0,0,0,true⟩,⟨1,0,0,1,true⟩,⟨1,0,0,2,true⟩,⟨1,0,0,3,true⟩,⟨1,0,0,4,true⟩,⟨1,0,0,5,true⟩,⟨1,0,0,6,true⟩,⟨1,0,0,7,true⟩,⟨1,0,0,8,true⟩,⟨1,0,0,9,true⟩,⟨1,0,1,0,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,2,true⟩,⟨1,0,1,3,true⟩,⟨1,0,1,4,true⟩,⟨1,0,1,5,true⟩,⟨1,0,1,6,true⟩,⟨1,0,1,7,true⟩,⟨1,0,1,8,true⟩,⟨1,0,1,9,true⟩,⟨1,1,0,0,true⟩,⟨1,1,0,1,true⟩,⟨1,1,0,2,true⟩,⟨1,1,0,3,true⟩,⟨1,1,0,4,true⟩,⟨1,1,0,5,true⟩,⟨1,1,0,6,true⟩,⟨1,1,0,7,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,1,1,0,true⟩,⟨1,1,1,1,true⟩,⟨1,1,1,2,true⟩,⟨1,1,1,3,true⟩,⟨1,1,1,4,true⟩,⟨1,1,1,5,true⟩,⟨1,1,1,6,true⟩,⟨1,1,1,7,true⟩,⟨1,1,1,8,true⟩,⟨1,1,1,9,true⟩]
def badV : State := ⟨1,1,1,3,true⟩
def badW : List State :=
  [⟨1,0,0,1,true⟩,⟨1,0,1,2,true⟩,⟨1,1,0,0,true⟩,⟨1,1,1,1,true⟩]
def Dangerous (v w : State) : Prop := v=badV ∧ w∈badW
instance (v w : State) : Decidable (Dangerous v w) := by
  unfold Dangerous
  infer_instance

/-- Even W produces the odd V centre; reuse the exact five-row predicate. -/
def growingOddCentreTest (ss : List State) : Bool :=
  let w := ss.getD 5 (initial 1)
  decide (Terminal w none) && ss.length == 6 &&
    (productStep (ss.take 5) 11).any (fun z =>
      z.1.getD 4 0 == 2*w.delay.toNat &&
        oddCentreEntry (ss.take 5) z)

def centreImpCheck : Bool :=
  (evenStates++oddStates).all fun s =>
    growingStates.all fun w =>
      (productStep (s++[w]) 11).all fun z =>
        decide (growingOddCentreTest z.2=true →
          Dangerous (s.getD 4 (initial 1)) w)

/- The original W compilation exhausted the fixed8GiB cap without a source line.
Each private theorem checks one original five-row profile against the SAME
40 growing W states. The public Boolean statement remains unchanged. -/
private def centreRowCheck (s : List State) : Bool :=
  growingStates.all fun w =>
    (productStep (s++[w]) 11).all fun z =>
      decide (growingOddCentreTest z.2=true →
        Dangerous (s.getD 4 (initial 1)) w)

private theorem centre_row_00 :
    centreRowCheck (decode [0,0,8,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_01 :
    centreRowCheck (decode [0,1,9,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_02 :
    centreRowCheck (decode [0,1,0,1,0,1,0,1,0,0,1,1])=true := by decide

private theorem centre_row_03 :
    centreRowCheck (decode [0,1,0,1,1,2,0,1,0,0,1,1])=true := by decide

private theorem centre_row_04 :
    centreRowCheck (decode [1,0,7,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_05 :
    centreRowCheck (decode [1,1,8,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_06 :
    centreRowCheck (decode [0,0,3,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_07 :
    centreRowCheck (decode [0,1,4,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_08 :
    centreRowCheck (decode [1,0,2,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_09 :
    centreRowCheck (decode [1,1,3,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_10 :
    centreRowCheck (decode [0,0,6,0,0,7,1,1,0,0,1,1])=true := by decide

private theorem centre_row_11 :
    centreRowCheck (decode [0,0,6,0,1,8,1,1,0,0,1,1])=true := by decide

private theorem centre_row_12 :
    centreRowCheck (decode [0,1,7,0,0,7,1,1,0,0,1,1])=true := by decide

private theorem centre_row_13 :
    centreRowCheck (decode [0,1,7,0,1,8,1,1,0,0,1,1])=true := by decide

private theorem centre_row_14 :
    centreRowCheck (decode [1,0,5,0,0,7,1,1,0,0,1,1])=true := by decide

private theorem centre_row_15 :
    centreRowCheck (decode [1,0,5,0,1,8,1,1,0,0,1,1])=true := by decide

private theorem centre_row_16 :
    centreRowCheck (decode [1,1,6,0,0,7,1,1,0,0,1,1])=true := by decide

private theorem centre_row_17 :
    centreRowCheck (decode [1,1,6,0,1,8,1,1,0,0,1,1])=true := by decide

private theorem centre_row_18 :
    centreRowCheck (decode [0,0,1,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_19 :
    centreRowCheck (decode [0,1,2,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_20 :
    centreRowCheck (decode [0,0,3,1,0,1,0,1,0,0,1,1])=true := by decide

private theorem centre_row_21 :
    centreRowCheck (decode [0,0,3,1,1,2,0,1,0,0,1,1])=true := by decide

private theorem centre_row_22 :
    centreRowCheck (decode [0,1,4,1,0,1,0,1,0,0,1,1])=true := by decide

private theorem centre_row_23 :
    centreRowCheck (decode [0,1,4,1,1,2,0,1,0,0,1,1])=true := by decide

private theorem centre_row_24 :
    centreRowCheck (decode [0,0,6,1,0,4,0,0,1,0,1,1])=true := by decide

private theorem centre_row_25 :
    centreRowCheck (decode [0,0,6,1,1,5,0,0,1,0,1,1])=true := by decide

private theorem centre_row_26 :
    centreRowCheck (decode [0,1,7,1,0,4,0,0,1,0,1,1])=true := by decide

private theorem centre_row_27 :
    centreRowCheck (decode [0,1,7,1,1,5,0,0,1,0,1,1])=true := by decide

private theorem centre_row_28 :
    centreRowCheck (decode [1,0,0,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_29 :
    centreRowCheck (decode [1,1,1,0,1,0,1,0,1,0,1,1])=true := by decide

private theorem centre_row_30 :
    centreRowCheck (decode [1,0,2,1,0,1,0,1,0,0,1,1])=true := by decide

private theorem centre_row_31 :
    centreRowCheck (decode [1,0,2,1,1,2,0,1,0,0,1,1])=true := by decide

private theorem centre_row_32 :
    centreRowCheck (decode [1,1,3,1,0,1,0,1,0,0,1,1])=true := by decide

private theorem centre_row_33 :
    centreRowCheck (decode [1,1,3,1,1,2,0,1,0,0,1,1])=true := by decide

private theorem centre_row_34 :
    centreRowCheck (decode [1,0,5,1,0,4,0,0,1,0,1,1])=true := by decide

private theorem centre_row_35 :
    centreRowCheck (decode [1,0,5,1,1,5,0,0,1,0,1,1])=true := by decide

private theorem centre_row_36 :
    centreRowCheck (decode [1,1,6,1,0,4,0,0,1,0,1,1])=true := by decide

private theorem centre_row_37 :
    centreRowCheck (decode [1,1,6,1,1,5,0,0,1,0,1,1])=true := by decide

private theorem centre_row_38 :
    centreRowCheck (decode [0,0,1,0,0,4,1,1,1,0,1,1])=true := by decide

private theorem centre_row_39 :
    centreRowCheck (decode [0,0,1,0,1,5,1,1,1,0,1,1])=true := by decide

private theorem centre_row_40 :
    centreRowCheck (decode [0,1,2,0,0,4,1,1,1,0,1,1])=true := by decide

private theorem centre_row_41 :
    centreRowCheck (decode [0,1,2,0,1,5,1,1,1,0,1,1])=true := by decide

private theorem centre_row_42 :
    centreRowCheck (decode [0,0,6,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_43 :
    centreRowCheck (decode [0,1,7,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_44 :
    centreRowCheck (decode [1,0,0,0,0,4,1,1,1,0,1,1])=true := by decide

private theorem centre_row_45 :
    centreRowCheck (decode [1,0,0,0,1,5,1,1,1,0,1,1])=true := by decide

private theorem centre_row_46 :
    centreRowCheck (decode [1,1,1,0,0,4,1,1,1,0,1,1])=true := by decide

private theorem centre_row_47 :
    centreRowCheck (decode [1,1,1,0,1,5,1,1,1,0,1,1])=true := by decide

private theorem centre_row_48 :
    centreRowCheck (decode [1,0,5,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_49 :
    centreRowCheck (decode [1,1,6,1,0,9,0,1,1,0,1,1])=true := by decide

private theorem centre_row_50 :
    centreRowCheck (decode [1,0,9,0,0,2,1,0,0,0,1,1])=true := by decide

private theorem centre_row_51 :
    centreRowCheck (decode [1,0,9,0,1,3,1,0,0,0,1,1])=true := by decide

private theorem centre_row_52 :
    centreRowCheck (decode [0,0,7,1,0,3,1,1,0,1,1,1])=true := by decide

private theorem centre_row_53 :
    centreRowCheck (decode [0,0,7,1,1,4,1,1,0,1,1,1])=true := by decide

private theorem centre_row_54 :
    centreRowCheck (decode [0,1,8,1,0,3,1,1,0,1,1,1])=true := by decide

private theorem centre_row_55 :
    centreRowCheck (decode [0,1,8,1,1,4,1,1,0,1,1,1])=true := by decide

private theorem centre_row_56 :
    centreRowCheck (decode [1,0,6,1,0,3,1,1,0,1,1,1])=true := by decide

private theorem centre_row_57 :
    centreRowCheck (decode [1,0,6,1,1,4,1,1,0,1,1,1])=true := by decide

private theorem centre_row_58 :
    centreRowCheck (decode [1,1,7,1,0,3,1,1,0,1,1,1])=true := by decide

private theorem centre_row_59 :
    centreRowCheck (decode [1,1,7,1,1,4,1,1,0,1,1,1])=true := by decide

theorem finite_centre_classification : centreImpCheck=true := by
  change (evenStates++oddStates).all centreRowCheck=true
  simp only [evenStates,oddStates,evenVectors,oddVectors,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.all_cons,List.all_nil,
    centre_row_00,centre_row_01,centre_row_02,centre_row_03,centre_row_04,
    centre_row_05,centre_row_06,centre_row_07,centre_row_08,centre_row_09,
    centre_row_10,centre_row_11,centre_row_12,centre_row_13,centre_row_14,
    centre_row_15,centre_row_16,centre_row_17,centre_row_18,centre_row_19,
    centre_row_20,centre_row_21,centre_row_22,centre_row_23,centre_row_24,
    centre_row_25,centre_row_26,centre_row_27,centre_row_28,centre_row_29,
    centre_row_30,centre_row_31,centre_row_32,centre_row_33,centre_row_34,
    centre_row_35,centre_row_36,centre_row_37,centre_row_38,centre_row_39,
    centre_row_40,centre_row_41,centre_row_42,centre_row_43,centre_row_44,
    centre_row_45,centre_row_46,centre_row_47,centre_row_48,centre_row_49,
    centre_row_50,centre_row_51,centre_row_52,centre_row_53,centre_row_54,
    centre_row_55,centre_row_56,centre_row_57,centre_row_58,centre_row_59,
    Bool.and_true,Bool.true_and]

theorem growing_state_member
    (l h d : Nat) (hl : l≤1) (hh : h≤1) (hd : d≤9) :
    (⟨1,l,h,Int.ofNat d,true⟩ : State)∈growingStates := by
  have checked : ∀ l h : Fin 2, ∀ d : Fin 10,
      (⟨1,l.val,h.val,Int.ofNat d.val,true⟩ : State)∈growingStates := by decide
  exact checked ⟨l,by omega⟩ ⟨h,by omega⟩ ⟨d,by omega⟩

private theorem badV_input
    (s : State) (q : Nat) (hl : s.low≤1)
    (ht : Transition s q badV) : q=12 := by
  have eqState := ht.2.2.2.2
  have ho : s.overflow=1 := by
    have he := congrArg State.overflow eqState
    simpa only [badV,nextState] using he.symm
  have lowEq : (q+s.low)/10=1 := by
    have he := congrArg State.low eqState
    simpa only [badV,nextState] using he.symm
  have delayEq : (q+1)%10=3 := by
    have he := congrArg (fun z : State => z.delay.toNat) eqState
    dsimp only [badV,nextState] at he
    rw [ho] at he
    exact he.symm
  have bound := ht.1
  omega

private theorem badW_cannot_emit_twelve
    (s w : State) (q : Nat)
    (hw : w∈badW) (hl : s.low≤1)
    (ho : s.overflow=1) (hd : s.delay.toNat≤9)
    (ht : Transition s q w) :
    emit s q w.high≠12 := by
  have lowEq : w.low=(q+s.low)/10 :=
    congrArg State.low ht.2.2.2.2
  have delayEq : w.delay.toNat=(q+w.high)%10 := by
    have he := congrArg (fun z : State => z.delay.toNat) ht.2.2.2.2
    change w.delay.toNat=
      (if s.overflow=0 then (-1 : Int)
       else Int.ofNat ((q+w.high)%10)).toNat at he
    rw [ho] at he
    exact he
  have emitEq : emit s q w.high=(q+s.low)%10+s.delay.toNat := by
    simp only [emit,ho,Nat.one_ne_zero,if_false]
  have bound := ht.1
  have casesW : w=⟨1,0,0,1,true⟩ ∨ w=⟨1,0,1,2,true⟩ ∨
      w=⟨1,1,0,0,true⟩ ∨ w=⟨1,1,1,1,true⟩ := by
    simpa [badW] using hw
  rcases casesW with rfl | rfl | rfl | rfl
  all_goals
    dsimp only at lowEq delayEq
    rw [emitEq]
    omega

/-- These exceptions violate the preceding SAME adjacent W/V map.
No zero-output assumption or additional ancestry is needed. -/
theorem adjacent_growth_avoids_dangerous
    (v w pv pw : State) (a b : Nat)
    (hv : Transition pv b v) (hw : Transition pw a w)
    (he : emit pw a w.high=b)
    (hvl : pv.low≤1) (hwl : pw.low≤1)
    (hwo : pw.overflow=1) (hwd : pw.delay.toNat≤9) :
    ¬ Dangerous v w := by
  intro danger
  obtain ⟨sameV,inW⟩ := danger
  rw [sameV] at hv
  have forced : b=12 := badV_input pv b hvl hv
  exact badW_cannot_emit_twelve pw w a inW hwl hwo hwd hw (he.trans forced)

/-- The unbounded five-row invariant plus the SAME preceding adjacent column
excludes a growing W at the smallest odd centre. -/
theorem smallest_odd_growing_impossible
    (n : Nat) (s : List State) (w : State)
    (z : List Nat × List State)
    (hr : ZeroReach n s) (hw : w∈growingStates)
    (hz : z∈productStep (s++[w]) 11)
    (hc : growingOddCentreTest z.2=true)
    (hprevious : ¬ Dangerous (s.getD 4 (initial 1)) w) : False := by
  have hs : s∈evenStates++oddStates := by
    have member := zero_reach_parity n s hr
    by_cases hp : n%2=0
    · have he : s∈evenStates := by simpa [parityStates,hp] using member
      exact List.mem_append.mpr (Or.inl he)
    · have ho : s∈oddStates := by simpa [parityStates,hp] using member
      exact List.mem_append.mpr (Or.inr ho)
  have checked : ∀ s, s∈evenStates++oddStates →
      ∀ w, w∈growingStates →
      ∀ z, z∈productStep (s++[w]) 11 →
        (growingOddCentreTest z.2=true →
          Dangerous (s.getD 4 (initial 1)) w) := by
    simpa only [centreImpCheck,List.all_eq_true,decide_eq_true_eq] using
      finite_centre_classification
  exact hprevious (checked s hs w hw z hz hc)

#print axioms finite_centre_classification
#print axioms growing_state_member
#print axioms adjacent_growth_avoids_dangerous
#print axioms smallest_odd_growing_impossible
end Direct196Overflow.BGrowingWMinimalGap
