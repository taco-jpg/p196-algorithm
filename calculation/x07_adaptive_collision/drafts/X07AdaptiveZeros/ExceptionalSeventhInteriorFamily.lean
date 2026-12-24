import P196.X07AdaptiveZeros.RegularPredecessorShape

/-!
A complete seven-addition predecessor family with an isolated paired zero
arbitrarily far from the centre. The existing renewal transducer supplies
all six raw-value transitions, including the real exterior and centre.
A canonical realization of the first paired word supplies the seventh step.
The width parameter does not assert arbitrary backward image depth or
reachability from a regular seed. This is failed-method evidence against
uniform centre-distance confinement of zeros.
-/
namespace X07AdaptiveZeros.ExceptionalSeventhInteriorFamily
open DecimalDigits FoldedDecimal
open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal
open PaperRegularFamily PaperRegularNoReturn
set_option Elab.async false
set_option maxRecDepth 10000

def left : Nat → List Nat
  | 0 => [14,2,2,9,7,7,2,2,0,7,2,9,9]
  | 1 => [5,7,4,11,16,14,9,4,2,7,9,12,9]
  | 2 => [10,14,9,3,14,9,9,9,4,15,9,4,9]
  | 3 => [1,6,4,13,8,4,9,9,14,10,5,14,14]
  | 4 => [2,12,9,6,17,9,9,9,9,1,12,9,9]
  | 5 => [5,4,9,14,14,9,9,9,9,4,4,9,9]
  | _ => [10,9,9,9,9,9,9,9,9,9,9,9,9]

def tail : Nat → List Nat
  | 0 => [16,2]
  | 1 => [6,9,11]
  | 2 => [14,9,3]
  | 3 => [4,4,13]
  | 4 => [9,9,6]
  | 5 => [9,9,14]
  | _ => [9,9,8]

def middle : Nat → Option Nat
  | 0 => some 18
  | 1 => none
  | 2 => none
  | 3 => some 6
  | 4 => some 14
  | 5 => some 8
  | _ => some 18

def growth : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | _ => 1

def row (t : Nat) : PaperX07Renewal.Row :=
  ⟨left t,[9],[9],tail t,middle t,growth t⟩

def edge : Nat → PaperX07Renewal.Edge
  | 0 => ⟨⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,
      ⟨0,1,3,true⟩,[0,0,0,0,0,0,0,0,0,0,1,1,1],[1],[1],
      [0,1],[6,9],some 11⟩
  | 1 => ⟨⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨1,1,2,true⟩,[0,0,1,1,1,0,0,0,0,1,1,0,0],[0],[0],
      [1,1,1],[14,9,3],none⟩
  | 2 => ⟨⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,
      ⟨0,0,3,true⟩,[1,0,0,1,0,0,0,0,1,0,0,1,1],[1],[1],
      [0,0,0],[4,4,13],some 6⟩
  | 3 => ⟨⟨1,0,4,true⟩,⟨1,0,4,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨1,0,3,true⟩,[0,0,1,0,0,1,1,1,1,0,1,1,0],[0],[0],
      [0,1,0],[9,9,6],some 14⟩
  | 4 => ⟨⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,⟨1,0,9,true⟩,
      ⟨0,1,7,true⟩,[1,0,0,1,0,0,0,0,0,1,0,0,0],[0],[0],
      [0,0,1],[9,9,14],some 8⟩
  | _ => ⟨⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,⟨0,1,0,true⟩,
      ⟨1,0,4,true⟩,[0,1,1,1,0,0,0,0,0,0,1,1,1],[1],[1],
      [1,1,0],[9,9,8],some 18⟩

theorem table_checked : ∀ t : Fin 6,
    edgeCheck (row t.val) (row (t.val+1)) (edge t.val)=true ∧
    TAccept 10 (row t.val).gamma (row t.val).mid (edge t.val).centreOut
      (edge t.val).endState true ∧
    TargetShape (row t.val) (row (t.val+1)) (edge t.val) := by
  decide +kernel

def rowWord (t k : Nat) : List Nat :=
  word (row t) (List.replicate k false)

theorem blocks_nines (t k : Nat) :
    blocks (row t) (List.replicate k false)=List.replicate k 9 := by
  have hx : (row t).X=[9] := rfl
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ,blocks,Bool.false_eq_true,if_false,hx,ih]
      rfl

theorem row_step (t k : Nat) (ht : t<6) :
    ¬IsPal 10 (val 10 (rowWord t k)) ∧
    step 10 (val 10 (rowWord t k))=val 10 (rowWord (t+1) k) := by
  have hc := table_checked ⟨t,ht⟩
  exact pump_numeric hc.1 hc.2.1 (targetShape_sound hc.2.2) _

theorem row_orbit (t k : Nat) (ht : t≤6) :
    orbit 10 (val 10 (rowWord 0 k)) t=val 10 (rowWord t k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [orbit_succ,ih (by omega),(row_step t k (by omega)).2]

private theorem nines_suffix (a b : Nat) (T : List Nat) :
    List.replicate a 9 ++ (List.replicate b 9 ++ T)=
      List.replicate (a+b) 9 ++ T := by
  rw [←List.append_assoc,List.replicate_append_replicate]

private theorem final_half (k : Nat) :
    half (row 6) (List.replicate k false)=
      half (PaperX07ShortReturns.shortRow 2) (List.replicate (k+13) false) := by
  unfold half
  rw [blocks_nines,PaperX07ShortReturns.short_blocks]
  change [10] ++ (List.replicate 12 9 ++
      (List.replicate k 9 ++ (List.replicate 2 9 ++ [8])))=
      [10] ++ (List.replicate 1 9 ++ (List.replicate (k+13) 9 ++ [8]))
  rw [nines_suffix k 2 [8],nines_suffix 12 (k+2) [8],
    nines_suffix 1 (k+13) [8]]
  rw [show 12+(k+2)=1+(k+13) by omega]

theorem final_word (k : Nat) :
    rowWord 6 k=PaperX07ShortReturns.rowWord 2 (k+13) := by
  exact congrArg (fun D : List Nat => D ++ ([18] ++ D.reverse)) (final_half k)

theorem final_value (k : Nat) :
    val 10 (rowWord 6 k)=val 10 (W 10 (k+15)) := by
  rw [final_word,PaperX07ShortReturns.final_value,W_value]
  rw [show k+13+4=(k+15)+2 by omega,show k+13+2=k+15 by omega]
  exact Nat.mul_comm _ _

theorem ordinary_raw_orbit (t k : Nat) (ht : t≤6) :
    Lychrel196.orbit (val 10 (rowWord 0 k)) t=val 10 (rowWord t k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change Lychrel196.step
        (Lychrel196.orbit (val 10 (rowWord 0 k)) t)=_
      rw [ih (by omega),PaperX07Predecessors.decimal_step_eq,
        (row_step t k (by omega)).2]

def sourceHalf (k : Nat) : List Nat :=
  left 0 ++ (List.replicate k 9 ++ tail 0)

theorem source_word_shape (k : Nat) :
    rowWord 0 k=sourceHalf k ++ ([18] ++ (sourceHalf k).reverse) := by
  unfold rowWord word half
  rw [blocks_nines]
  rfl

theorem source_half_length (k : Nat) :
    (sourceHalf k).length=k+15 := by
  simp only [sourceHalf,left,tail,List.length_append,List.length_cons,
    List.length_nil,List.length_replicate]
  omega

theorem source_word_length (k : Nat) :
    (rowWord 0 k).length=2*(k+15)+1 := by
  rw [source_word_shape]
  simp only [List.length_append,List.length_cons,List.length_nil,
    List.length_reverse,source_half_length]
  omega

private theorem source_prefix (k i : Nat) (hi : i<13) :
    digitAt (rowWord 0 k) i=digitAt (left 0) i := by
  rw [source_word_shape]
  rw [digitAt_append_left _ _ i (by rw [source_half_length]; omega)]
  unfold sourceHalf
  rw [digitAt_append_left _ _ i (by change i<13; exact hi)]

theorem source_zero (k : Nat) : digitAt (rowWord 0 k) 8=0 := by
  rw [source_prefix k 8 (by decide)]
  rfl

private theorem source_odd (k : Nat) : digitAt (rowWord 0 k) 3=9 := by
  rw [source_prefix k 3 (by decide)]
  rfl

private theorem source_word_reverse (k : Nat) :
    (rowWord 0 k).reverse=rowWord 0 k := by
  simp [source_word_shape,List.reverse_append,List.append_assoc]

private theorem source_half_bounded (k : Nat) :
    ∀ x∈sourceHalf k, x≤18 := by
  intro x hx
  simp only [sourceHalf,left,tail,List.mem_append,List.mem_cons,
    List.mem_nil_iff,List.mem_replicate,or_false] at hx
  omega

private theorem source_word_bounded (k : Nat) :
    ∀ x∈rowWord 0 k, x≤18 := by
  intro x hx
  rw [source_word_shape] at hx
  simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,
    List.mem_reverse,or_false] at hx
  rcases hx with hx|hx|hx
  · exact source_half_bounded k x hx
  · omega
  · exact source_half_bounded k x hx

theorem source_admissible (k : Nat) :
    Admissible (rowWord 0 k).length (digitAt (rowWord 0 k)) := by
  have hlen := source_word_length k
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [source_prefix k 0 (by decide)]
    change 0<14
    decide
  · intro i hi
    have hm := List.getElem_mem hi
    have hb := source_word_bounded k _ hm
    simpa only [digitAt,List.getElem?_eq_getElem hi,Option.getD_some] using hb
  · intro i hi
    have hrev := congrArg (fun D : List Nat => digitAt D i)
      (source_word_reverse k)
    have hind := congrArg (fun o : Option Nat => o.getD 0)
      (List.getElem?_reverse hi)
    exact hrev.symm.trans hind
  · intro i hi hmid
    have hi' : i=k+15 := by omega
    have hc : digitAt (rowWord 0 k) i=18 := by
      rw [hi',source_word_shape]
      rw [digitAt_append_right _ _ (k+15) (by have hh := source_half_length k; omega)]
      rw [source_half_length,Nat.sub_self]
      rfl
    rw [hc]

theorem source_not_palindrome (k n : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d (rowWord 0 k).length)
    (hrep : ∀ i, i<(rowWord 0 k).length →
      columnSum d (rowWord 0 k).length i=digitAt (rowWord 0 k) i) :
    ¬Lychrel196.Palindrome n := by
  intro hp
  have hi : 3<(rowWord 0 k).length := by rw [source_word_length]; omega
  have hs := (palindrome_value_iff d (rowWord 0 k).length hc.2.1
    (Or.inr hc.2.2.1)).mp (by rw [hc.2.2.2]; exact hp)
  have he := hrep 3 hi
  rw [source_odd] at he
  have hs3 := hs 3 hi
  simp only [columnSum,reflected] at he
  omega

/-- Every canonical realization of the complete source paired word lands
at the regular target after seven actual additions. -/
theorem source_seven_steps (k n : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d (rowWord 0 k).length)
    (hrep : ∀ i, i<(rowWord 0 k).length →
      columnSum d (rowWord 0 k).length i=digitAt (rowWord 0 k) i) :
    Lychrel196.orbit n 7=val 10 (W 10 (k+15)) := by
  have hv := step_eq_word_value n d (digitAt (rowWord 0 k))
    (rowWord 0 k).length hc hrep
  rw [←Agent422DecimalCompatibility.value_eq,list_value] at hv
  rw [show 7=1+6 by decide,LychrelCertificates.orbit_add]
  change Lychrel196.orbit (Lychrel196.step n) 6=_
  rw [hv,ordinary_raw_orbit 6 k (by decide),final_value]

theorem source_realized (k : Nat) :
    ∃ n d, 0<n ∧ DecimalDigits.Canonical n d (rowWord 0 k).length ∧
      (∀ i, i<(rowWord 0 k).length →
        columnSum d (rowWord 0 k).length i=digitAt (rowWord 0 k) i) ∧
      ¬Lychrel196.Palindrome n ∧
      Lychrel196.orbit n 7=val 10 (W 10 (k+15)) := by
  have ha := source_admissible k
  obtain ⟨n,d,hn,hc,hrep⟩ := valid_word_realizable
    (digitAt (rowWord 0 k)) (rowWord 0 k).length
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  exact ⟨n,d,hn,hc,hrep,source_not_palindrome k n d hc hrep,
    source_seven_steps k n d hc hrep⟩

/-- Isolated paired zeros of actual seventh predecessors can be arbitrarily
far from the centre. This does not contradict the no-adjacent-zero bound. -/
theorem unbounded_zero_distance (C : Nat) :
    ∃ s n d, C<s-8 ∧ 0<n ∧ DecimalDigits.Canonical n d (2*s+1) ∧
      columnSum d (2*s+1) 8=0 ∧ ¬Lychrel196.Palindrome n ∧
      Lychrel196.orbit n 7=val 10 (W 10 s) := by
  obtain ⟨n,d,hn,hc,hrep,hp,he⟩ := source_realized C
  have hz := hrep 8 (by rw [source_word_length]; omega)
  rw [source_zero,source_word_length] at hz
  rw [source_word_length] at hc
  exact ⟨C+15,n,d,by omega,hn,hc,hz,hp,he⟩

#print axioms table_checked
#print axioms blocks_nines
#print axioms row_step
#print axioms row_orbit
#print axioms final_word
#print axioms final_value
#print axioms ordinary_raw_orbit
#print axioms source_word_shape
#print axioms source_half_length
#print axioms source_word_length
#print axioms source_zero
#print axioms source_admissible
#print axioms source_not_palindrome
#print axioms source_seven_steps
#print axioms source_realized
#print axioms unbounded_zero_distance
end X07AdaptiveZeros.ExceptionalSeventhInteriorFamily

