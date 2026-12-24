import P196.X07AdaptiveZeros.RegularPredecessorShape
import P196.N152CarrySeparation.NeutralRunInverse
import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
Complete-word converse for the two nongrowth inverse profiles.  This reuses
the existing attained Route normalization.  The actual full exterior,
central normalization, final carry, canonical digit recovery, and ordinary
reverse-and-add map are retained.  No new neutral grammar is constructed.

Rows.row_step already handles the all-nine Route 1 -> 1 subfamily.  The new
consumer permits every existing Route 1 -> 1 or Route 1 -> 2 and its matching
central patch.  Both arbitrary canonical realizations and existence of a positive
canonical realization are retained; no unspecified exterior ports are substituted.
-/
namespace X07AdaptiveZeros.RegularInverseConverse
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse

def centre (e : Nat) : List Nat := [14-e,8+10*e,14-e]

def word (U : List Nat) (e : Nat) : List Nat :=
  [5,4] ++ (U ++ (centre e ++ (U.reverse ++ [4,5])))

private theorem word_reverse (U : List Nat) (e : Nat) :
    (word U e).reverse=word U e := by
  simp [word,centre,List.reverse_append,List.append_assoc]

private theorem aligned_reverse (U : List Nat) (l h : Nat) :
    aligned U.reverse h l=(aligned U l h).reverse := by
  unfold N152CarrySeparation.NeutralRunInverse.aligned
  have he := zipWith_add_reverse_swap (N152CarrySeparation.digits U l)
    (N152CarrySeparation.digits U.reverse h).reverse
    (by simp [N152CarrySeparation.digits_length])
  simpa only [List.reverse_reverse] using he

private theorem norm_eq_digits_exit (U : List Nat) (c : Nat) :
    norm 10 U c=(N152CarrySeparation.digits U c,exitCarry U c) := by
  induction U generalizing c with
  | nil => rfl
  | cons x U ih =>
      simp only [norm,N152CarrySeparation.digits,exitCarry,ih]

/-- Both actual scans of the complete word are fixed by the attained route.
In particular, its ordinary normalization has no final carry. -/
theorem route_word_normalization (U : List Nat) (e : Nat) (he : e≤1)
    (hr : Route 1 U (1+e)) :
    exitCarry (word U e) 0=0 ∧
    N152CarrySeparation.digits (word U e) 0=
      [5,4] ++ (N152CarrySeparation.digits U 0 ++
        ([4,9,4] ++ (N152CarrySeparation.digits U.reverse 1 ++ [5,5]))) ∧
    aligned (word U e) 0 0=regularPredecessorWord (U.length+2) := by
  have hb : leftBit (1+e)=e ∧ rightBit (1+e)=1 := by
    have hc : e=0 ∨ e=1 := by omega
    rcases hc with rfl|rfl <;> decide
  have hu := (route_to_actual hr (by decide)).2
  change exitCarry U 0=leftBit (1+e) ∧
    exitCarry U.reverse (rightBit (1+e))=1 ∧
    aligned U 0 (rightBit (1+e))=List.replicate U.length 9 at hu
  rw [hb.1,hb.2] at hu
  obtain ⟨hU,hUR,hUA⟩ := hu
  have hURA : aligned U.reverse 1 0=List.replicate U.length 9 := by
    rw [aligned_reverse,hUA,List.reverse_replicate]
  have hcore : (centre e).reverse=centre e ∧
      exitCarry (centre e) e=1 ∧
      N152CarrySeparation.digits (centre e) e=[4,9,4] ∧
      aligned (centre e) e e=[8,18,8] := by
    have hc : e=0 ∨ e=1 := by omega
    rcases hc with rfl|rfl <;> decide
  have hp : exitCarry [5,4] 0=0 := rfl
  have hq : exitCarry [4,5] 1=0 := rfl
  have hpd : N152CarrySeparation.digits [5,4] 0=[5,4] := rfl
  have hqd : N152CarrySeparation.digits [4,5] 1=[5,5] := rfl
  have hpa : aligned [5,4] 0 1=[10,9] := rfl
  have hqa : aligned [4,5] 1 0=[9,10] := rfl
  refine ⟨?_,?_,?_⟩
  · simp only [word,exit_append,hp,hU,hcore.2.1,hUR,hq]
  · simp only [word,digits_append,exit_append,hp,hU,hcore.2.1,hUR,
      hpd,hcore.2.2.1,hqd,List.append_assoc]
  · rw [regular_predecessor_word_shape]
    simp only [Nat.add_sub_cancel]
    simp only [word,aligned_append,List.reverse_append,List.reverse_reverse,
      show ([4,5] : List Nat).reverse=[5,4] from rfl,
      hcore.1,exit_append,hp,hU,hcore.2.1,hUR,hq,
      hpa,hUA,hcore.2.2.2,hURA,hqa,List.append_assoc]

/-- Every route profile produces a genuine ordinary predecessor of N_s
after evaluating its complete paired word. -/
theorem route_word_step (U : List Nat) (e : Nat) (he : e≤1)
    (hr : Route 1 U (1+e)) :
    Lychrel196.step (val 10 (word U e))=val 10 (W 10 (U.length+2)) := by
  have hd := route_word_normalization U e he hr
  have hn : norm 10 (word U e) 0=(N152CarrySeparation.digits (word U e) 0,0) := by
    rw [norm_eq_digits_exit,hd.1]
  have hlast : (N152CarrySeparation.digits (word U e) 0).getLast?≠some 0 := by
    rw [hd.2.1]
    simpa only [List.getLast?_append,List.getLast?_cons_cons,
      List.getLast?_singleton,Option.some_or] using
      (show (some 5 : Option Nat)≠some 0 by decide)
  have hc : Agent120.Neutral.digits 10 (val 10 (word U e))=
      N152CarrySeparation.digits (word U e) 0 := by
    simpa using LatticeBand.digits_of_norm 10 (by decide) (word U e)
      (N152CarrySeparation.digits (word U e) 0) 0 hn (by decide) (fun _ => hlast)
  rw [PaperX07Predecessors.decimal_step_eq,step_eq_val_pairs 10 (by decide),hc]
  have hp : pairs (N152CarrySeparation.digits (word U e) 0)=
      regularPredecessorWord (U.length+2) := by
    simpa only [pairs,N152CarrySeparation.NeutralRunInverse.aligned,word_reverse]
      using hd.2.2
  rw [hp]
  have hv := regular_predecessor_word_value (U.length+2) (by omega)
  rw [←Agent422DecimalCompatibility.value_eq,list_value] at hv
  exact hv

/-- Physical converse to the nongrowth inverse shape: every ordinary
canonical source whose entire paired word is one of the route profiles
lands at the regular target after exactly two additions. -/
theorem route_word_two_steps (U : List Nat) (e n L : Nat) (d : Nat → Nat)
    (he : e≤1) (hr : Route 1 U (1+e))
    (hc : DecimalDigits.Canonical n d L) (hL : L=(word U e).length)
    (hrep : ∀ i, i<L → columnSum d L i=digitAt (word U e) i) :
    Lychrel196.step (Lychrel196.step n)=val 10 (W 10 (U.length+2)) := by
  have hv := step_eq_word_value n d (digitAt (word U e)) L hc hrep
  rw [hL,←Agent422DecimalCompatibility.value_eq,list_value] at hv
  rw [hv]
  exact route_word_step U e he hr


private theorem route_word_admissible (U : List Nat) (e : Nat)
    (he : e≤1) (hr : Route 1 U (1+e)) :
    Admissible (word U e).length (digitAt (word U e)) := by
  have hlen : (word U e).length=2*U.length+7 := by
    simp only [word,centre,List.length_append,List.length_cons,List.length_nil,
      List.length_reverse]
    omega
  have hU : ∀ x∈U, x≤18 := by
    intro x hx
    have h := N152CarrySeparation.NeutralEvenBarrier.route_alphabet hr x hx
    omega
  have hword : ∀ x∈word U e, x≤18 := by
    intro x hx
    by_cases hxu : x∈U
    · exact hU x hxu
    · simp only [word,centre,List.mem_append,List.mem_cons,List.mem_nil_iff,
        List.mem_reverse,hxu,false_or,or_false] at hx
      omega
  refine ⟨by omega,?_,?_,?_,?_⟩
  · change 0<5
    decide
  · intro i hi
    have hm := List.getElem_mem hi
    have hb := hword _ hm
    simpa only [digitAt,List.getElem?_eq_getElem hi,Option.getD_some] using hb
  · intro i hi
    have hrev := congrArg (fun D : List Nat => digitAt D i) (word_reverse U e)
    have hind := congrArg (fun o : Option Nat => o.getD 0) (List.getElem?_reverse hi)
    exact hrev.symm.trans hind
  · intro i hi hmid
    have hi' : i=U.length+3 := by omega
    have hc : digitAt (word U e) i=8+10*e := by
      rw [hi']
      unfold word
      rw [digitAt_append_right [5,4] _ (U.length+3) (by simp)]
      simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
      rw [digitAt_append_right U _ (U.length+3-2) (by omega)]
      rw [show U.length+3-2-U.length=1 by omega]
      rfl
    rw [hc]
    omega

/-- Every complete route profile is physically realized by at least one
positive canonical decimal word, whose ordinary orbit reaches N_s in two
steps.  This uses the existing complete paired-word realization theorem. -/
theorem route_word_realized_two_steps (U : List Nat) (e : Nat)
    (he : e≤1) (hr : Route 1 U (1+e)) :
    ∃ n d, 0<n ∧ DecimalDigits.Canonical n d (word U e).length ∧
      (∀ i, i<(word U e).length →
        columnSum d (word U e).length i=digitAt (word U e) i) ∧
      Lychrel196.step (Lychrel196.step n)=val 10 (W 10 (U.length+2)) := by
  have ha := route_word_admissible U e he hr
  obtain ⟨n,d,hn,hc,hrep⟩ := valid_word_realizable
    (digitAt (word U e)) (word U e).length ha.1 ha.2.1 ha.2.2.1
    ha.2.2.2.1 ha.2.2.2.2
  exact ⟨n,d,hn,hc,hrep,
    route_word_two_steps U e n (word U e).length d he hr hc rfl hrep⟩

#print axioms route_word_normalization
#print axioms route_word_step
#print axioms route_word_two_steps
#print axioms route_word_realized_two_steps
end X07AdaptiveZeros.RegularInverseConverse
