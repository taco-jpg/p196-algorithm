import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows

/-! The SAME head13/state3 branch retains its complete original recurrence
and all61--75 carriers. Its phase59/61/63 heads have seven correlated
possibilities, with the actual following reflected outlets. Both complete
residual60 and residual62 are cut once more; their image carries remain
independent. This is a reduction, not an exclusion.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PhaseFiftyThreeSeventeenLateRecurrence PhaseSixtyOneThirteenStateThree
open PhaseSixtyThreeEightFutureRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace PhaseSixtyOneThirteenEarlierRows

private theorem padding_three_lower (x q f : Nat)
    (h : x+(3+q)=f) : 3≤f := by omega

private theorem first60_constraints
    (f u v g k t : Nat) (hf3 : 3≤f) (hu : u≤1)
    (hv : v≤1) (ht : t≤1)
    (hF : (f+u)/10=0) (hK : (k+t)/10=0)
    (hG : g=(f+1)%10+(f+u)%10)
    (hMap : g%10+3+(g+v)/10=k) :
    4≤f ∧ f≤7 ∧ 4≤k ∧ k≤9 ∧ g=k+6 ∧ k+5=2*f+u := by
  have hf9 : f≤9 := by omega
  have hfCases : f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  rcases hfCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases huCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hG <;>
    subst g <;> omega

private theorem first62_correlated_rows
    (f u k t g v r : Nat) (hu : u≤1) (ht : t≤1) (hv : v≤1)
    (hk4 : 4≤k) (hk9 : k≤9) (hFK : k+5=2*f+u)
    (hK : (k+t)/10=0)
    (hG : g=(k+1)%10+(k+t)%10)
    (hMap : g%10+6+(g+v)/10=r)
    (hr : r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=15) :
    (f=4 ∧ u=1 ∧ k=4 ∧ t=0 ∧ r=15) ∨
    (f=5 ∧ u=1 ∧ k=6 ∧ t=0 ∧ r=10) ∨
    (f=5 ∧ u=1 ∧ k=6 ∧ t=1 ∧ r=11) ∨
    (f=6 ∧ u=0 ∧ k=7 ∧ t=0 ∧ r=12) ∨
    (f=6 ∧ u=0 ∧ k=7 ∧ t=1 ∧ r=13) ∨
    (f=6 ∧ u=1 ∧ k=8 ∧ t=1 ∧ r=15) ∨
    (f=7 ∧ u=0 ∧ k=9 ∧ t=0 ∧ r=15) := by
  have hkCases : k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  rcases hkCases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases htCases with rfl|rfl <;>
    rcases hvCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hG <;>
    subst g <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hMap <;> omega

private theorem image60_tail_arithmetic (f k g v : Nat)
    (hf : f≤7) (hk4 : 4≤k) (hk9 : k≤9) (hv : v≤1)
    (hg : g=k+6) :
    (f+1)/10=0 ∧ g/10=1 ∧ (g+v)/10=1 ∧
      (g+v)%10=k-4+v := by omega

structure ThirteenEarlierRowsData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat) : Prop where
  earlier : SeventeenLateRecurrenceData Q C D E F K 0 1 0
  future : SixtyThreeEightFutureData Q R A B
  word61 : Q 61=13::K
  word62 : Q 62=6::aligned K 1 0
  word63 : Q 63=8::R
  reverse61_tail : exitCarry K.reverse 0=0
  nonempty59_tail : F≠[]
  nonempty61_following : K.tail≠[]
  bounded61_image : bounded (aligned K 1 0)
  head59_bounds : 4≤F.headD 0 ∧ F.headD 0≤7
  head61_bounds : 4≤K.headD 0 ∧ K.headD 0≤9
  image60_word :
    aligned F 1 1=(K.headD 0+6)::aligned F.tail 0 1
  image60_reverse : exitCarry (aligned F 1 1).reverse 0=1
  state59_following :
    Terminal16State (F.tail++[10,13]) (F.headD 0-3)
  state61_following :
    Terminal16State (K.tail++[10]) (K.headD 0-3)
  residual60 :
    paddedScan (aligned F 1 1) 0 0
      (3+exitCarry (aligned F 1 1).reverse 0) 2=K
  residual62 :
    paddedScan (aligned K 1 0) 0 0
      (6+exitCarry (aligned K 1 0).reverse 0) 8=R++[16]
  residual60_following :
    paddedScan (aligned F.tail 0 1) 1 0
      (K.headD 0-4+exitCarry (aligned F.tail 0 1).reverse 0) 2=K.tail
  residual62_following :
    let g := (K.headD 0+1)%10+
      (K.headD 0+exitCarry K.tail.reverse 0)%10
    let J := aligned K.tail ((K.headD 0+1)/10) 0
    paddedScan J (g/10) 0 ((g+exitCarry J.reverse 0)%10) 8=R.tail++[16]
  rows59_61_63 :
    (F.headD 0=4 ∧ exitCarry F.tail.reverse 1=1 ∧
      K.headD 0=4 ∧ exitCarry K.tail.reverse 0=0 ∧ R.headD 0=15) ∨
    (F.headD 0=5 ∧ exitCarry F.tail.reverse 1=1 ∧
      K.headD 0=6 ∧ exitCarry K.tail.reverse 0=0 ∧ R.headD 0=10) ∨
    (F.headD 0=5 ∧ exitCarry F.tail.reverse 1=1 ∧
      K.headD 0=6 ∧ exitCarry K.tail.reverse 0=1 ∧ R.headD 0=11) ∨
    (F.headD 0=6 ∧ exitCarry F.tail.reverse 1=0 ∧
      K.headD 0=7 ∧ exitCarry K.tail.reverse 0=0 ∧ R.headD 0=12) ∨
    (F.headD 0=6 ∧ exitCarry F.tail.reverse 1=0 ∧
      K.headD 0=7 ∧ exitCarry K.tail.reverse 0=1 ∧ R.headD 0=13) ∨
    (F.headD 0=6 ∧ exitCarry F.tail.reverse 1=1 ∧
      K.headD 0=8 ∧ exitCarry K.tail.reverse 0=1 ∧ R.headD 0=15) ∨
    (F.headD 0=7 ∧ exitCarry F.tail.reverse 1=0 ∧
      K.headD 0=9 ∧ exitCarry K.tail.reverse 0=0 ∧ R.headD 0=15)

theorem phase61_thirteen_earlier_rows
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0) :
    ∃ R A B, ThirteenEarlierRowsData Q C D E F K R A B := by
  have hReturn := h.earlier.returning
  have hTrace := phase61_phase64_returning_trace Q hReturn
  have h61 : Q 61=13::K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.phase61
  have hKState : Terminal16State (K++[10]) 3 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.final_state
  have hKr : exitCarry K.reverse 0=0 :=
    phase61_thirteen_state_three_reverse_zero Q hReturn K h61 hKState
  let J := aligned K 1 0
  have h62 : Q 62=6::J := by
    simpa only [h61,aligned_cons,hKr,Nat.add_zero,Nat.zero_add,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J] using hTrace.full61
  have hJ : bounded J := fun x hx => hTrace.bounded62 x
    (by rw [h62]; exact List.mem_cons_of_mem 6 hx)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h62r : exitCarry (Q 62).reverse 0=0 := by
    rw [h62,List.reverse_cons,exit_append]
    change (6+j)/10=0
    omega
  have h63ne : Q 63≠[] := by
    intro hn
    have hh := congrArg List.length hTrace.full62
    simp only [padded_scan_length,h62,hn,List.length_cons,
      List.length_append,List.length_nil] at hh
    omega
  obtain ⟨r0,R,h63Word⟩ := List.exists_cons_of_ne_nil h63ne
  have hr0 : r0=8 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTrace.full62
    rw [h62r,h62,padded_scan_cons] at hh
    simpa only [h63Word,List.cons_append,List.headD_cons,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have h63 : Q 63=8::R := by simpa only [hr0] using h63Word
  obtain ⟨A,B,hFuture⟩ := phase63_eight_future_rows Q R hReturn h63
  have hMap62 : paddedScan J 0 0 (6+j) 8=R++[16] := by
    have hh := hTrace.full62
    rw [h62r,h62,padded_scan_cons,h63] at hh
    have ht := (List.cons.inj hh).2
    have hMod : (6+j)%10=6+j := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hMod] using ht
  have hRHeads : R.headD 0=10 ∨ R.headD 0=11 ∨ R.headD 0=12 ∨
      R.headD 0=13 ∨ R.headD 0=15 := by
    rcases hFuture.rows63_65_67 with h0|h1|h2|h3|h4|h5|h6|h7|h8
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h1.1)
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr (Or.inl h3.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h6.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h7.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h8.1)))
  have hFr : exitCarry F.reverse 1=0 := h.third_port.symm
  have hFne : F≠[] := by
    intro hn
    have hh := hFr
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨f,T,hFWord⟩ := List.exists_cons_of_ne_nil hFne
  have hT : bounded T := fun x hx => h.third_bounded x
    (by rw [hFWord]; exact List.mem_cons_of_mem f hx)
  let u := exitCarry T.reverse 1
  have hu : u≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hFq : (f+u)/10=0 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry,u] using hFr
  have hMap58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.residual58
  have hImage58ne : aligned E 1 1≠[] := by
    intro hn
    have hh := congrArg List.length hMap58
    simp only [padded_scan_length,hn,hFWord,List.length_cons,
      List.length_append,List.length_nil] at hh
    omega
  obtain ⟨g58,G58,hImage58Word⟩ := List.exists_cons_of_ne_nil hImage58ne
  have hf3 : 3≤f := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap58
    rw [hImage58Word,padded_scan_cons] at hh
    have he : (g58+0)%10+(3+exitCarry (g58::G58).reverse 1)=f := by
      simpa only [hFWord,List.cons_append,List.headD_cons] using hh
    exact padding_three_lower ((g58+0)%10)
      (exitCarry (g58::G58).reverse 1) f he
  obtain ⟨k,U,hKWord⟩ := List.exists_cons_of_ne_nil h.final_nonempty
  have hU : bounded U := fun x hx => h.final_bounded x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let t := exitCarry U.reverse 0
  have ht : t≤1 := exit_bound U.reverse 0 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hKq : (k+t)/10=0 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,t] using hKr
  let g := (f+1)%10+(f+u)%10
  let H := aligned T ((f+1)/10) 1
  have hImage60Word : aligned F 1 1=g::H := by
    simp only [hFWord,aligned_cons,g,H,u]
  have hH : bounded H := fun x hx => h.image60_bounded x
    (by rw [hImage60Word]; exact List.mem_cons_of_mem g hx)
  let v := exitCarry H.reverse 0
  have hv : v≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hImage60Reverse : exitCarry (aligned F 1 1).reverse 0=(g+v)/10 := by
    simp only [hImage60Word,List.reverse_cons,exit_append,exitCarry,v]
  have hMap60 : paddedScan (aligned F 1 1) 0 0
      (3+exitCarry (aligned F 1 1).reverse 0) 2=K := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.residual60
  have hHead60 : g%10+3+(g+v)/10=k := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap60
    rw [hImage60Reverse,hImage60Word,padded_scan_cons] at hh
    simpa only [hKWord,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hf4,hf7,hk4,hk9,hg,hfk⟩ :=
    first60_constraints f u v g k t hf3 hu hv ht hFq hKq rfl hHead60
  obtain ⟨hFlow,hGDiv,hGReverse,hGMod⟩ :=
    image60_tail_arithmetic f k g v hf7 hk4 hk9 hv hg
  have hHWord : H=aligned T 0 1 := by
    dsimp [H]
    rw [hFlow]
  have hImage60One : exitCarry (aligned F 1 1).reverse 0=1 :=
    hImage60Reverse.trans hGReverse
  have hCut60 : paddedScan (aligned T 0 1) 1 0
      (k-4+exitCarry (aligned T 0 1).reverse 0) 2=U := by
    have hh := hMap60
    rw [hImage60Reverse,hImage60Word,padded_scan_cons,hKWord] at hh
    have htail := (List.cons.inj hh).2
    change paddedScan H (g/10) 0 ((g+v)%10) 2=U at htail
    rw [hGDiv,hGMod] at htail
    simpa only [v,hHWord] using htail
  let gK := (k+1)%10+(k+t)%10
  let L := aligned U ((k+1)/10) 0
  have hJWord : J=gK::L := by
    simp only [J,hKWord,aligned_cons,gK,L,t]
  have hL : bounded L := fun x hx => hJ x
    (by rw [hJWord]; exact List.mem_cons_of_mem gK hx)
  let w := exitCarry L.reverse 0
  have hw : w≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hJReverse : j=(gK+w)/10 := by
    simp only [j,hJWord,List.reverse_cons,exit_append,exitCarry,w]
  obtain ⟨r,V,hRWord⟩ := List.exists_cons_of_ne_nil hFuture.nonempty63_tail
  have hHead62 : gK%10+6+(gK+w)/10=r := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap62
    rw [hJReverse,hJWord,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.add_assoc] using hh
  have hrCases : r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=15 := by
    simpa only [hRWord,List.headD_cons] using hRHeads
  have hRows := first62_correlated_rows f u k t gK w r
    hu ht hw hk4 hk9 hfk hKq rfl hHead62 hrCases
  have hCut62 : paddedScan L (gK/10) 0 ((gK+w)%10) 8=V++[16] := by
    have hh := hMap62
    rw [hJWord,padded_scan_cons,hRWord,List.cons_append] at hh
    have htail := (List.cons.inj hh).2
    change paddedScan L (gK/10) 0 ((gK+w)%10) 8=V++[16] at htail
    exact htail
  have hStateF : Terminal16State (T++[10,13]) (f-3) := by
    apply terminal16_normal_step (T++[10,13]) 3 f
    · simpa only [hFWord,List.cons_append,Nat.reduceMul,Nat.reduceAdd]
        using h.third_state
    · omega
    · omega
  have hStateK : Terminal16State (U++[10]) (k-3) := by
    apply terminal16_normal_step (U++[10]) 3 k
    · simpa only [hKWord,List.cons_append] using hKState
    · omega
    · omega
  have hUne : U≠[] := by
    intro hn
    have hh := congrArg List.length hMap60
    simp only [padded_scan_length,aligned_length,hFWord,hKWord,hn,
      List.length_cons,List.length_nil] at hh
    omega
  refine ⟨R,A,B,{
    earlier := h
    future := hFuture
    word61 := h61
    word62 := h62
    word63 := h63
    reverse61_tail := hKr
    nonempty59_tail := hFne
    nonempty61_following := ?_
    bounded61_image := hJ
    head59_bounds := ?_
    head61_bounds := ?_
    image60_word := ?_
    image60_reverse := hImage60One
    state59_following := ?_
    state61_following := ?_
    residual60 := hMap60
    residual62 := hMap62
    residual60_following := ?_
    residual62_following := ?_
    rows59_61_63 := ?_ }⟩
  · simpa only [hKWord,List.tail_cons] using hUne
  · simpa only [hFWord,List.headD_cons] using And.intro hf4 hf7
  · simpa only [hKWord,List.headD_cons] using And.intro hk4 hk9
  · simpa only [hFWord,hKWord,List.headD_cons,List.tail_cons,hg,hHWord]
      using hImage60Word
  · simpa only [hFWord,List.headD_cons,List.tail_cons] using hStateF
  · simpa only [hKWord,List.headD_cons,List.tail_cons] using hStateK
  · simpa only [hFWord,hKWord,List.headD_cons,List.tail_cons] using hCut60
  · simpa only [hKWord,hRWord,List.headD_cons,List.tail_cons,gK,L,t,w]
      using hCut62
  · simpa only [hFWord,hKWord,hRWord,List.headD_cons,List.tail_cons,u,t]
      using hRows

#print axioms phase61_thirteen_earlier_rows

end PhaseSixtyOneThirteenEarlierRows
end UniformCapLeftTailDynamics
