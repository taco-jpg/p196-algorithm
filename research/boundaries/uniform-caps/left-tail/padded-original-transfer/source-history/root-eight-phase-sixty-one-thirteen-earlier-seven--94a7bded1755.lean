import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenSevenNine

/-! The SAME head13 F7 row has earlier prefixes C=[14,8]++Cc,
D=[6,8]++Dd and E=[11,10]++Ee. The competing C=[9,11]++Cc prefix
is excluded by the complete original full52 map and its literal state.
All previous records, complete maps and actual carries are retained.
SOURCE_ONLY_NOT_COMPILED. This is a prefix restriction, not a branch exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenLateRecurrence PhaseSixtyOneThirteenEarlierRows
open PhaseSixtyOneThirteenPhaseFiftyNineSixSeven
open PhaseSixtyOneThirteenSevenNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenEarlierSeven

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem reverse_zero_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh

private theorem lower_four (x : Nat) (h : 5≤x+1) : 4≤x := by omega
private theorem lower_eight (x : Nat) (h : 9≤x+1) : 8≤x := by omega

private theorem nine_from_five (x s u : Nat)
    (hx : 4≤x) (hs : s≤1) (hu : u≤1)
    (hr : (x+s)/10=0)
    (he : ((x+1)%10+(x+s)%10)%10+7+
      (((x+1)%10+(x+s)%10+u)/10)=9) :
    x=5 ∧ s=0 := by
  have hxC : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem eleven_after_five (x s u : Nat)
    (hs : s≤1) (hu : u≤1) (hr : (x+s)/10=0)
    (he : ((x%10+(x+s)%10)+1)%10+1+
      ((x%10+(x+s)%10+u)/10)=11) :
    x=9 ∧ s=0 := by
  have hxC : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨
      x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem state_nine_output_large (x s u y v : Nat)
    (hx : 8≤x) (hs : s≤1) (hu : u≤1) (hv : v≤1)
    (hr : (x+s)/10=0) (hy : (y+v)/10=0)
    (he : ((x%10+(x+s)%10)+1)%10+8+
      ((x%10+(x+s)%10+u)/10)=y) : False := by
  have hxC : x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem eleven_mod (u : Nat) (hu : u≤1) :
    (11+u)/10=1 ∧ (11+u)%10=1+u := by omega

private theorem eighteen_mod (u : Nat) (hu : u≤1) :
    (18+u)/10=1 ∧ (18+u)%10=8+u := by omega

/-- The source and target suffixes are arbitrary; both actual reverse inlets
and the complete output ending in10 are retained. -/
theorem phase52_nine_eleven_zero_impossible
    (X U : List Nat)
    (hX : bounded X) (hI : bounded (aligned X 1 1))
    (hXr : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[16,16]) 5)
    (hU : bounded U) (hUr : exitCarry U.reverse 1=0)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=9::11::(U++[10])) :
    False := by
  obtain ⟨x,T,hXword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty X hXr)
  have hT : bounded T := fun a ha => hX a
    (by rw [hXword]; exact List.mem_cons_of_mem x ha)
  have hs := reverse_bit T 1 hT (by decide)
  have hx4 : 4≤x := lower_four x
    (by simpa only [hXword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (X++[16,16]) 5 hState).1)
  have hXq : (x+exitCarry T.reverse 1)/10=0 := by
    simpa only [hXword,List.reverse_cons,exit_append,exitCarry] using hXr
  let g := (x+1)%10+(x+exitCarry T.reverse 1)%10
  let G := aligned T ((x+1)/10) 1
  have hIword : aligned X 1 1=g::G := by
    simp only [hXword,aligned_cons,g,G]
  have hG : bounded G := fun a ha => hI a
    (by rw [hIword]; exact List.mem_cons_of_mem g ha)
  have hu := reverse_bit G 1 hG (by decide)
  have hIport : exitCarry (aligned X 1 1).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    rw [hIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : g%10+7+(g+exitCarry G.reverse 1)/10=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hIport,hIword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hx5,hTr⟩ := nine_from_five x (exitCarry T.reverse 1)
    (exitCarry G.reverse 1) hx4 hs hu hXq (by simpa only [g] using hFirst)
  have hXfive : X=5::T := by simpa only [hx5] using hXword
  have hGword : G=aligned T 0 1 := by simp only [G,hx5,Nat.reduceAdd,Nat.reduceDiv]
  have hJ : bounded (aligned T 0 1) := by simpa only [hGword] using hG
  have hIeleven : aligned X 1 1=11::aligned T 0 1 := by
    rw [hXfive,aligned_cons,hTr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJbit := reverse_bit (aligned T 0 1) 1 hJ (by decide)
  have hIone : exitCarry (aligned X 1 1).reverse 1=1 := by
    rw [hIeleven,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        (eleven_mod (exitCarry (aligned T 0 1).reverse 1) hJbit).1
  have hCut : paddedScan (aligned T 0 1) 1 1
      (1+exitCarry (aligned T 0 1).reverse 1) 4=11::(U++[10]) := by
    have hh := hMap
    rw [hIone,hIeleven,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.add_zero,Nat.reduceDiv,
      (eleven_mod (exitCarry (aligned T 0 1).reverse 1) hJbit).2] using ht
  have hTstate : Terminal16State (T++[16,16]) 0 :=
    terminal16_normal_step (T++[16,16]) 5 5
      (by simpa only [hXfive,List.cons_append] using hState) (by decide) (by decide)
  obtain ⟨y,Y,hTword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty T hTr)
  have hY : bounded Y := fun a ha => hT a
    (by rw [hTword]; exact List.mem_cons_of_mem y ha)
  have hybit := reverse_bit Y 1 hY (by decide)
  have hTq : (y+exitCarry Y.reverse 1)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
  let j := y%10+(y+exitCarry Y.reverse 1)%10
  let J := aligned Y (y/10) 1
  have hJword : aligned T 0 1=j::J := by
    simp only [hTword,aligned_cons,Nat.add_zero,j,J]
  have hJtail : bounded J := fun a ha => hJ a
    (by rw [hJword]; exact List.mem_cons_of_mem j ha)
  have hjbit := reverse_bit J 1 hJtail (by decide)
  have hJport : exitCarry (aligned T 0 1).reverse 1=
      (j+exitCarry J.reverse 1)/10 := by
    rw [hJword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hSecond : (j+1)%10+1+(j+exitCarry J.reverse 1)/10=11 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    rw [hJport,hJword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  obtain ⟨hy9,hYr⟩ := eleven_after_five y (exitCarry Y.reverse 1)
    (exitCarry J.reverse 1) hybit hjbit hTq (by simpa only [j] using hSecond)
  have hTnine : T=9::Y := by simpa only [hy9] using hTword
  have hJactual : J=aligned Y 0 1 := by simp only [J,hy9,Nat.reduceDiv]
  have hL : bounded (aligned Y 0 1) := by simpa only [hJactual] using hJtail
  have hLeighteen : aligned T 0 1=18::aligned Y 0 1 := by
    rw [hTnine,aligned_cons,hYr] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hLbit := reverse_bit (aligned Y 0 1) 1 hL (by decide)
  have hJone : exitCarry (aligned T 0 1).reverse 1=1 := by
    rw [hLeighteen,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        (eighteen_mod (exitCarry (aligned Y 0 1).reverse 1) hLbit).1
  have hNext : paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4=U++[10] := by
    have hh := hCut
    rw [hJone,hLeighteen,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.reduceAdd,Nat.reduceDiv,
      (eighteen_mod (exitCarry (aligned Y 0 1).reverse 1) hLbit).2] using ht
  have hYstate : Terminal16State (Y++[16,16]) 9 :=
    terminal16_normal_step (Y++[16,16]) 0 9
      (by simpa only [hTnine,List.cons_append] using hTstate) (by decide) (by decide)
  obtain ⟨z,Z,hYword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty Y hYr)
  obtain ⟨a,A,hUword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty U hUr)
  have hZ : bounded Z := fun b hb => hY b
    (by rw [hYword]; exact List.mem_cons_of_mem z hb)
  have hA : bounded A := fun b hb => hU b
    (by rw [hUword]; exact List.mem_cons_of_mem a hb)
  have hz := reverse_bit Z 1 hZ (by decide)
  have ha := reverse_bit A 1 hA (by decide)
  have hz8 : 8≤z := lower_eight z
    (by simpa only [hYword,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (Y++[16,16]) 9 hYstate).1)
  have hYq : (z+exitCarry Z.reverse 1)/10=0 := by
    simpa only [hYword,List.reverse_cons,exit_append,exitCarry] using hYr
  have hUq : (a+exitCarry A.reverse 1)/10=0 := by
    simpa only [hUword,List.reverse_cons,exit_append,exitCarry] using hUr
  let k := z%10+(z+exitCarry Z.reverse 1)%10
  let M := aligned Z (z/10) 1
  have hLword : aligned Y 0 1=k::M := by
    simp only [hYword,aligned_cons,Nat.add_zero,k,M]
  have hM : bounded M := fun b hb => hL b
    (by rw [hLword]; exact List.mem_cons_of_mem k hb)
  have hm := reverse_bit M 1 hM (by decide)
  have hLport : exitCarry (aligned Y 0 1).reverse 1=
      (k+exitCarry M.reverse 1)/10 := by
    rw [hLword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hThird : (k+1)%10+8+(k+exitCarry M.reverse 1)/10=a := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hNext
    rw [hLport,hLword,padded_scan_cons,hUword,List.cons_append] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  exact state_nine_output_large z (exitCarry Z.reverse 1)
    (exitCarry M.reverse 1) a (exitCarry A.reverse 1) hz8 hz hm ha hYq hUq
    (by simpa only [k] using hThird)


private theorem first56_58_seven (d s u e t v : Nat)
    (hd5 : 5≤d) (hd9 : d≤9)
    (hs : s≤1) (hu : u≤1) (ht : t≤1) (hv : v≤1)
    (hdq : (d+s)/10=0) (heq : (e+t)/10=1)
    (h56 : e=((d%10+(d+s)%10)+1)%10+7+
      ((d%10+(d+s)%10+u)/10))
    (h58 : ((e+1)%10+(e+t)%10)%10+3+
      (((e+1)%10+(e+t)%10+v)/10)=7) :
    (d=6 ∧ s=0 ∧ e=11 ∧ t=1) ∨
    (d=8 ∧ s=1 ∧ e=16 ∧ t=0) := by
  have hdC : d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  have htC : t=0 ∨ t=1 := by omega
  have hvC : v=0 ∨ v=1 := by omega
  rcases hdC with rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdq h56
  all_goals
    subst e
    rcases htC with rfl|rfl <;> rcases hvC with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at heq h58 <;> omega

private theorem six_after_sixteen_false (x s u : Nat)
    (hx7 : 7≤x) (hs : s≤1) (hu : u≤1) (hr : (x+s)/10=0)
    (he : (((x+1)%10+(x+s)%10)+1)%10+3+
      (((x+1)%10+(x+s)%10+u)/10)=6) : False := by
  have hxC : x=7 ∨ x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem six_after_eleven_ten (x s u : Nat)
    (hx13 : x≤13) (hs : s≤1) (hu : u≤1) (hr : (x+s)/10=1)
    (he : ((x+1)%10+(x+s)%10)%10+4+
      (((x+1)%10+(x+s)%10+u)/10)=6) :
    x=10 ∧ s=1 := by
  have hxC : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem ten_after_six_rows (x s u : Nat)
    (hs : s≤1) (hu : u≤1) (hr : (x+s)/10=0)
    (he : ((x%10+(x+s)%10)+1)%10+2+
      ((x%10+(x+s)%10+u)/10)=10) :
    (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by
  have hxC : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨
      x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem first54_six_rows (c s u : Nat)
    (hc17 : c≤17) (hs : s≤1) (hu : u≤1) (hr : (c+s)/10=1)
    (hc10 : c≠10)
    (he : (((c+1)%10+(c+s)%10)+1)%10+5+
      (((c+1)%10+(c+s)%10+u)/10)=6) :
    (c=9 ∧ s=1) ∨ (c=14 ∧ s=0 ∧ u=1) := by
  have hcC : c=9 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hcC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem three_eight_after_nine (x s u y : Nat)
    (hx12 : x≤12) (hs : s≤1) (hu : u≤1) (hr : (x+s)/10=1)
    (hy : y=3 ∨ y=8)
    (he : ((x+1)%10+(x+s)%10)%10+
      (((x+1)%10+(x+s)%10+u)/10)=y) :
    x=11 ∧ s=0 ∧ y=3 := by
  have hxC : x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  have huC : u=0 ∨ u=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;> rcases huC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem three_eight_after_fourteen (x s y : Nat)
    (hx6 : 6≤x) (hs : s≤1) (hr : (x+s)/10=0)
    (hy : y=3 ∨ y=8)
    (he : (((x+1)%10+(x+s)%10)+1)%10=y) :
    x=8 ∧ s=0 ∧ y=8 := by
  have hxC : x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsC : s=0 ∨ s=1 := by omega
  rcases hxC with rfl|rfl|rfl|rfl <;>
    rcases hsC with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem lower_five (x : Nat) (h : 6≤x+1) : 5≤x := by omega
private theorem lower_six (x : Nat) (h : 7≤x+1) : 6≤x := by omega
private theorem lower_seven (x : Nat) (h : 8≤x+1) : 7≤x := by omega
private theorem quotient_zero_upper (x s : Nat) (h : (x+s)/10=0) : x≤9 := by omega
private theorem twelve_mod (u : Nat) (hu : u≤1) :
    (12+u)/10=1 ∧ (12+u)%10=2+u := by omega
private theorem thirteen_mod (u : Nat) (hu : u≤1) :
    (13+u)/10=1 ∧ (13+u)%10=3+u := by omega
private theorem four_mod (u : Nat) (hu : u≤1) :
    (4+u)/10=0 ∧ (4+u)%10=4+u := by omega

private theorem padded_nonempty (G Y : List Nat) (i j p t : Nat)
    (h : paddedScan G i j p t=Y) : Y≠[] := by
  intro hn
  have hh := congrArg List.length h
  rw [padded_scan_length,hn,List.length_nil] at hh
  exact (by omega : G.length+1≠0) hh

private theorem same_length (X Y : List Nat) (l h i j p t u : Nat)
    (hm : paddedScan (aligned X l h) i j p t=Y++[u]) : X.length=Y.length := by
  have hh := congrArg List.length hm
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
  simp only [List.length_append,List.length_cons,List.length_nil] at hh
  omega

private theorem right_nonempty (X Y : List Nat) (hX : X≠[])
    (hLen : X.length=Y.length) : Y≠[] := by
  intro hn
  have hh : X.length=0 := by simpa only [hn,List.length_nil] using hLen
  exact hX (List.eq_nil_of_length_eq_zero hh)

private theorem head_word (W : List Nat) (n : Nat) (hn : 0<n)
    (hh : W.headD 0=n) : ∃ T, W=n::T := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x T =>
      simp only [List.headD_cons] at hh
      exact ⟨T,by simpa only [hh]⟩


private theorem seven_earlier_first_rows
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0)
    (hF : F.headD 0=7) :
    (D.headD 0=6 ∧ exitCarry D.tail.reverse 0=0 ∧
      E.headD 0=11 ∧ exitCarry E.tail.reverse 1=1) ∨
    (D.headD 0=8 ∧ exitCarry D.tail.reverse 0=1 ∧
      E.headD 0=16 ∧ exitCarry E.tail.reverse 1=0) := by
  have h56 : paddedScan (aligned D 0 0) 1 0
      (7+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.reduceAdd] using h.residual56
  have h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=F++[10] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.residual58
  have hDne := padded_nonempty (aligned C 1 1) D 1 0
    (5+exitCarry (aligned C 1 1).reverse 0) 2 h.residual54
  have hEne := right_nonempty D E hDne
    (same_length D E 0 0 1 0 (7+exitCarry (aligned D 0 0).reverse 0) 8 16 h56)
  obtain ⟨d,Dt,hD⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨e,Et,hE⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨Ft,hFword⟩ := head_word F 7 (by decide) hF
  have hDt : bounded Dt := fun x hx => h.first_bounded x
    (by rw [hD]; exact List.mem_cons_of_mem d hx)
  have hEt : bounded Et := fun x hx => h.second_bounded x
    (by rw [hE]; exact List.mem_cons_of_mem e hx)
  have hs := reverse_bit Dt 0 hDt (by decide)
  have ht := reverse_bit Et 1 hEt (by decide)
  have hd5 : 5≤d := lower_five d
    (by simpa only [hD,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (D++[10]) 6 h.first_state).1)
  have hDq : (d+exitCarry Dt.reverse 0)/10=0 := by
    simpa only [hD,List.reverse_cons,exit_append,exitCarry] using h.first_port.symm
  have hEq : (e+exitCarry Et.reverse 1)/10=1 := by
    simpa only [hE,List.reverse_cons,exit_append,exitCarry] using h.second_port.symm
  let g := d%10+(d+exitCarry Dt.reverse 0)%10
  let G := aligned Dt (d/10) 0
  have hGword : aligned D 0 0=g::G := by
    simp only [hD,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun x hx => h.image56_bounded x
    (by rw [hGword]; exact List.mem_cons_of_mem g hx)
  have hu := reverse_bit G 0 hG (by decide)
  have hGport : exitCarry (aligned D 0 0).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hGword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have heq56 : e=(g+1)%10+7+(g+exitCarry G.reverse 0)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h56
    rw [hGport,hGword,padded_scan_cons,hE,List.cons_append] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh.symm
  let j := (e+1)%10+(e+exitCarry Et.reverse 1)%10
  let J := aligned Et ((e+1)/10) 1
  have hJword : aligned E 1 1=j::J := by
    simp only [hE,aligned_cons,j,J]
  have hJ : bounded J := fun x hx => h.image58_bounded x
    (by rw [hJword]; exact List.mem_cons_of_mem j hx)
  have hv := reverse_bit J 1 hJ (by decide)
  have hJport : exitCarry (aligned E 1 1).reverse 1=
      (j+exitCarry J.reverse 1)/10 := by
    rw [hJword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have heq58 : j%10+3+(j+exitCarry J.reverse 1)/10=7 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h58
    rw [hJport,hJword,padded_scan_cons,hFword,List.cons_append] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hr := first56_58_seven d (exitCarry Dt.reverse 0)
    (exitCarry G.reverse 0) e (exitCarry Et.reverse 1)
    (exitCarry J.reverse 1) hd5 (quotient_zero_upper d _ hDq) hs hu ht hv hDq hEq
    (by simpa only [g] using heq56) (by simpa only [j] using heq58)
  simpa only [hD,hE,List.headD_cons,List.tail_cons] using hr

private theorem source_two_nonempty
    (T V : List Nat) (l h i j p t a b : Nat)
    (hm : paddedScan (aligned T l h) i j p t=a::(V++[b])) : T≠[] := by
  intro hn
  have hh := congrArg List.length hm
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
  simp only [hn,List.length_nil,List.length_cons,List.length_append] at hh
  omega


private theorem seven_six_phase58
    (E V : List Nat) (hE : bounded E) (hI : bounded (aligned E 1 1))
    (hState : Terminal16State (E++[16,16]) 8)
    (hCases : (E.headD 0=11 ∧ exitCarry E.tail.reverse 1=1) ∨
      (E.headD 0=16 ∧ exitCarry E.tail.reverse 1=0))
    (hMap : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=7::6::(V++[10])) :
    ∃ J, E=11::10::J ∧ exitCarry J.reverse 1=1 := by
  rcases hCases with h11|h16
  · obtain ⟨T,hWord⟩ := head_word E 11 (by decide) h11.1
    have hT : bounded T := fun x hx => hE x
      (by rw [hWord]; exact List.mem_cons_of_mem 11 hx)
    have hTr : exitCarry T.reverse 1=1 := by
      simpa only [hWord,List.tail_cons] using h11.2
    have hImage : aligned E 1 1=4::aligned T 1 1 := by
      rw [hWord,aligned_cons,hTr] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hG : bounded (aligned T 1 1) := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem 4 hx)
    have hg := reverse_bit (aligned T 1 1) 1 hG (by decide)
    have hPort : exitCarry (aligned E 1 1).reverse 1=0 := by
      rw [hImage,List.reverse_cons,exit_append] <;>
        simpa only [exitCarry] using (four_mod _ hg).1
    have hCut : paddedScan (aligned T 1 1) 0 1
        (4+exitCarry (aligned T 1 1).reverse 1) 4=6::(V++[10]) := by
      have hh := hMap
      rw [hPort,hImage,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceDiv,(four_mod _ hg).2] using ht
    have hTstate : Terminal16State (T++[16,16]) 3 :=
      terminal16_normal_step (T++[16,16]) 8 11
        (by simpa only [hWord,List.cons_append] using hState) (by decide) (by decide)
    have hTne := source_two_nonempty T V 1 1 0 1
      (4+exitCarry (aligned T 1 1).reverse 1) 4 6 10 hCut
    obtain ⟨x,J,hTword⟩ := List.exists_cons_of_ne_nil hTne
    have hJ : bounded J := fun y hy => hT y
      (by rw [hTword]; exact List.mem_cons_of_mem x hy)
    have hs := reverse_bit J 1 hJ (by decide)
    have hx13 : x≤13 := by
      simpa only [hTword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds (T++[16,16]) 3 hTstate).2
    have hTq : (x+exitCarry J.reverse 1)/10=1 := by
      simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
    let g := (x+1)%10+(x+exitCarry J.reverse 1)%10
    let G := aligned J ((x+1)/10) 1
    have hGword : aligned T 1 1=g::G := by simp only [hTword,aligned_cons,g,G]
    have hGt : bounded G := fun y hy => hG y
      (by rw [hGword]; exact List.mem_cons_of_mem g hy)
    have hu := reverse_bit G 1 hGt (by decide)
    have hGq : exitCarry (aligned T 1 1).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hGword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hEq : g%10+4+(g+exitCarry G.reverse 1)/10=6 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hCut
      rw [hGq,hGword,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    obtain ⟨hx10,hJr⟩ := six_after_eleven_ten x (exitCarry J.reverse 1)
      (exitCarry G.reverse 1) hx13 hs hu hTq (by simpa only [g] using hEq)
    exact ⟨J,by simpa only [hTword,hx10] using hWord,hJr⟩
  · obtain ⟨T,hWord⟩ := head_word E 16 (by decide) h16.1
    have hT : bounded T := fun x hx => hE x
      (by rw [hWord]; exact List.mem_cons_of_mem 16 hx)
    have hTr : exitCarry T.reverse 1=0 := by
      simpa only [hWord,List.tail_cons] using h16.2
    have hImage : aligned E 1 1=13::aligned T 1 1 := by
      rw [hWord,aligned_cons,hTr] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hG : bounded (aligned T 1 1) := fun x hx => hI x
      (by rw [hImage]; exact List.mem_cons_of_mem 13 hx)
    have hg := reverse_bit (aligned T 1 1) 1 hG (by decide)
    have hPort : exitCarry (aligned E 1 1).reverse 1=1 := by
      rw [hImage,List.reverse_cons,exit_append] <;>
        simpa only [exitCarry] using (thirteen_mod _ hg).1
    have hCut : paddedScan (aligned T 1 1) 1 1
        (3+exitCarry (aligned T 1 1).reverse 1) 4=6::(V++[10]) := by
      have hh := hMap
      rw [hPort,hImage,padded_scan_cons] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.add_zero,Nat.reduceDiv,(thirteen_mod _ hg).2] using ht
    have hTstate : Terminal16State (T++[16,16]) 8 :=
      terminal16_normal_step (T++[16,16]) 8 16
        (by simpa only [hWord,List.cons_append] using hState) (by decide) (by decide)
    obtain ⟨x,J,hTword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty T hTr)
    have hJ : bounded J := fun y hy => hT y
      (by rw [hTword]; exact List.mem_cons_of_mem x hy)
    have hs := reverse_bit J 1 hJ (by decide)
    have hx7 : 7≤x := lower_seven x
      (by simpa only [hTword,List.cons_append,List.headD_cons] using
        (terminal16_head_bounds (T++[16,16]) 8 hTstate).1)
    have hTq : (x+exitCarry J.reverse 1)/10=0 := by
      simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hTr
    let g := (x+1)%10+(x+exitCarry J.reverse 1)%10
    let G := aligned J ((x+1)/10) 1
    have hGword : aligned T 1 1=g::G := by simp only [hTword,aligned_cons,g,G]
    have hGt : bounded G := fun y hy => hG y
      (by rw [hGword]; exact List.mem_cons_of_mem g hy)
    have hu := reverse_bit G 1 hGt (by decide)
    have hGq : exitCarry (aligned T 1 1).reverse 1=
        (g+exitCarry G.reverse 1)/10 := by
      rw [hGword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hEq : (g+1)%10+3+(g+exitCarry G.reverse 1)/10=6 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hCut
      rw [hGq,hGword,padded_scan_cons] at hh
      simpa only [List.headD_cons,Nat.add_assoc] using hh
    exact False.elim (six_after_sixteen_false x (exitCarry J.reverse 1)
      (exitCarry G.reverse 1) hx7 hs hu hTq (by simpa only [g] using hEq))


private theorem small_bit (u : Nat) (hu : u≤1) :
    u/10=0 ∧ u%10=u := by omega
private theorem scan_nil (i j p t : Nat) :
    paddedScan [] i j p t=[t+i+p] := rfl
private theorem aligned_nil (l h : Nat) :
    N152CarrySeparation.NeutralRunInverse.aligned [] l h=[] := rfl
private theorem two_not_three_eight (d : Nat)
    (h : d=3 ∨ d=8) (hd : 2=d) : False := by rcases h with h|h <;> omega
private theorem three_not_eight (h : (3:Nat)=8) : False := by omega


structure SevenEarlierPrefixData
    (Q : Nat → List Nat) (C D E F K X R A B V W Z Cc Dd Ee : List Nat) : Prop where
  earlier : ThirteenSevenNineData Q C D E F K X R A B V W Z
  word53_tail : C=14::8::Cc
  word55_tail : D=6::8::Dd
  word57_tail : E=11::10::Ee
  bounded53_following : bounded Cc
  bounded55_following : bounded Dd
  bounded57_following : bounded Ee
  reverse53_following : exitCarry Cc.reverse 1=0
  reverse55_following : exitCarry Dd.reverse 0=0
  reverse57_following : exitCarry Ee.reverse 1=1
  state53_following : Terminal16State (Cc++[10,13]) 1
  state55_following : Terminal16State (Dd++[10]) 8
  state57_following : Terminal16State (Ee++[16,16]) 7

theorem seven_earlier_prefix
    (Q : Nat → List Nat) (C D E F K X R A B V W Z : List Nat)
    (h : ThirteenSevenNineData Q C D E F K X R A B V W Z) :
    ∃ Cc Dd Ee, SevenEarlierPrefixData Q C D E F K X R A B V W Z Cc Dd Ee := by
  have hTen := h.earlier.earlier
  have hLate := hTen.earlier
  have h52 := h.earlier.phase52
  have hRows := seven_earlier_first_rows Q C D E F K hLate h.head59
  have hEcases : (E.headD 0=11 ∧ exitCarry E.tail.reverse 1=1) ∨
      (E.headD 0=16 ∧ exitCarry E.tail.reverse 1=0) := by
    rcases hRows with h6|h8
    · exact Or.inl h6.2.2
    · exact Or.inr h8.2.2
  have h58 : paddedScan (aligned E 1 1) 0 1
      (3+exitCarry (aligned E 1 1).reverse 1) 4=7::6::(V++[10]) := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,h.word59_tail,List.cons_append]
      using hLate.residual58
  obtain ⟨Ee,hEword,hEer⟩ := seven_six_phase58 E V hLate.second_bounded
    hLate.image58_bounded (by simpa only [Nat.reduceAdd] using hLate.second_state)
    hEcases h58
  have hEhead : E.headD 0=11 := by simp only [hEword,List.headD_cons]
  have hDfirst : D.headD 0=6 ∧ exitCarry D.tail.reverse 0=0 := by
    rcases hRows with h6|h8
    · exact ⟨h6.1,h6.2.1⟩
    · exact False.elim ((by decide : ¬((16:Nat)=11)) (h8.2.2.1.symm.trans hEhead))
  obtain ⟨Dt,hDword⟩ := head_word D 6 (by decide) hDfirst.1
  have hDt : bounded Dt := fun a ha => hLate.first_bounded a
    (by rw [hDword]; exact List.mem_cons_of_mem 6 ha)
  have hDtr : exitCarry Dt.reverse 0=0 := by
    simpa only [hDword,List.tail_cons] using hDfirst.2
  have hDimage : aligned D 0 0=12::aligned Dt 0 0 := by
    rw [hDword,aligned_cons,hDtr] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDI : bounded (aligned Dt 0 0) := fun a ha => hLate.image56_bounded a
    (by rw [hDimage]; exact List.mem_cons_of_mem 12 ha)
  have hDIbit := reverse_bit (aligned Dt 0 0) 0 hDI (by decide)
  have hDport : exitCarry (aligned D 0 0).reverse 0=1 := by
    rw [hDimage,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using (twelve_mod _ hDIbit).1
  have hCut56 : paddedScan (aligned Dt 0 0) 1 0
      (2+exitCarry (aligned Dt 0 0).reverse 0) 8=10::(Ee++[16]) := by
    have hh := hLate.residual56
    rw [hDport,hDimage,padded_scan_cons,hEword] at hh
    simp only [List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.reduceAdd,Nat.reduceDiv,(twelve_mod _ hDIbit).2] using ht
  have hDtne := source_two_nonempty Dt Ee 0 0 1 0
    (2+exitCarry (aligned Dt 0 0).reverse 0) 8 10 16 hCut56
  obtain ⟨d,Dd,hDtword⟩ := List.exists_cons_of_ne_nil hDtne
  have hDd : bounded Dd := fun a ha => hDt a
    (by rw [hDtword]; exact List.mem_cons_of_mem d ha)
  have hdBit := reverse_bit Dd 0 hDd (by decide)
  have hDtq : (d+exitCarry Dd.reverse 0)/10=0 := by
    simpa only [hDtword,List.reverse_cons,exit_append,exitCarry] using hDtr
  let gd := d%10+(d+exitCarry Dd.reverse 0)%10
  let ID := aligned Dd (d/10) 0
  have hDIword : aligned Dt 0 0=gd::ID := by
    simp only [hDtword,aligned_cons,Nat.add_zero,gd,ID]
  have hID : bounded ID := fun a ha => hDI a
    (by rw [hDIword]; exact List.mem_cons_of_mem gd ha)
  have hid := reverse_bit ID 0 hID (by decide)
  have hDIport : exitCarry (aligned Dt 0 0).reverse 0=
      (gd+exitCarry ID.reverse 0)/10 := by
    rw [hDIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hSecond56 : (gd+1)%10+2+(gd+exitCarry ID.reverse 0)/10=10 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut56
    rw [hDIport,hDIword,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  have hDsecond := ten_after_six_rows d (exitCarry Dd.reverse 0)
    (exitCarry ID.reverse 0) hdBit hid hDtq (by simpa only [gd] using hSecond56)
  have hdCases : d=3 ∨ d=8 := by
    rcases hDsecond with h3|h8
    · exact Or.inl h3.1
    · exact Or.inr h8.1
  obtain ⟨c,Ct,hCword⟩ := List.exists_cons_of_ne_nil h52.nonempty_tail
  have hCt : bounded Ct := fun a ha => hLate.earlier.bounded_tail a
    (by rw [hCword]; exact List.mem_cons_of_mem c ha)
  have hcBit := reverse_bit Ct 1 hCt (by decide)
  have hc17 : c≤17 := by
    simpa only [hCword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (C++[10,13]) 7 h52.tail_state).2
  have hCq : (c+exitCarry Ct.reverse 1)/10=1 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry]
      using hLate.earlier.reverse_tail
  have hcTen : c≠10 := by
    simpa only [hCword,List.headD_cons] using hTen.phase53_tail_ne_ten
  let gc := (c+1)%10+(c+exitCarry Ct.reverse 1)%10
  let IC := aligned Ct ((c+1)/10) 1
  have hCIword : aligned C 1 1=gc::IC := by simp only [hCword,aligned_cons,gc,IC]
  have hIC : bounded IC := fun a ha => hLate.image54_bounded a
    (by rw [hCIword]; exact List.mem_cons_of_mem gc ha)
  have hic := reverse_bit IC 0 hIC (by decide)
  have hCIport : exitCarry (aligned C 1 1).reverse 0=
      (gc+exitCarry IC.reverse 0)/10 := by
    rw [hCIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst54 : (gc+1)%10+5+(gc+exitCarry IC.reverse 0)/10=6 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hLate.residual54
    rw [hCIport,hCIword,padded_scan_cons,hDword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  have hCcases := first54_six_rows c (exitCarry Ct.reverse 1)
    (exitCarry IC.reverse 0) hc17 hcBit hic hCq hcTen
    (by simpa only [gc] using hFirst54)
  rcases hCcases with h9|h14
  · have hC9word : C=9::Ct := by simpa only [h9.1] using hCword
    have hCtr : exitCarry Ct.reverse 1=1 := h9.2
    have hJ : bounded (aligned Ct 1 1) := by
      simpa only [IC,h9.1,Nat.reduceAdd,Nat.reduceDiv] using hIC
    have hJbit := reverse_bit (aligned Ct 1 1) 0 hJ (by decide)
    have hCimage : aligned C 1 1=0::aligned Ct 1 1 := by
      rw [hC9word,aligned_cons,hCtr] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hCport : exitCarry (aligned C 1 1).reverse 0=0 := by
      rw [hCimage,List.reverse_cons,exit_append] <;>
        simpa only [exitCarry,Nat.zero_add] using (small_bit _ hJbit).1
    have hCut54 : paddedScan (aligned Ct 1 1) 0 0
        (exitCarry (aligned Ct 1 1).reverse 0) 2=Dt := by
      have hh := hLate.residual54
      rw [hCport,hCimage,padded_scan_cons,hDword] at hh
      have ht := (List.cons.inj hh).2
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,(small_bit _ hJbit).2] using ht
    have hCtne : Ct≠[] := by
      intro hn
      have hh := congrArg (fun L : List Nat => L.headD 0) hCut54
      have hBad : 2=d := by
        simpa only [hn,aligned_nil,List.reverse_nil,exitCarry,scan_nil,hDtword,
          List.headD_cons,Nat.reduceAdd] using hh
      exact two_not_three_eight d hdCases hBad
    have hCtstate : Terminal16State (Ct++[10,13]) 2 :=
      terminal16_normal_step (Ct++[10,13]) 7 9
        (by simpa only [hC9word,List.cons_append] using h52.tail_state)
        (by decide) (by decide)
    obtain ⟨x,Cc,hCtword⟩ := List.exists_cons_of_ne_nil hCtne
    have hCc : bounded Cc := fun a ha => hCt a
      (by rw [hCtword]; exact List.mem_cons_of_mem x ha)
    have hs := reverse_bit Cc 1 hCc (by decide)
    have hx12 : x≤12 := by
      simpa only [hCtword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds (Ct++[10,13]) 2 hCtstate).2
    have hCtq : (x+exitCarry Cc.reverse 1)/10=1 := by
      simpa only [hCtword,List.reverse_cons,exit_append,exitCarry] using hCtr
    let g := (x+1)%10+(x+exitCarry Cc.reverse 1)%10
    let G := aligned Cc ((x+1)/10) 1
    have hJword : aligned Ct 1 1=g::G := by simp only [hCtword,aligned_cons,g,G]
    have hG : bounded G := fun a ha => hJ a
      (by rw [hJword]; exact List.mem_cons_of_mem g ha)
    have hu := reverse_bit G 0 hG (by decide)
    have hJport : exitCarry (aligned Ct 1 1).reverse 0=
        (g+exitCarry G.reverse 0)/10 := by
      rw [hJword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    have hSecond54 : g%10+(g+exitCarry G.reverse 0)/10=d := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hCut54
      rw [hJport,hJword,padded_scan_cons,hDtword] at hh
      simpa only [List.headD_cons,Nat.add_zero] using hh
    obtain ⟨hx11,hCcr,hd3⟩ := three_eight_after_nine x (exitCarry Cc.reverse 1)
      (exitCarry G.reverse 0) d hx12 hs hu hCtq hdCases
      (by simpa only [g] using hSecond54)
    have h52map : paddedScan (aligned X 1 1) 0 1
        (7+exitCarry (aligned X 1 1).reverse 1) 4=9::11::(Cc++[10]) := by
      simpa only [hC9word,hCtword,hx11,List.cons_append] using hTen.phase51.residual52
    exact False.elim (phase52_nine_eleven_zero_impossible X Cc
      hTen.phase51.bounded51 hTen.phase51.image52_bounded
      hTen.phase51.reverse51 hTen.phase51.state51 hCc hCcr h52map)
  · have hC14word : C=14::Ct := by simpa only [h14.1] using hCword
    have hCtr : exitCarry Ct.reverse 1=0 := h14.2.1
    have hJport : exitCarry (aligned Ct 1 1).reverse 0=1 := by
      simpa only [IC,h14.1,Nat.reduceAdd,Nat.reduceDiv] using h14.2.2
    have hCimage : aligned C 1 1=9::aligned Ct 1 1 := by
      rw [hC14word,aligned_cons,hCtr] <;>
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hCport : exitCarry (aligned C 1 1).reverse 0=1 := by
      rw [hCimage,List.reverse_cons,exit_append] <;>
        simp only [exitCarry,hJport,Nat.reduceAdd,Nat.reduceDiv]
    have hCut54 : paddedScan (aligned Ct 1 1) 1 0 0 2=Dt := by
      have hh := hLate.residual54
      rw [hCport,hCimage,padded_scan_cons,hDword] at hh
      have ht := (List.cons.inj hh).2
      simpa only [hJport,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using ht
    have hCtstate : Terminal16State (Ct++[10,13]) 7 :=
      terminal16_normal_step (Ct++[10,13]) 7 14
        (by simpa only [hC14word,List.cons_append] using h52.tail_state)
        (by decide) (by decide)
    obtain ⟨x,Cc,hCtword⟩ := List.exists_cons_of_ne_nil (reverse_zero_nonempty Ct hCtr)
    have hCc : bounded Cc := fun a ha => hCt a
      (by rw [hCtword]; exact List.mem_cons_of_mem x ha)
    have hs := reverse_bit Cc 1 hCc (by decide)
    have hx6 : 6≤x := lower_six x
      (by simpa only [hCtword,List.cons_append,List.headD_cons] using
        (terminal16_head_bounds (Ct++[10,13]) 7 hCtstate).1)
    have hCtq : (x+exitCarry Cc.reverse 1)/10=0 := by
      simpa only [hCtword,List.reverse_cons,exit_append,exitCarry] using hCtr
    let g := (x+1)%10+(x+exitCarry Cc.reverse 1)%10
    let G := aligned Cc ((x+1)/10) 1
    have hJword : aligned Ct 1 1=g::G := by simp only [hCtword,aligned_cons,g,G]
    have hSecond54 : (g+1)%10=d := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hCut54
      rw [hJword,padded_scan_cons,hDtword] at hh
      simpa only [List.headD_cons,Nat.add_zero] using hh
    obtain ⟨hx8,hCcr,hd8⟩ := three_eight_after_fourteen x
      (exitCarry Cc.reverse 1) d hx6 hs hCtq hdCases
      (by simpa only [g] using hSecond54)
    have hDdr : exitCarry Dd.reverse 0=0 := by
      rcases hDsecond with h3|h8
      · exact False.elim (three_not_eight (h3.1.symm.trans hd8))
      · exact h8.2
    have hCfull : C=14::8::Cc := by simpa only [hCtword,hx8] using hC14word
    have hDfull : D=6::8::Dd := by simpa only [hDtword,hd8] using hDword
    have hEe : bounded Ee := fun a ha => hLate.second_bounded a
      (by rw [hEword]; exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 10 ha))
    have hCcstate : Terminal16State (Cc++[10,13]) 1 :=
      terminal16_normal_step (Cc++[10,13]) 7 8
        (by simpa only [hCtword,hx8,List.cons_append] using hCtstate)
        (by decide) (by decide)
    have hDtstate : Terminal16State (Dt++[10]) 0 :=
      terminal16_normal_step (Dt++[10]) 6 6
        (by simpa only [hDword,List.cons_append] using hLate.first_state)
        (by decide) (by decide)
    have hDdstate : Terminal16State (Dd++[10]) 8 :=
      terminal16_normal_step (Dd++[10]) 0 8
        (by simpa only [hDtword,hd8,List.cons_append] using hDtstate)
        (by decide) (by decide)
    have hEtstate : Terminal16State ((10::Ee)++[16,16]) 3 :=
      terminal16_normal_step ((10::Ee)++[16,16]) 8 11
        (by simpa only [hEword,List.cons_append,Nat.reduceAdd] using hLate.second_state)
        (by decide) (by decide)
    have hEestate : Terminal16State (Ee++[16,16]) 7 :=
      terminal16_normal_step (Ee++[16,16]) 3 10
        (by simpa only [List.cons_append] using hEtstate)
        (by decide) (by decide)
    exact ⟨Cc,Dd,Ee,{
      earlier := h
      word53_tail := hCfull
      word55_tail := hDfull
      word57_tail := hEword
      bounded53_following := hCc
      bounded55_following := hDd
      bounded57_following := hEe
      reverse53_following := hCcr
      reverse55_following := hDdr
      reverse57_following := hEer
      state53_following := hCcstate
      state55_following := hDdstate
      state57_following := hEestate }⟩

theorem phase61_thirteen_phase59_seven_earlier_prefix
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0)
    (hF7 : F.headD 0=7) :
    ∃ X R A B V W Z Cc Dd Ee,
      SevenEarlierPrefixData Q C D E F K X R A B V W Z Cc Dd Ee := by
  obtain ⟨X,R,A,B,V,W,Z,hPrefix⟩ :=
    phase61_thirteen_phase59_seven_prefix Q C D E F K h hF7
  obtain ⟨Cc,Dd,Ee,hEarlier⟩ :=
    seven_earlier_prefix Q C D E F K X R A B V W Z hPrefix
  exact ⟨X,R,A,B,V,W,Z,Cc,Dd,Ee,hEarlier⟩

#print axioms phase52_nine_eleven_zero_impossible
#print axioms seven_earlier_prefix
#print axioms phase61_thirteen_phase59_seven_earlier_prefix
end PhaseSixtyOneThirteenEarlierSeven
end UniformCapLeftTailDynamics
