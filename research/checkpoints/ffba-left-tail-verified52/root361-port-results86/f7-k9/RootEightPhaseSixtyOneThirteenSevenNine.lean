import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenPhaseFiftyNineSixSeven

/-! The SAME head13 F7/K9 row has literal prefixes F=[7,6]++V,
K=[9,9]++W, R=[15,18]++Z. The actual phase61 forward outlet is retained.
Both following complete maps and literal states remain; no exclusion.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenLateRecurrence PhaseSixtyOneThirteenEarlierRows
open PhaseSixtyOneThirteenPhaseFiftyNineSixSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyOneThirteenSevenNine

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : ∃ T, W=n::T := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x T =>
    simp only [List.headD_cons] at hh
    exact ⟨T,by simpa only [hh]⟩

private theorem zero_inlet_one_nonempty (W : List Nat)
    (h : exitCarry W.reverse 1=0) : W≠[] := by
  intro hn
  have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using h
  exact (by decide : ¬((1:Nat)=0)) hh

private theorem lower_three (x : Nat) (h : 4≤x+1) : 3≤x := by omega
private theorem lower_five (x : Nat) (h : 6≤x+1) : 5≤x := by omega

private theorem fifteen_image_zero (u : Nat) (hu : u≤1)
    (h : 9+(6+(9+u)/10)=15) : u=0 := by omega

private theorem five_zero_image_nine (y t u : Nat)
    (hy5 : 5≤y) (ht : t≤1) (hu : u≤1)
    (hr : (y+t)/10=0)
    (hi : ((y+1)%10+(y+t)%10+u)/10=0) :
    y=9 ∧ t=0 ∧ u=0 := by
  have hyc : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  have htc : t=0 ∨ t=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hyc with rfl|rfl|rfl|rfl|rfl <;>
    rcases htc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr hi <;> omega

private theorem three_to_nine_six (x s u : Nat)
    (hx3 : 3≤x) (hs : s≤1) (hu : u≤1)
    (hr : (x+s)/10=0)
    (he : ((x%10+(x+s)%10)+1)%10+5+
      ((x%10+(x+s)%10+u)/10)=9) :
    x=6 ∧ s=0 := by
  have hxc : x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hxc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr he <;> omega

private theorem twelve_bit (u : Nat) (hu : u≤1) :
    (12+u)/10=1 ∧ (12+u)%10=2+u := by omega

private theorem six_not_seven (h : (6:Nat)=7) : False := by omega

structure ThirteenSevenNineData
    (Q : Nat → List Nat) (C D E F K X R A B V W Z : List Nat) : Prop where
  earlier : ThirteenPhase59SixSevenData Q C D E F K X R A B
  head59 : F.headD 0=7
  word59_tail : F=7::6::V
  word61_tail : K=9::9::W
  word63_tail : R=15::18::Z
  bounded59_following : bounded V
  bounded61_following : bounded W
  bounded63_following : bounded Z
  image59_following_bounded : bounded (aligned V 0 1)
  image61_following_bounded : bounded (aligned W 1 0)
  reverse59_following : exitCarry V.reverse 1=0
  reverse61_following : exitCarry W.reverse 0=0
  forward61_following : exitCarry W 1=0
  image61_following_reverse : exitCarry (aligned W 1 0).reverse 0=0
  nonempty59_following : V≠[]
  nonempty61_following : W≠[]
  state59_following : Terminal16State (V++[10,13]) 2
  state61_following : Terminal16State (W++[10]) 3
  residual60_following :
    paddedScan (aligned V 0 1) 1 0
      (2+exitCarry (aligned V 0 1).reverse 0) 2=W
  residual62_following :
    paddedScan (aligned W 1 0) 0 0 9 8=Z++[16]

theorem phase59_seven_phase61_nine_prefix
    (Q : Nat → List Nat) (C D E F K X R A B : List Nat)
    (h : ThirteenPhase59SixSevenData Q C D E F K X R A B)
    (hF7 : F.headD 0=7) :
    ∃ V W Z, ThirteenSevenNineData Q C D E F K X R A B V W Z := by
  have hLate := h.earlier.earlier
  have hEarly := h.earlier.head13
  have hRow : exitCarry F.tail.reverse 1=0 ∧ K.headD 0=9 ∧
      exitCarry K.tail.reverse 0=0 ∧ R.headD 0=15 := by
    rcases h.rows59_61_63 with h0|h1|h2|h3
    · exact False.elim (six_not_seven (h0.1.symm.trans hF7))
    · exact False.elim (six_not_seven (h1.1.symm.trans hF7))
    · exact False.elim (six_not_seven (h2.1.symm.trans hF7))
    · exact h3.2
  obtain ⟨T,hFword⟩ := head_word F 7 (by decide) hF7
  obtain ⟨U,hKword⟩ := head_word K 9 (by decide) hRow.2.1
  obtain ⟨S,hRword⟩ := head_word R 15 (by decide) hRow.2.2.2
  have hT : bounded T := fun z hz => hLate.third_bounded z
    (by rw [hFword]; exact List.mem_cons_of_mem 7 hz)
  have hU : bounded U := fun z hz => hLate.final_bounded z
    (by rw [hKword]; exact List.mem_cons_of_mem 9 hz)
  have hS : bounded S := fun z hz => hEarly.future.bounded63_tail z
    (by rw [hRword]; exact List.mem_cons_of_mem 15 hz)
  have hTr : exitCarry T.reverse 1=0 := by
    simpa only [hFword,List.tail_cons] using hRow.1
  have hUr : exitCarry U.reverse 0=0 := by
    simpa only [hKword,List.tail_cons] using hRow.2.2.1
  have hTstate : Terminal16State (T++[10,13]) 4 := by
    simpa only [hFword,List.headD_cons,List.tail_cons,Nat.reduceSub]
      using hEarly.state59_following
  have hUstate : Terminal16State (U++[10]) 6 := by
    simpa only [hKword,List.headD_cons,List.tail_cons,Nat.reduceSub]
      using hEarly.state61_following
  have hUne : U≠[] := by
    simpa only [hKword,List.tail_cons] using hEarly.nonempty61_following
  have hTne : T≠[] := zero_inlet_one_nonempty T hTr
  have hKforward : exitCarry K 1=0 := by
    simpa only [hEarly.word61,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
      using hEarly.future.frames61_64.forward61
  have hFimage : aligned F 1 1=15::aligned T 0 1 := by
    rw [hFword,aligned_cons,hTr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hI : bounded (aligned T 0 1) := fun z hz => hLate.image60_bounded z
    (by rw [hFimage]; exact List.mem_cons_of_mem 15 hz)
  have hCut60 : paddedScan (aligned T 0 1) 1 0
      (5+exitCarry (aligned T 0 1).reverse 0) 2=U := by
    simpa only [hFword,hKword,List.headD_cons,List.tail_cons,Nat.reduceSub]
      using hEarly.residual60_following
  have hKimage : aligned K 1 0=9::aligned U 1 0 := by
    rw [hKword,aligned_cons,hUr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hJ : bounded (aligned U 1 0) := fun z hz => hEarly.bounded61_image z
    (by rw [hKimage]; exact List.mem_cons_of_mem 9 hz)
  have hJbit := reverse_bit (aligned U 1 0) 0 hJ (by decide)
  have hKimagePort : exitCarry (aligned K 1 0).reverse 0=
      (9+exitCarry (aligned U 1 0).reverse 0)/10 := by
    rw [hKimage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst62 : 9+(6+(9+exitCarry (aligned U 1 0).reverse 0)/10)=15 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hEarly.residual62
    rw [hKimagePort,hKimage,padded_scan_cons,hRword,List.cons_append] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.reduceMod] using hh
  have hJzero : exitCarry (aligned U 1 0).reverse 0=0 :=
    fifteen_image_zero (exitCarry (aligned U 1 0).reverse 0) hJbit hFirst62
  have hCut62 : paddedScan (aligned U 1 0) 0 0 9 8=S++[16] := by
    have hh := hEarly.residual62
    rw [hKimagePort,hKimage,padded_scan_cons,hRword,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.add_zero,Nat.reduceDiv,hJzero,Nat.reduceAdd,Nat.reduceMod] using ht
  obtain ⟨u,W,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have hW : bounded W := fun z hz => hU z
    (by rw [hUshape]; exact List.mem_cons_of_mem u hz)
  have hw := reverse_bit W 0 hW (by decide)
  have hu5 : 5≤u := lower_five u
    (by simpa only [hUshape,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (U++[10]) 6 hUstate).1)
  have hUquot : (u+exitCarry W.reverse 0)/10=0 := by
    simpa only [hUshape,List.reverse_cons,exit_append,exitCarry] using hUr
  let j := (u+1)%10+(u+exitCarry W.reverse 0)%10
  let M := aligned W ((u+1)/10) 0
  have hJword : aligned U 1 0=j::M := by
    simp only [hUshape,aligned_cons,j,M]
  have hM : bounded M := fun z hz => hJ z
    (by rw [hJword]; exact List.mem_cons_of_mem j hz)
  have hm := reverse_bit M 0 hM (by decide)
  have hJquot : (j+exitCarry M.reverse 0)/10=0 := by
    simpa only [hJword,List.reverse_cons,exit_append,exitCarry] using hJzero
  obtain ⟨hu9,hWr,hMr⟩ := five_zero_image_nine u (exitCarry W.reverse 0)
    (exitCarry M.reverse 0) hu5 hw hm hUquot (by simpa only [j] using hJquot)
  have hUword : U=9::W := by simpa only [hu9] using hUshape
  have hMword : M=aligned W 1 0 := by simp only [M,hu9,Nat.reduceAdd,Nat.reduceDiv]
  have hMbound : bounded (aligned W 1 0) := by simpa only [hMword] using hM
  have hMzero : exitCarry (aligned W 1 0).reverse 0=0 := by
    simpa only [hMword] using hMr
  have hJnine : aligned U 1 0=9::aligned W 1 0 := by
    rw [hUword,aligned_cons,hWr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hWforward : exitCarry W 1=0 := by
    simpa only [hKword,hUword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKforward
  have hWne : W≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,exitCarry] using hWforward
    exact (by decide : ¬((1:Nat)=0)) hh
  have hWstate : Terminal16State (W++[10]) 3 :=
    terminal16_normal_step (W++[10]) 6 9
      (by simpa only [hUword,List.cons_append] using hUstate) (by decide) (by decide)
  obtain ⟨x,V,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hV : bounded V := fun z hz => hT z
    (by rw [hTshape]; exact List.mem_cons_of_mem x hz)
  have hv := reverse_bit V 1 hV (by decide)
  have hx3 : 3≤x := lower_three x
    (by simpa only [hTshape,List.cons_append,List.headD_cons] using
      (terminal16_head_bounds (T++[10,13]) 4 hTstate).1)
  have hTquot : (x+exitCarry V.reverse 1)/10=0 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  let g := x%10+(x+exitCarry V.reverse 1)%10
  let G := aligned V (x/10) 1
  have hIword : aligned T 0 1=g::G := by
    simp only [hTshape,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun z hz => hI z
    (by rw [hIword]; exact List.mem_cons_of_mem g hz)
  have hg := reverse_bit G 0 hG (by decide)
  have hIport : exitCarry (aligned T 0 1).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hIword,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst60 : (g+1)%10+5+(g+exitCarry G.reverse 0)/10=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut60
    rw [hIport,hIword,padded_scan_cons,hUword] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  obtain ⟨hx6,hVr⟩ := three_to_nine_six x (exitCarry V.reverse 1)
    (exitCarry G.reverse 0) hx3 hv hg hTquot (by simpa only [g] using hFirst60)
  have hTword : T=6::V := by simpa only [hx6] using hTshape
  have hGword : G=aligned V 0 1 := by simp only [G,hx6,Nat.reduceDiv]
  have hGbound : bounded (aligned V 0 1) := by simpa only [hGword] using hG
  have hGbit := reverse_bit (aligned V 0 1) 0 hGbound (by decide)
  have hItwelve : aligned T 0 1=12::aligned V 0 1 := by
    rw [hTword,aligned_cons,hVr] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hIone : exitCarry (aligned T 0 1).reverse 0=1 := by
    rw [hItwelve,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using (twelve_bit (exitCarry (aligned V 0 1).reverse 0) hGbit).1
  have hNext60 : paddedScan (aligned V 0 1) 1 0
      (2+exitCarry (aligned V 0 1).reverse 0) 2=W := by
    have hh := hCut60
    rw [hIone,hItwelve,padded_scan_cons,hUword] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.reduceAdd,Nat.reduceDiv,
      (twelve_bit (exitCarry (aligned V 0 1).reverse 0) hGbit).2] using ht
  have hVstate : Terminal16State (V++[10,13]) 2 :=
    terminal16_normal_step (V++[10,13]) 4 6
      (by simpa only [hTword,List.cons_append] using hTstate) (by decide) (by decide)
  have hVne := zero_inlet_one_nonempty V hVr
  have hSfull : 18::paddedScan (aligned W 1 0) 0 0 9 8=S++[16] := by
    simpa only [hJnine,padded_scan_cons,hMzero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hCut62
  have hSne : S≠[] := by
    intro hn
    have hh := congrArg (fun L : List Nat => L.headD 0) hSfull
    have hBad : (18:Nat)=16 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hh
    exact (by decide : ¬((18:Nat)=16)) hBad
  obtain ⟨z,Z,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hSZ : 18::paddedScan (aligned W 1 0) 0 0 9 8=z::(Z++[16]) := by
    simpa only [hSshape,List.cons_append] using hSfull
  have hz18 : z=18 := (List.cons.inj hSZ).1.symm
  have hSword : S=18::Z := by simpa only [hz18] using hSshape
  have hZ : bounded Z := fun y hy => hS y
    (by rw [hSword]; exact List.mem_cons_of_mem 18 hy)
  have hNext62 : paddedScan (aligned W 1 0) 0 0 9 8=Z++[16] :=
    (List.cons.inj hSZ).2
  exact ⟨V,W,Z,{
    earlier := h
    head59 := hF7
    word59_tail := by simpa only [hTword] using hFword
    word61_tail := by simpa only [hUword] using hKword
    word63_tail := by simpa only [hSword] using hRword
    bounded59_following := hV
    bounded61_following := hW
    bounded63_following := hZ
    image59_following_bounded := hGbound
    image61_following_bounded := hMbound
    reverse59_following := hVr
    reverse61_following := hWr
    forward61_following := hWforward
    image61_following_reverse := hMzero
    nonempty59_following := hVne
    nonempty61_following := hWne
    state59_following := hVstate
    state61_following := hWstate
    residual60_following := hNext60
    residual62_following := hNext62 }⟩

theorem phase61_thirteen_phase59_seven_prefix
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0)
    (hF7 : F.headD 0=7) :
    ∃ X R A B V W Z, ThirteenSevenNineData Q C D E F K X R A B V W Z := by
  obtain ⟨X,R,A,B,hCut⟩ := phase61_thirteen_phase59_six_seven Q C D E F K h
  obtain ⟨V,W,Z,hResult⟩ := phase59_seven_phase61_nine_prefix
    Q C D E F K X R A B hCut hF7
  exact ⟨X,R,A,B,V,W,Z,hResult⟩

#print axioms phase59_seven_phase61_nine_prefix
#print axioms phase61_thirteen_phase59_seven_prefix
end PhaseSixtyOneThirteenSevenNine
end UniformCapLeftTailDynamics
