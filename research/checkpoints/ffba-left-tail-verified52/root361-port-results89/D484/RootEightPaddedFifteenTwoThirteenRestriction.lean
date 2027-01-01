import P196.UniformCapLeftTailDynamics.RootEightPaddedFifteenOnePositiveObstruction

/-! The SAME complete54/56/58 maps force the next excess13 after
the reflected following cell2. The accepted normal-step theorem supplies
the phase58 predecessor rows; the shared zero-padding obstruction removes
the source9 alternative. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PaddedFifteenOnePositiveObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedFifteenTwoThirteenRestriction

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => intro x hx; cases hx
  | cons x X =>
    intro y hy
    exact hW y (List.mem_cons_of_mem x hy)

private theorem normal_five_seven_rows (p s k d : Nat)
    (hs : s≤1) (hk : k≤1) (hd : d=5 ∨ d=7)
    (he : 2*p+1+s=d+9*k+20) :
    (p=12 ∧ s=0) ∨ (p=13 ∧ s=0) ∨
      (p=16 ∧ s=1) ∨ (p=17 ∧ s=1) := by
  have hss : s=0 ∨ s=1 := by omega
  have hks : k=0 ∨ k=1 := by omega
  rcases hd with rfl|rfl <;> rcases hss with rfl|rfl <;>
    rcases hks with rfl|rfl <;> omega

private theorem state_three_cells (x s q v k w y p : Nat)
    (hx : x≤13) (hs : s≤1) (hq : q≤1) (hv : v≤1)
    (hk : k≤1) (hw : w≤1)
    (hSource : (x+s)/10=1)
    (hExcess : ¬(x=13 ∧ s=1))
    (hY : y=(x%10+(x+s)%10)%10+6+(x%10+(x+s)%10+q)/10)
    (hTarget : (y+v)/10=1)
    (hP : p=(y%10+(y+v)%10+1)%10+7+(y%10+(y+v)%10+k)/10)
    (hRows : (p=12 ∧ w=0) ∨ (p=13 ∧ w=0) ∨
      (p=16 ∧ w=1) ∨ (p=17 ∧ w=1)) :
    (x=13 ∧ s=0 ∧ y=12) ∨
      (x=9 ∧ s=1 ∧ q=1 ∧ v=1 ∧ y=16) := by
  have hxs : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  have hvs : v=0 ∨ v=1 := by omega
  have hks : k=0 ∨ k=1 := by omega
  have hws : w=0 ∨ w=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqs with rfl|rfl <;>
    rcases hvs with rfl|rfl <;> rcases hks with rfl|rfl <;>
    rcases hws with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hY <;>
    subst y <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hSource hTarget hP ⊢ <;>
    first
    | exact Or.inl ⟨rfl,rfl,rfl⟩
    | exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩
    | exact False.elim (hExcess ⟨rfl,rfl⟩)
    | omega

private theorem twelve_image (v : Nat) (hv : v≤1) :
    (12%10+(12+v)%10)=4+v := by
  have hm : (12+v)%10=2+v := by omega
  rw [hm]
  omega

private theorem small_middle (v k : Nat) (hv : v≤1) (hk : k≤1) :
    (4+v+k)/10=0 ∧ (4+v+1)%10+7=12+v ∧
      (4+v+1)/10=0 ∧ (4+v+k)%10=4+v+k := by
  have ha : 4+v+k<10 := by omega
  have hb : 4+v+1<10 := by omega
  rw [Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt ha]
  omega

structure FifteenTwoFollowingData
    (T Y P J : List Nat) (f : Nat) : Prop where
  bounded_source : bounded T
  bounded_middle : bounded Y
  bounded_target : bounded P
  bounded_last : bounded J
  bounded_image54 : bounded (aligned T 0 1)
  bounded_image56 : bounded (aligned Y 0 0)
  bounded_image58 : bounded (aligned P 1 1)
  state_source : Terminal16State (T++[15]) 3
  reverse_source : exitCarry T.reverse 1=1
  reverse_middle : exitCarry Y.reverse 0=1
  reverse_target : exitCarry P.reverse 1=1
  nonempty_last : J≠[]
  last_rows : f=10 ∨ f=12
  full54 : paddedScan (aligned T 0 1) 0 1
    (6+exitCarry (aligned T 0 1).reverse 1) 5=Y
  full56 : paddedScan (aligned Y 0 0) 1 1
    (7+exitCarry (aligned Y 0 0).reverse 1) 8=P
  full58 : paddedScan (aligned P 1 1) 1 0
    (4+exitCarry (aligned P 1 1).reverse 0) 5=f::J

structure FifteenTwoThirteenData
    (T Y P J : List Nat) (f : Nat) : Prop where
  earlier : FifteenTwoFollowingData T Y P J f
  source_word : T=13::T.tail
  middle_word : Y=12::Y.tail
  source_tail_reverse : exitCarry T.tail.reverse 1=0
  source_tail_nonempty : T.tail≠[]
  target_word : P=(12+exitCarry Y.tail.reverse 0)::P.tail
  target_tail_reverse : exitCarry P.tail.reverse 1=0
  last_value : f=10+2*exitCarry Y.tail.reverse 0
  full54_tail : paddedScan (aligned T.tail 1 1) 0 1
    (6+exitCarry (aligned T.tail 1 1).reverse 1) 5=Y.tail
  full56_tail : paddedScan (aligned Y.tail 1 0) 0 1
    (4+exitCarry Y.tail.reverse 0+
      exitCarry (aligned Y.tail 1 0).reverse 1) 8=P.tail
  full58_tail : paddedScan (aligned P.tail 1 1) 0 0
    (5+2*exitCarry Y.tail.reverse 0+
      exitCarry (aligned P.tail 1 1).reverse 0) 5=J

theorem phase54_phase58_two_thirteen_complete
    (T Y P J : List Nat) (f : Nat)
    (h : FifteenTwoFollowingData T Y P J f) :
    FifteenTwoThirteenData T Y P J f := by
  let d := f-5
  have hd : d=5 ∨ d=7 := by
    rcases h.last_rows with hf|hf
    · exact Or.inl (by simp only [d,hf,Nat.reduceSub])
    · exact Or.inr (by simp only [d,hf,Nat.reduceSub])
  have hf : f=5+d := by
    rcases h.last_rows with hf|hf <;> simp only [d,hf,Nat.reduceSub,Nat.reduceAdd]
  have hStep : AlignedPaddedState P ((5+d)::J) 1 1 0 5 5 1 := by
    refine
      { source_bounded := h.bounded_target
        image_bounded := h.bounded_image58
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := h.reverse_target
        source_reverse_bit := by decide
        scan := ?_ }
    refine ⟨1,4+exitCarry (aligned P 1 1).reverse 0,by decide,by omega,?_⟩
    simpa only [hf] using h.full58
  have hd0 : 1≤d := by rcases hd with hd|hd <;> omega
  have hd8 : d≤8 := by rcases hd with hd|hd <;> omega
  obtain ⟨p,P0,s,k,hPword,hp,hs,hk,hEq,hPstate⟩ :=
    aligned_padded_normal_step P J 1 1 0 5 5 1 d hStep h.nonempty_last hd0 hd8
  have hProws :
      (p=12 ∧ exitCarry P0.reverse 1=0) ∨
      (p=13 ∧ exitCarry P0.reverse 1=0) ∨
      (p=16 ∧ exitCarry P0.reverse 1=1) ∨
      (p=17 ∧ exitCarry P0.reverse 1=1) := by
    have hr := normal_five_seven_rows p s k d hs hk hd
      (by simpa only [Nat.reduceMul] using hEq)
    simpa only [hPstate.source_reverse] using hr
  have hP0 : bounded P0 := hPstate.source_bounded
  have hpbit := reverse_bit P0 1 hP0 (by decide)
  have hTne : T≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (T++[15]) 3 h.state_source).2
    simp only [hn,List.nil_append,List.headD_cons] at hh
    omega
  obtain ⟨x,X,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hX : bounded X := fun z hz => h.bounded_source z
    (by rw [hTword]; exact List.mem_cons_of_mem x hz)
  have hx13 : x≤13 := by
    simpa only [hTword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (T++[15]) 3 h.state_source).2
  have hxr := reverse_bit X 1 hX (by decide)
  have hSource : (x+exitCarry X.reverse 1)/10=1 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using h.reverse_source
  have hExcess : ¬(x=13 ∧ exitCarry X.reverse 1=1) := by
    intro hx
    have hXSuffix : bounded (X++[15]) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hX z hz
      · rcases List.mem_cons.mp hz with rfl|hz
        · decide
        · cases hz
    have hState13 : Terminal16State ((3+10)::(X++[15])) 3 := by
      simpa only [hTword,hx.1,List.cons_append,Nat.reduceAdd] using h.state_source
    have hSuffix : exitCarry (X++[15]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hx.2
    exact terminal16_excess_reverse_impossible (X++[15]) 3 hState13 hXSuffix hSuffix
  let g := x%10+(x+exitCarry X.reverse 1)%10
  let G := aligned X (x/10) 1
  have hIword : aligned T 0 1=g::G := by
    simp only [hTword,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun z hz => h.bounded_image54 z
    (by rw [hIword]; exact List.mem_cons_of_mem g hz)
  have hgbit := reverse_bit G 1 hG (by decide)
  have hIreverse : exitCarry (aligned T 0 1).reverse 1=
      (g+exitCarry G.reverse 1)/10 := by
    simp only [hIword,List.reverse_cons,exit_append,exitCarry]
  have hYne : Y≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using h.reverse_middle
    exact (by decide : ¬((0:Nat)=1)) hh
  obtain ⟨y,Y0,hYword⟩ := List.exists_cons_of_ne_nil hYne
  have hY0 : bounded Y0 := fun z hz => h.bounded_middle z
    (by rw [hYword]; exact List.mem_cons_of_mem y hz)
  have hybit := reverse_bit Y0 0 hY0 (by decide)
  have hYhead : y=g%10+6+(g+exitCarry G.reverse 1)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full54
    rw [hIreverse,hIword,padded_scan_cons,hYword] at hh
    simp only [List.headD_cons,Nat.add_zero] at hh
    omega
  have hTarget : (y+exitCarry Y0.reverse 0)/10=1 := by
    simpa only [hYword,List.reverse_cons,exit_append,exitCarry] using h.reverse_middle
  let j := y%10+(y+exitCarry Y0.reverse 0)%10
  let M := aligned Y0 (y/10) 0
  have hJword : aligned Y 0 0=j::M := by
    simp only [hYword,aligned_cons,Nat.add_zero,j,M]
  have hM : bounded M := fun z hz => h.bounded_image56 z
    (by rw [hJword]; exact List.mem_cons_of_mem j hz)
  have hm := reverse_bit M 1 hM (by decide)
  have hJreverse : exitCarry (aligned Y 0 0).reverse 1=
      (j+exitCarry M.reverse 1)/10 := by
    simp only [hJword,List.reverse_cons,exit_append,exitCarry]
  have hpHead : p=(j+1)%10+7+(j+exitCarry M.reverse 1)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full56
    rw [hJreverse,hJword,padded_scan_cons,hPword] at hh
    simp only [List.headD_cons] at hh
    omega
  have hCells := state_three_cells x (exitCarry X.reverse 1)
    (exitCarry G.reverse 1) (exitCarry Y0.reverse 0)
    (exitCarry M.reverse 1) (exitCarry P0.reverse 1) y p
    hx13 hxr hgbit hybit hm hpbit hSource hExcess
    (by simpa only [g] using hYhead) hTarget
    (by simpa only [j] using hpHead) hProws
  have hGood : x=13 ∧ exitCarry X.reverse 1=0 ∧ y=12 := by
    rcases hCells with hg|hb
    · exact hg
    · have hg9 : g=9 := by
        simp only [g,hb.1,hb.2.1,Nat.reduceAdd,Nat.reduceMod]
      have hZeroMap : paddedScan G 0 1 0 5=Y0 := by
        have hh := h.full54
        rw [hIword,hYword,padded_scan_cons] at hh
        have ht := (List.cons.inj hh).2
        simpa only [hg9,hb.2.2.1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using ht
      exact False.elim (zero_padding_five_positive_reverse_impossible
        G Y0 hG hY0 hb.2.2.1 hb.2.2.2.1 hZeroMap)
  have hT13 : T=13::X := by simpa only [hGood.1] using hTword
  have hY12 : Y=12::Y0 := by simpa only [hGood.2.2] using hYword
  have hXzero : exitCarry X.reverse 1=0 := hGood.2.1
  have hXne : X≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hXzero
    exact (by decide : ¬((1:Nat)=0)) hh
  let G0 := aligned X 1 1
  have hI13 : aligned T 0 1=6::G0 := by
    simp only [hT13,aligned_cons,hXzero,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,G0]
  have hG0 : bounded G0 := fun z hz => h.bounded_image54 z
    (by rw [hI13]; exact List.mem_cons_of_mem 6 hz)
  have hg0 := reverse_bit G0 1 hG0 (by decide)
  have hTail54 : paddedScan G0 0 1 (6+exitCarry G0.reverse 1) 5=Y0 := by
    have hh := h.full54
    rw [hI13,hY12,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    have hp : (6+exitCarry G0.reverse 1)%10=6+exitCarry G0.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    simpa only [hp,Nat.add_zero,Nat.reduceDiv] using ht
  let M0 := aligned Y0 1 0
  have hJ12 : aligned Y 0 0=(4+exitCarry Y0.reverse 0)::M0 := by
    simp only [hY12,aligned_cons,Nat.add_zero,twelve_image _ hybit,
      Nat.reduceDiv,M0]
  have hM0 : bounded M0 := fun z hz => h.bounded_image56 z
    (by rw [hJ12]; exact List.mem_cons_of_mem (4+exitCarry Y0.reverse 0) hz)
  have hm0 := reverse_bit M0 1 hM0 (by decide)
  have hSmall := small_middle (exitCarry Y0.reverse 0)
    (exitCarry M0.reverse 1) hybit hm0
  have hJ12zero : exitCarry (aligned Y 0 0).reverse 1=0 := by
    simpa only [hJ12,List.reverse_cons,exit_append,exitCarry] using hSmall.1
  have hp12 : p=12+exitCarry Y0.reverse 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full56
    rw [hJ12zero,hJ12,padded_scan_cons,hPword] at hh
    simpa only [List.headD_cons,Nat.add_zero,hSmall.2.1] using hh.symm
  have hP12 : P=(12+exitCarry Y0.reverse 0)::P0 := by simpa only [hp12] using hPword
  have hP0zero : exitCarry P0.reverse 1=0 := by
    rcases hProws with hr|hr|hr|hr <;> omega
  have hTail56 : paddedScan M0 0 1
      (4+exitCarry Y0.reverse 0+exitCarry M0.reverse 1) 8=P0 := by
    have hh := h.full56
    rw [hJ12,hP12,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [hSmall.2.2.1,hSmall.2.2.2] using ht
  let N0 := aligned P0 1 1
  have hImageP : aligned P 1 1=(5+2*exitCarry Y0.reverse 0)::N0 := by
    have hm1 : (12+exitCarry Y0.reverse 0+1)%10=3+exitCarry Y0.reverse 0 := by omega
    have hm2 : (12+exitCarry Y0.reverse 0+0)%10=2+exitCarry Y0.reverse 0 := by omega
    have hd1 : (12+exitCarry Y0.reverse 0+1)/10=1 := by omega
    have hc : (12+exitCarry Y0.reverse 0+1)%10+
        (12+exitCarry Y0.reverse 0+0)%10=5+2*exitCarry Y0.reverse 0 := by
      rw [hm1,hm2]
      omega
    simp only [hP12,aligned_cons,hP0zero,hc,hd1,N0]
  have hN0 : bounded N0 := fun z hz => h.bounded_image58 z
    (by rw [hImageP]; exact List.mem_cons_of_mem (5+2*exitCarry Y0.reverse 0) hz)
  have hn0 := reverse_bit N0 0 hN0 (by decide)
  have hSmallP : 5+2*exitCarry Y0.reverse 0+exitCarry N0.reverse 0<10 := by omega
  have hPImageZero : exitCarry (aligned P 1 1).reverse 0=0 := by
    simpa only [hImageP,List.reverse_cons,exit_append,exitCarry]
      using Nat.div_eq_of_lt hSmallP
  have hPIn : 5+2*exitCarry Y0.reverse 0+1<10 := by omega
  have hF : f=10+2*exitCarry Y0.reverse 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.full58
    rw [hPImageZero,hImageP,padded_scan_cons] at hh
    simp only [List.headD_cons,Nat.add_zero,Nat.mod_eq_of_lt hPIn] at hh
    omega
  have hTail58 : paddedScan N0 0 0
      (5+2*exitCarry Y0.reverse 0+exitCarry N0.reverse 0) 5=J := by
    have hh := h.full58
    rw [hImageP,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.div_eq_of_lt hPIn,Nat.mod_eq_of_lt hSmallP] using ht
  refine
    { earlier := h
      source_word := ?_
      middle_word := ?_
      source_tail_reverse := ?_
      source_tail_nonempty := ?_
      target_word := ?_
      target_tail_reverse := ?_
      last_value := ?_
      full54_tail := ?_
      full56_tail := ?_
      full58_tail := ?_ }
  · simpa only [hT13,List.tail_cons] using hT13
  · simpa only [hY12,List.tail_cons] using hY12
  · simpa only [hT13,List.tail_cons] using hXzero
  · simpa only [hT13,List.tail_cons] using hXne
  · simpa only [hY12,hP12,List.tail_cons] using hP12
  · simpa only [hP12,List.tail_cons] using hP0zero
  · simpa only [hY12,List.tail_cons] using hF
  · simpa only [hT13,hY12,List.tail_cons,G0] using hTail54
  · simpa only [hY12,hP12,List.tail_cons,M0] using hTail56
  · simpa only [hY12,hP12,List.tail_cons,N0] using hTail58

#print axioms phase54_phase58_two_thirteen_complete
end PaddedFifteenTwoThirteenRestriction
end UniformCapLeftTailDynamics
