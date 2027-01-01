import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME reflected54/56 maps exclude a following source cell1 in
the last15 branch. The zero-padding step reuses the accepted full phase38
obstruction through its exact two-marker embedding. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseThirtyEightZeroScanReverseObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedFifteenOnePositiveObstruction

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem exit_mono (W : List Nat) (c d : Nat) (h : c≤d) :
    exitCarry W c≤exitCarry W d := by
  induction W generalizing c d with
  | nil => exact h
  | cons x W ih =>
    change exitCarry W ((x+c)/10)≤exitCarry W ((x+d)/10)
    exact ih _ _ (by omega)

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => intro x hx; cases hx
  | cons x X =>
    intro y hy
    exact hW y (List.mem_cons_of_mem x hy)

/-- Both ports refer to the complete words. The marker pair15,8 converts
the reflected inlet1 into the accepted phase38 inlet0 contract. -/
theorem zero_padding_five_positive_reverse_impossible
    (G Y : List Nat) (hG : bounded G) (hY : bounded Y)
    (hGr : exitCarry G.reverse 1=1)
    (hYr : exitCarry Y.reverse 0=1)
    (hMap : paddedScan G 0 1 0 5=Y) : False := by
  have hYone : exitCarry Y.reverse 1=1 := by
    have hm := exit_mono Y.reverse 0 1 (by decide)
    have hb := reverse_bit Y 1 hY (by decide)
    omega
  have hA : bounded (G++[15,8]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hG x hx
    · rcases List.mem_cons.mp hx with rfl|hx
      · decide
      · rcases List.mem_cons.mp hx with rfl|hx
        · decide
        · cases hx
  have hWhole : phase38Scan (G++[15,8]) 0 0=Y++[14,16] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,hMap] using
      phase38_padded_two_tail_embedding G 0 1 0 5 hG
        (by decide) (by decide) (by decide)
  have hImage : bounded (phase38Scan (G++[15,8]) 0 0) := by
    rw [hWhole]
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hY x hx
    · rcases List.mem_cons.mp hx with rfl|hx
      · decide
      · rcases List.mem_cons.mp hx with rfl|hx
        · decide
        · cases hx
  have hAr : exitCarry (G++[15,8]).reverse 0=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hGr
  have hIr : exitCarry (phase38Scan (G++[15,8]) 0 0).reverse 1=1 := by
    simpa only [hWhole,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hYone
  exact phase38_zero_scan_reverse_one_impossible (G++[15,8]) hA hImage hAr hIr

private theorem first_image (b q : Nat) (hb : b≤1) (hq : q≤1) :
    (3+b+q)/10=0 ∧ (3+b+1)%10+1=5+b ∧
    (3+b+1)/10=0 ∧ (3+b+q)%10=3+b+q := by
  have h0 : 3+b+q<10 := by omega
  have h1 : 3+b+1<10 := by omega
  rw [Nat.div_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.div_eq_of_lt h1,
    Nat.mod_eq_of_lt h0]
  omega

private theorem second_image (b s q : Nat)
    (hb : b≤1) (hs : s≤1) (hq : q≤1) :
    (5+b)%10+(5+b+s)%10=10+2*b+s ∧
    (10+2*b+s+q)/10=1 ∧
    (10+2*b+s)%10+9=9+2*b+s := by
  have h0 : 5+b<10 := by omega
  have h1 : 5+b+s<10 := by omega
  have hm : (10+2*b+s)%10=2*b+s := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,hm]
  omega

private theorem first_outputs (b s n : Nat)
    (hb : b≤1) (hs : s≤1) (hn : n=12 ∨ n=16)
    (h : n=9+2*b+s) : b=1 ∧ s=1 ∧ n=12 := by
  rcases hn with hn|hn <;> omega

private theorem state_two_cell (x s q v : Nat)
    (hx : x≤12) (hs : s≤1) (hq : q≤1) (hv : v≤1)
    (hr : (x+s)/10=1)
    (hExcess : ¬(x=12 ∧ s=1))
    (hTarget :
      (((x%10+(x+s)%10)%10+4+(x%10+(x+s)%10+q)/10)+v)/10=1) :
    x=9 ∧ s=1 := by
  have hxs : x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  have hvs : v=0 ∨ v=1 := by omega
  rcases hxs with rfl|rfl|rfl|rfl <;>
    rcases hss with rfl|rfl <;> rcases hqs with rfl|rfl <;>
    rcases hvs with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr hTarget ⊢ <;>
    first | exact ⟨rfl,rfl⟩ | exact False.elim (hExcess ⟨rfl,rfl⟩) | omega

private theorem nine_bit (q : Nat) (hq : q≤1) :
    (9+q)/10=q := by omega

private theorem thirteen_image (q r : Nat) (hq : q≤1) (hr : r≤1) :
    (13+q)%10+(13+q+r)%10=6+2*q+r ∧ (13+q)/10=1 := by
  have h0 : (13+q)%10=3+q := by omega
  have h1 : (13+q+r)%10=3+q+r := by omega
  rw [h0,h1]
  omega

private theorem following_cells (q r k v : Nat)
    (hq : q≤1) (hr : r≤1) (hk : k≤1) (hv : v≤1)
    (hTarget :
      (((6+2*q+r+1)%10+3+(6+2*q+r+k)/10)+v)/10=0) :
    q=1 ∧ r=1 := by
  have hqs : q=0 ∨ q=1 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hks : k=0 ∨ k=1 := by omega
  have hvs : v=0 ∨ v=1 := by omega
  rcases hqs with rfl|rfl <;> rcases hrs with rfl|rfl <;>
    rcases hks with rfl|rfl <;> rcases hvs with rfl|rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hTarget ⊢ <;>
    first | exact ⟨rfl,rfl⟩ | omega

theorem state_two_one_following_two_maps_impossible
    (T U P : List Nat) (n : Nat)
    (hT : bounded T) (hU : bounded U) (hP : bounded P)
    (hI : bounded (aligned (1::T) 1 1))
    (hJ : bounded (aligned U 0 0))
    (hState : Terminal16State (T++[15]) 2)
    (hRows : (n=12 ∧ exitCarry P.reverse 1=0) ∨
      (n=16 ∧ exitCarry P.reverse 1=1))
    (hMap54 : paddedScan (aligned (1::T) 1 1) 1 1
      (1+exitCarry (aligned (1::T) 1 1).reverse 1) 5=U)
    (hMap56 : paddedScan (aligned U 0 0) 0 1
      (8+exitCarry (aligned U 0 0).reverse 1) 8=n::P) : False := by
  let b := exitCarry T.reverse 1
  let I := aligned T 0 1
  let U0 := U.tail
  have hb := reverse_bit T 1 hT (by decide)
  have hImageV : aligned (1::T) 1 1=(3+b)::I := by
    have hWhole := aligned_cons 1 T 1 1
    change aligned (1::T) 1 1=((1+1)%10+(1+b)%10)::I at hWhole
    have hm : (1+b)%10=1+b := Nat.mod_eq_of_lt (by omega)
    have he : 2+(1+b)=3+b := by omega
    have hCoeff : (1+1)%10+(1+b)%10=3+b := by
      simpa only [Nat.reduceAdd,Nat.reduceMod,hm] using he
    exact hWhole.trans (congrArg (fun z : Nat => z::I) hCoeff)
  have hI0 : bounded I := fun x hx => hI x
    (by rw [hImageV]; exact List.mem_cons_of_mem (3+b) hx)
  have hq := reverse_bit I 1 hI0 (by decide)
  obtain ⟨hVzero,hVhead,hVnext,hVpad⟩ :=
    first_image b (exitCarry I.reverse 1) hb hq
  have hImageVzero : exitCarry (aligned (1::T) 1 1).reverse 1=0 := by
    rw [hImageV,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using hVzero
  have hUhead : U.headD 0=5+b := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap54
    rw [hImageVzero,hImageV,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,hVhead] using hh.symm
  have hUword : U=(5+b)::U0 := head_word U (5+b) (by omega) hUhead
  have hU0 : bounded U0 := tail_bounded U hU
  have hs := reverse_bit U0 0 hU0 (by decide)
  let J := aligned U0 0 0
  have hImageU : aligned U 0 0=(10+2*b+exitCarry U0.reverse 0)::J := by
    have hCell := (second_image b (exitCarry U0.reverse 0) 0 hb hs (by decide)).1
    have hd : (5+b+0)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [hUword,aligned_cons,Nat.add_zero,hd,hCell,J] 
  have hJ0 : bounded J := fun x hx => hJ x
    (by rw [hImageU]; exact List.mem_cons_of_mem (10+2*b+exitCarry U0.reverse 0) hx)
  have hj := reverse_bit J 1 hJ0 (by decide)
  have hSecond := second_image b (exitCarry U0.reverse 0)
    (exitCarry J.reverse 1) hb hs hj
  have hImageUone : exitCarry (aligned U 0 0).reverse 1=1 := by
    rw [hImageU,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using hSecond.2.1
  have hNhead : n=9+2*b+exitCarry U0.reverse 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap56
    rw [hImageUone,hImageU,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.reduceAdd,hSecond.2.2] using hh.symm
  have hn : n=12 ∨ n=16 := hRows.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  obtain ⟨hbOne,hsOne,hn12⟩ := first_outputs b (exitCarry U0.reverse 0) n hb hs hn hNhead
  have hPzero : exitCarry P.reverse 1=0 := by
    rcases hRows with h12|h16
    · exact h12.2
    · omega
  have hU6 : U=6::U0 := by simpa only [hbOne,Nat.reduceAdd] using hUword
  have hTail54 : paddedScan I 0 1 (4+exitCarry I.reverse 1) 5=U0 := by
    have hh := hMap54
    rw [hImageVzero,hImageV,hU6,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    have hp : (3+b+exitCarry I.reverse 1)%10=4+exitCarry I.reverse 1 := by
      simpa only [hbOne,Nat.reduceAdd] using hVpad
    rw [hp] at ht
    simpa only [hVnext] using ht
  have hTail56 : paddedScan J 1 1 (3+exitCarry J.reverse 1) 8=P := by
    have hh := hMap56
    rw [hImageUone,hImageU,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    have hp : (10+2*b+exitCarry U0.reverse 0+exitCarry J.reverse 1)%10=
        3+exitCarry J.reverse 1 := by
      rw [hbOne,hsOne]
      omega
    rw [hp] at ht
    simpa only [hbOne,hsOne,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using ht
  have hTne : T≠[] := by
    intro ht
    have hh := (terminal16_head_bounds (T++[15]) 2 hState).2
    simp only [ht,List.nil_append,List.headD_cons] at hh
    omega
  obtain ⟨x,X,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hX : bounded X := fun z hz => hT z
    (by rw [hTword]; exact List.mem_cons_of_mem x hz)
  have hx12 : x≤12 := by
    simpa only [hTword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (T++[15]) 2 hState).2
  have hxr := reverse_bit X 1 hX (by decide)
  have hTquot : (x+exitCarry X.reverse 1)/10=1 := by
    change exitCarry T.reverse 1=1 at hbOne
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hbOne
  have hExcess : ¬(x=12 ∧ exitCarry X.reverse 1=1) := by
    intro hx
    have hXSuffix : bounded (X++[15]) := by
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact hX y hy
      · rcases List.mem_cons.mp hy with rfl|hy
        · decide
        · cases hy
    have hState12 : Terminal16State ((2+10)::(X++[15])) 2 := by
      simpa only [hTword,hx.1,List.cons_append,Nat.reduceAdd] using hState
    have hSuffixReverse : exitCarry (X++[15]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hx.2
    exact terminal16_excess_reverse_impossible (X++[15]) 2
      hState12 hXSuffix hSuffixReverse
  let g := x%10+(x+exitCarry X.reverse 1)%10
  let G := aligned X (x/10) 1
  have hIword : I=g::G := by
    simp only [I,hTword,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun z hz => hI0 z
    (by rw [hIword]; exact List.mem_cons_of_mem g hz)
  have hgbit := reverse_bit G 1 hG (by decide)
  have hU0ne : U0≠[] := by
    intro hn0
    have hh : (0:Nat)=1 := by simpa only [hn0,List.reverse_nil,exitCarry] using hsOne
    exact (by decide : ¬((0:Nat)=1)) hh
  obtain ⟨y,Y,hU0word⟩ := List.exists_cons_of_ne_nil hU0ne
  have hY : bounded Y := fun z hz => hU0 z
    (by rw [hU0word]; exact List.mem_cons_of_mem y hz)
  have hybit := reverse_bit Y 0 hY (by decide)
  have hIreverse : exitCarry I.reverse 1=(g+exitCarry G.reverse 1)/10 := by
    simp only [hIword,List.reverse_cons,exit_append,exitCarry]
  have hYhead : y=g%10+4+(g+exitCarry G.reverse 1)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail54
    rw [hIreverse,hIword,padded_scan_cons,hU0word] at hh
    simp only [List.headD_cons,Nat.add_zero] at hh
    omega
  have hTargetQuot : (y+exitCarry Y.reverse 0)/10=1 := by
    simpa only [hU0word,List.reverse_cons,exit_append,exitCarry] using hsOne
  have hCell := state_two_cell x (exitCarry X.reverse 1)
    (exitCarry G.reverse 1) (exitCarry Y.reverse 0)
    hx12 hxr hgbit hybit hTquot hExcess
    (by simpa only [hYhead,g] using hTargetQuot)
  have hx9 : x=9 := hCell.1
  have hXone : exitCarry X.reverse 1=1 := hCell.2
  have hg9 : g=9 := by simp only [g,hx9,hXone,Nat.reduceAdd,Nat.reduceMod]
  have hy : y=13+exitCarry G.reverse 1 := by
    rw [hg9] at hYhead
    have h9 := nine_bit (exitCarry G.reverse 1) hgbit
    simpa only [Nat.reduceMod,Nat.reduceAdd,h9] using hYhead
  let M := aligned Y 1 0
  have hJword : J=(6+2*exitCarry G.reverse 1+exitCarry Y.reverse 0)::M := by
    have hThirteen := thirteen_image (exitCarry G.reverse 1)
      (exitCarry Y.reverse 0) hgbit hybit
    simp only [J,hU0word,hy,aligned_cons,Nat.add_zero,hThirteen.1,hThirteen.2,M]
  have hM : bounded M := fun z hz => hJ0 z
    (by rw [hJword]; exact List.mem_cons_of_mem
      (6+2*exitCarry G.reverse 1+exitCarry Y.reverse 0) hz)
  have hm := reverse_bit M 1 hM (by decide)
  have hPne : P≠[] := by
    intro hp
    have hh : (1:Nat)=0 := by simpa only [hp,List.reverse_nil,exitCarry] using hPzero
    exact (by decide : ¬((1:Nat)=0)) hh
  obtain ⟨p,P0,hPword⟩ := List.exists_cons_of_ne_nil hPne
  have hP0 : bounded P0 := fun z hz => hP z
    (by rw [hPword]; exact List.mem_cons_of_mem p hz)
  have hpbit := reverse_bit P0 1 hP0 (by decide)
  have hJreverse : exitCarry J.reverse 1=
      (6+2*exitCarry G.reverse 1+exitCarry Y.reverse 0+exitCarry M.reverse 1)/10 := by
    simp only [hJword,List.reverse_cons,exit_append,exitCarry]
  have hpHead :
      p=(6+2*exitCarry G.reverse 1+exitCarry Y.reverse 0+1)%10+3+
        (6+2*exitCarry G.reverse 1+exitCarry Y.reverse 0+exitCarry M.reverse 1)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail56
    rw [hJreverse,hJword,padded_scan_cons,hPword] at hh
    simp only [List.headD_cons] at hh
    omega
  have hPquot : (p+exitCarry P0.reverse 1)/10=0 := by
    simpa only [hPword,List.reverse_cons,exit_append,exitCarry] using hPzero
  obtain ⟨hGone,hYone⟩ := following_cells (exitCarry G.reverse 1)
    (exitCarry Y.reverse 0) (exitCarry M.reverse 1) (exitCarry P0.reverse 1)
    hgbit hybit hm hpbit (by simpa only [hpHead] using hPquot)
  have hFinal : paddedScan G 0 1 0 5=Y := by
    have hh := hTail54
    rw [hIword,hU0word,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [hg9,hGone,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using ht
  exact zero_padding_five_positive_reverse_impossible G Y hG hY hGone hYone hFinal

#print axioms zero_padding_five_positive_reverse_impossible
#print axioms state_two_one_following_two_maps_impossible

end PaddedFifteenOnePositiveObstruction
end UniformCapLeftTailDynamics
