import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The literal phase48 targets12,10 and12,14 with a zero following
reverse outlet are joined to the SAME phase50 state and map.
Every source/image carry and both terminal suffixes stay explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyEightZeroTwelveTenFourteenExclusion

private theorem reverse_bit (W : List Nat) (i : Nat)
    (hW : bounded W) (hi : i≤1) : exitCarry W.reverse i≤1 :=
  exit_bound W.reverse i hi (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem first_twelve_scalar (j q : Nat)
    (hj : j≤9) (hq : q≤1)
    (hHead : ((j+1)%10+j)%10+3+((j+1)%10+j+q)/10=12) :
    (j=4 ∨ j=9) ∧ q=0 ∧ (j+1)%10+j=9 := by
  have hjCases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨
      j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hjCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead ⊢
  all_goals (first | decide | omega)

private theorem next_ten_fourteen_scalar (j a r q n : Nat)
    (hj : j=4 ∨ j=9) (ha : a≤9) (hr : r≤1) (hq : q≤1)
    (hn : n=10 ∨ n=14)
    (hA : (a+r)/10=0)
    (hI : ((a+(j+1)/10)%10+(a+r)%10+q)/10=0)
    (hHead : ((a+(j+1)/10)%10+(a+r)%10)%10+9=n) :
    (n=10 ∧ a=0 ∧ ((j=4 ∧ r=1) ∨ (j=9 ∧ r=0))) ∨
    (n=14 ∧ a=2 ∧ ((j=4 ∧ r=1) ∨ (j=9 ∧ r=0))) := by
  have haCases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨
      a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hn with rfl|rfl <;>
    rcases hj with rfl|rfl <;>
    rcases haCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hrCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hA hI hHead ⊢
  all_goals (first | decide | omega)

/-- The full phase48 map and literal phase47 terminal state exclude
target10 and leave the exact target14 predecessor. V may be empty here. -/
theorem phase48_zero_twelve_ten_fourteen_preimage
    (K G Z : List Nat) (n : Nat)
    (hK : bounded K) (hG : bounded G) (hKne : K≠[])
    (hKr : exitCarry K.reverse 1=0)
    (hFollowing : exitCarry K.tail.reverse 1=0)
    (hImage : G=aligned K 1 1)
    (hState : Terminal16State (K++[10,13]) 2)
    (hn : n=10 ∨ n=14)
    (hMap : paddedScan G 0 0 (3+exitCarry G.reverse 0) 2=
      (12::n::Z)++[4]) :
    n=14 ∧ ∃ V : List Nat, K=4::2::V ∧ bounded V ∧
      exitCarry V.reverse 1=1 ∧
      Terminal16State (V++[10,13]) 0 ∧
      bounded (aligned V 0 1) ∧
      paddedScan (aligned V 0 1) 0 0
        (5+exitCarry (aligned V 0 1).reverse 0) 2=Z++[4] := by
  obtain ⟨j,A,hKword⟩ := List.exists_cons_of_ne_nil hKne
  have hA : bounded A := fun x hx => hK x
    (by rw [hKword]; exact List.mem_cons_of_mem j hx)
  have hAr : exitCarry A.reverse 1=0 := by
    simpa only [hKword,List.tail_cons] using hFollowing
  have hjq : j/10=0 := by
    simpa only [hKword,List.reverse_cons,exit_append,exitCarry,hAr,Nat.add_zero] using hKr
  have hj : j≤9 := by omega
  have hjMod : j%10=j := Nat.mod_eq_of_lt (by omega)
  let g := (j+1)%10+j
  let I := aligned A ((j+1)/10) 1
  have hGword : G=g::I := by
    have hh := aligned_cons j A 1 1
    have hEq := hImage.trans (congrArg (fun W : List Nat => aligned W 1 1) hKword)
    exact hEq.trans (by simpa only [hAr,Nat.add_zero,hjMod] using hh)
  have hI : bounded I := fun x hx => hG x
    (by rw [hGword]; exact List.mem_cons_of_mem g hx)
  let s := exitCarry I.reverse 0
  have hs : s≤1 := reverse_bit I 0 hI (by decide)
  have hGReverse : exitCarry G.reverse 0=(g+s)/10 := by
    rw [hGword,List.reverse_cons,exit_append]
    rfl
  have hCut :
      (g%10+3+(g+s)/10)::paddedScan I (g/10) 0 ((g+s)%10) 2=
        (12::n::Z)++[4] := by
    have hh := hMap
    rw [hGReverse,hGword,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.add_assoc] using hh
  have hTwelve : g%10+3+(g+s)/10=12 := by
    simpa only [List.cons_append,List.headD_cons] using congrArg (fun W : List Nat => W.headD 0) hCut
  have hFirst := first_twelve_scalar j s hj hs (by simpa only [g] using hTwelve)
  have hjRows : j=4 ∨ j=9 := hFirst.1
  have hsZero : s=0 := hFirst.2.1
  have hgNine : g=9 := hFirst.2.2
  have hAfter : paddedScan I 0 0 9 2=(n::Z)++[4] := by
    simpa only [hgNine,hsZero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using congrArg List.tail hCut
  have hIne : I≠[] := by
    intro hnil
    have hh := congrArg List.length hAfter
    simp only [padded_scan_length,hnil,List.length_nil,List.length_append,
      List.length_cons] at hh <;> omega
  have hAne : A≠[] := aligned_source_nonempty A I ((j+1)/10) rfl hIne
  obtain ⟨a,V,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hV : bounded V := fun x hx => hA x
    (by rw [hAword]; exact List.mem_cons_of_mem a hx)
  let r := exitCarry V.reverse 1
  have hr : r≤1 := reverse_bit V 1 hV (by decide)
  have hAPort : (a+r)/10=0 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,r] using hAr
  have ha : a≤9 := by omega
  let u := (a+(j+1)/10)%10+(a+r)%10
  let J := aligned V ((a+(j+1)/10)/10) 1
  have hIword : I=u::J := by
    have hh := aligned_cons a V ((j+1)/10) 1
    exact (congrArg (fun W : List Nat => aligned W ((j+1)/10) 1) hAword).trans hh
  have hJ : bounded J := fun x hx => hI x
    (by rw [hIword]; exact List.mem_cons_of_mem u hx)
  let q := exitCarry J.reverse 0
  have hq : q≤1 := reverse_bit J 0 hJ (by decide)
  have hIPort : (u+q)/10=0 := by
    have hh : exitCarry I.reverse 0=0 := hsZero
    simpa only [hIword,List.reverse_cons,exit_append,exitCarry,q] using hh
  have hOut : u%10+9=n := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hAfter
    simpa only [hIword,padded_scan_cons,Nat.add_zero,List.cons_append,List.headD_cons] using hh
  have hSecond := next_ten_fourteen_scalar j a r q n hjRows ha hr hq hn hAPort
    (by simpa only [u] using hIPort) (by simpa only [u] using hOut)
  have hStateK : Terminal16State (j::(A++[10,13])) 2 := by
    simpa only [hKword,List.cons_append] using hState
  have hStateA : Terminal16State (A++[10,13]) (j-2) :=
    terminal16_normal_step (A++[10,13]) 2 j hStateK (by omega) (by omega)
  have hLower : j-2≤a+1 := by
    have hh := (terminal16_head_bounds (A++[10,13]) (j-2) hStateA).1
    simpa only [hAword,List.cons_append,List.headD_cons] using hh
  have hGood : j=4 ∧ a=2 ∧ r=1 ∧ n=14 := by
    rcases hSecond with ⟨hnVal,haVal,hPorts⟩|⟨hnVal,haVal,hPorts⟩
    · rcases hPorts with ⟨hjVal,hrVal⟩|⟨hjVal,hrVal⟩ <;> omega
    · rcases hPorts with ⟨hjVal,hrVal⟩|⟨hjVal,hrVal⟩ <;> omega
  obtain ⟨hj4,ha2,hr1,hn14⟩ := hGood
  have hKshape : K=4::2::V := by
    simpa only [hj4,ha2,hAword] using hKword
  have hVr : exitCarry V.reverse 1=1 := hr1
  have hState2 : Terminal16State (2::(V++[10,13])) 2 := by
    simpa only [hAword,hj4,ha2,List.cons_append,Nat.reduceSub] using hStateA
  have hStateV : Terminal16State (V++[10,13]) 0 :=
    terminal16_normal_step (V++[10,13]) 2 2 hState2 (by decide) (by decide)
  have hIV : I=5::aligned V 0 1 := by
    simpa only [u,J,hj4,ha2,hr1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hIword
  have hVI : bounded (aligned V 0 1) := fun x hx => hI x
    (by rw [hIV]; exact List.mem_cons_of_mem 5 hx)
  have hVq := reverse_bit (aligned V 0 1) 0 hVI (by decide)
  have hMod : (5+exitCarry (aligned V 0 1).reverse 0)%10=
      5+exitCarry (aligned V 0 1).reverse 0 := Nat.mod_eq_of_lt (by omega)
  have hResidual : paddedScan (aligned V 0 1) 0 0
      (5+exitCarry (aligned V 0 1).reverse 0) 2=Z++[4] := by
    have hh := congrArg List.tail hAfter
    rw [hIV,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceDiv,hMod,List.cons_append,List.tail_cons] using hh
  exact ⟨hn14,V,hKshape,hV,hVr,hStateV,hVI,hResidual⟩

private theorem zero_state_head_scalar (v s q z k : Nat)
    (hv : v≤10) (hs : s≤1) (hq : q≤1) (hk : k≤1)
    (hV : (v+s)/10=1) (hZ : (z+k)/10=1)
    (hHead : z=(v%10+(v+s)%10)%10+5+
      (v%10+(v+s)%10+q)/10) :
    z=14 ∨ z=15 := by
  have hvCases : v=9 ∨ v=10 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hvCases with rfl|rfl <;> rcases hsCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hV hHead
  all_goals omega

private theorem zero_state_target_head (V Z : List Nat)
    (hV : bounded V) (hVI : bounded (aligned V 0 1))
    (hZ : bounded Z)
    (hVr : exitCarry V.reverse 1=1)
    (hZr : exitCarry Z.reverse 0=1)
    (hState : Terminal16State (V++[10,13]) 0)
    (hMap : paddedScan (aligned V 0 1) 0 0
      (5+exitCarry (aligned V 0 1).reverse 0) 2=Z++[4]) :
    Z.headD 0=14 ∨ Z.headD 0=15 := by
  have hZne : Z≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,List.reverse_nil,exitCarry] using hZr
    omega
  obtain ⟨z,T,hZword⟩ := List.exists_cons_of_ne_nil hZne
  have hVne : V≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,hn,hZword,
      List.length_append,List.length_cons,List.length_nil] at hh <;> omega
  obtain ⟨v,W,hVword⟩ := List.exists_cons_of_ne_nil hVne
  have hW : bounded W := fun x hx => hV x
    (by rw [hVword]; exact List.mem_cons_of_mem v hx)
  have hT : bounded T := fun x hx => hZ x
    (by rw [hZword]; exact List.mem_cons_of_mem z hx)
  have hv : v≤10 := by
    have hh := (terminal16_head_bounds (V++[10,13]) 0 hState).2
    simpa only [hVword,List.cons_append,List.headD_cons,Nat.zero_add] using hh
  let s := exitCarry W.reverse 1
  have hs : s≤1 := reverse_bit W 1 hW (by decide)
  have hVPort : (v+s)/10=1 := by
    simpa only [hVword,List.reverse_cons,exit_append,exitCarry,s] using hVr
  let g := v%10+(v+s)%10
  let J := aligned W (v/10) 1
  have hIword : aligned V 0 1=g::J := by
    have hh := aligned_cons v W 0 1
    exact (congrArg (fun P : List Nat => aligned P 0 1) hVword).trans
      (by simpa only [Nat.add_zero] using hh)
  have hJ : bounded J := fun x hx => hVI x
    (by rw [hIword]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry J.reverse 0
  have hq : q≤1 := reverse_bit J 0 hJ (by decide)
  let k := exitCarry T.reverse 0
  have hk : k≤1 := reverse_bit T 0 hT (by decide)
  have hZPort : (z+k)/10=1 := by
    simpa only [hZword,List.reverse_cons,exit_append,exitCarry,k] using hZr
  have hWhole : exitCarry (aligned V 0 1).reverse 0=(g+q)/10 := by
    rw [hIword,List.reverse_cons,exit_append]
    rfl
  have hHead : z=g%10+5+(g+q)/10 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) hMap
    rw [hWhole,hIword,padded_scan_cons] at hh
    simpa only [hZword,Nat.add_zero,Nat.add_assoc,List.cons_append,List.headD_cons] using hh.symm
  have hRows := zero_state_head_scalar v s q z k hv hs hq hk hVPort hZPort
    (by simpa only [g] using hHead)
  simpa only [hZword,List.headD_cons] using hRows

private theorem phase50_large_head_scalar (z r q x : Nat)
    (hz : z=14 ∨ z=15) (hr : r≤1) (hq : q≤1) (hx : 4≤x)
    (hHead : x=((z+1)%10+(z+r)%10+1)%10+
      ((z+1)%10+(z+r)%10+q)/10) :
    z=15 ∧ r=1 := by
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hz with rfl|rfl <;> rcases hrCases with rfl|rfl <;>
    rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hHead ⊢
  all_goals (first | decide | omega)

private theorem phase50_state_five_large_head_impossible (Z X : List Nat)
    (hZ : bounded Z) (hZI : bounded (aligned Z 1 0))
    (hState : Terminal16State (Z++[4,10]) 5)
    (hHeads : Z.headD 0=14 ∨ Z.headD 0=15)
    (hXhead : 4≤X.headD 0)
    (hMap : paddedScan (aligned Z 1 0) 1 0
      (exitCarry (aligned Z 1 0).reverse 0) 8=X++[16]) : False := by
  have hZne : Z≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hHeads <;> omega
  have hXne : X≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hXhead <;> omega
  obtain ⟨z,T,hZword⟩ := List.exists_cons_of_ne_nil hZne
  obtain ⟨x,U,hXword⟩ := List.exists_cons_of_ne_nil hXne
  have hT : bounded T := fun y hy => hZ y
    (by rw [hZword]; exact List.mem_cons_of_mem z hy)
  have hz : z=14 ∨ z=15 := by simpa only [hZword,List.headD_cons] using hHeads
  have hx : 4≤x := by simpa only [hXword,List.headD_cons] using hXhead
  let r := exitCarry T.reverse 0
  have hr : r≤1 := reverse_bit T 0 hT (by decide)
  let g := (z+1)%10+(z+r)%10
  let J := aligned T ((z+1)/10) 0
  have hIword : aligned Z 1 0=g::J :=
    (congrArg (fun P : List Nat => aligned P 1 0) hZword).trans (aligned_cons z T 1 0)
  have hJ : bounded J := fun y hy => hZI y
    (by rw [hIword]; exact List.mem_cons_of_mem g hy)
  let q := exitCarry J.reverse 0
  have hq : q≤1 := reverse_bit J 0 hJ (by decide)
  have hWhole : exitCarry (aligned Z 1 0).reverse 0=(g+q)/10 := by
    rw [hIword,List.reverse_cons,exit_append]
    rfl
  have hHead : x=(g+1)%10+(g+q)/10 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) hMap
    rw [hWhole,hIword,padded_scan_cons] at hh
    simpa only [hXword,List.cons_append,List.headD_cons] using hh.symm
  obtain ⟨hz15,hr1⟩ := phase50_large_head_scalar z r q x hz hr hq hx
    (by simpa only [g] using hHead)
  have hTReverse : exitCarry T.reverse 0=1 := hr1
  have hExcess : Terminal16State ((5+10)::(T++[4,10])) 5 := by
    simpa only [hZword,hz15,List.cons_append,Nat.reduceAdd] using hState
  have hPad : bounded (T++[4,10]) := by
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hT y hy
    · rcases List.mem_cons.mp hy with rfl|hy
      · decide
      · rcases List.mem_cons.mp hy with rfl|hy
        · decide
        · cases hy
  have hPadReverse : exitCarry (T++[4,10]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hTReverse
  exact terminal16_excess_reverse_impossible (T++[4,10]) 5 hExcess hPad hPadReverse

/-- The complete phase48 and phase50 maps exclude the remaining target14
zero-following case. All ports belong to the SAME retained source words. -/
theorem phase48_phase50_zero_twelve_fourteen_impossible
    (K G Z X : List Nat)
    (hK : bounded K) (hG : bounded G) (hKne : K≠[])
    (hKr : exitCarry K.reverse 1=0)
    (hFollowing : exitCarry K.tail.reverse 1=0)
    (hImage : G=aligned K 1 1)
    (hState : Terminal16State (K++[10,13]) 2)
    (h48 : paddedScan G 0 0 (3+exitCarry G.reverse 0) 2=
      (12::14::Z)++[4])
    (hZ : bounded Z) (hZI : bounded (aligned Z 1 0))
    (hZr : exitCarry Z.reverse 0=1)
    (hZState : Terminal16State (Z++[4,10]) 5)
    (h50 : paddedScan (aligned Z 1 0) 1 0
      (exitCarry (aligned Z 1 0).reverse 0) 8=X++[16])
    (hXhead : 4≤X.headD 0) : False := by
  obtain ⟨_,V,_,hV,hVr,hVState,hVI,hResidual⟩ :=
    phase48_zero_twelve_ten_fourteen_preimage K G Z 14 hK hG hKne
      hKr hFollowing hImage hState (Or.inr rfl) h48
  have hHeads := zero_state_target_head V Z hV hVI hZ hVr hZr hVState hResidual
  exact phase50_state_five_large_head_impossible Z X hZ hZI hZState hHeads hXhead h50

#print axioms phase48_zero_twelve_ten_fourteen_preimage
#print axioms phase48_phase50_zero_twelve_fourteen_impossible

end PhaseFortyEightZeroTwelveTenFourteenExclusion
end UniformCapLeftTailDynamics
