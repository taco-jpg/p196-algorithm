import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! SAME original38 state3 and complete original40 refine the actual42 survivors.
Every remaining source word retains its terminal state and whole scan residual.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseThirtyEightFortyOriginalZeroPullback

def preimageHead (x i r : Nat) : Nat := (x+i)%10+(x+r)%10

abbrev TargetPair (v b : Nat) : Prop :=
  (v=3 ∧ b=12) ∨ (v=8 ∧ (b=6 ∨ b=8)) ∨
    (v=9 ∧ (b=8 ∨ b=9))

abbrev MiddleRows (j v s : Nat) : Prop :=
  (j=10 ∧ v=3 ∧ s=1) ∨ (j=15 ∧ v=3 ∧ s=0) ∨
    (j=13 ∧ v=8 ∧ s=0) ∨ (j=13 ∧ v=9 ∧ s=1)

abbrev BeforeFortyRows (v b j k r : Nat) : Prop :=
  (v=9 ∧ b=8 ∧ j=13 ∧ k=9 ∧ r=1) ∨
  (v=9 ∧ b=9 ∧ j=13 ∧ k=10 ∧ r=0) ∨
  (v=9 ∧ b=9 ∧ j=13 ∧ k=14 ∧ r=1)

private theorem three_length (n m : Nat)
    (h : n+1=(m+1+1+1)+1) : n=m+3 := by omega

private theorem first_tail_length (n m : Nat)
    (h : n+1=m+3) : n=m+2 := by omega

private theorem second_tail_length (n m : Nat)
    (h : n+1=m+2) : n=m+1 := by omega

private theorem length_nonempty (W : List Nat) (n k : Nat)
    (hk : 0<k) (h : W.length=n+k) : W≠[] := by
  intro hz
  have hh := h
  simp only [hz,List.length_nil] at hh
  omega

private theorem first_row
    (a r q : Nat) (ha : a≤13) (hr : r≤1) (hq : q≤1)
    (hReverse : (a+r)/10=1)
    (hHead : (preimageHead a 0 r+1)%10+4+
      (preimageHead a 0 r+q)/10=6) :
    a=10 ∧ r=1 := by
  have has : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases has with rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [preimageHead,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem middle_rows
    (j s q v : Nat) (hj : j≤18) (hs : s≤1) (hq : q≤1)
    (hv : v=3 ∨ v=8 ∨ v=9) (hReverse : (j+s)/10=1)
    (hLo : 7≤j+1) (hHi : j≤17)
    (hExcess : j=17 → s≠1)
    (hHead : preimageHead j 1 s%10+1+(preimageHead j 1 s+q)/10=v) :
    MiddleRows j v s := by
  have hjs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨
    j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨
    j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hv with rfl|rfl|rfl
  all_goals rcases hjs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hss with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [MiddleRows,preimageHead,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem middle_coefficients (j v s q : Nat)
    (h : MiddleRows j v s) (hq : q≤1) :
    (j+1)/10=1 ∧ 7≤j ∧ j≤16 ∧
      (preimageHead j 1 s+q)%10=preimageHead j 1 s%10+q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals rcases hqs with rfl|rfl
  all_goals decide

private theorem third_rows
    (j v s b k r q : Nat)
    (hMiddle : MiddleRows j v s) (hPair : TargetPair v b)
    (hk : k≤18) (hr : r≤1) (hq : q≤1)
    (hReverse : (k+r)/10=s)
    (hLo : j-7≤k+1) (hHi : k≤j-7+10)
    (hHead : (preimageHead k 1 r+preimageHead j 1 s/10)%10+
      preimageHead j 1 s%10+(preimageHead k 1 r+q)/10=b) :
    BeforeFortyRows v b j k r := by
  have hks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨
    k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨
    k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hMiddle with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals rcases hks with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [TargetPair,BeforeFortyRows,preimageHead,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem surviving_coefficients (v b j k r : Nat)
    (h : BeforeFortyRows v b j k r) :
    v=9 ∧ j=13 ∧ (k+1)/10=1 ∧ 6≤k ∧ k≤15 := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals decide

private theorem target_firsts (v b : Nat) (h : TargetPair v b) :
    v=3 ∨ v=8 ∨ v=9 := by
  rcases h with h|h|h
  all_goals omega

private theorem middle_eight (j v s : Nat)
    (h : MiddleRows j v s) (hj : j=13) (hv : v=9) :
    s=1 ∧ preimageHead j 1 s=8 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals simp_all only [preimageHead,Nat.reduceAdd,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem one_padding (q : Nat) (hq : q≤1) :
    (1+q)%10=1+q := Nat.mod_eq_of_lt (by omega)

structure OriginalThirtyEightFortyCut
    (A T : List Nat) (v b k : Nat) (Z : List Nat) : Prop where
  source_word : A=10::13::k::Z
  target_first : v=9
  bounded_tail : bounded Z
  bounded_image : bounded (aligned Z 1 1)
  forward_tail : exitCarry Z 1=1
  tail_state : Terminal16State (Z++[16]) (k-6)
  rows : BeforeFortyRows 9 b 13 k (exitCarry Z.reverse 1)
  original_full40 : paddedScan (aligned A 0 1) 1 1
    (4+exitCarry (aligned A 0 1).reverse 1) 4=(6::v::b::T)++[10]
  full_residual :
    paddedScan (aligned Z 1 1)
      (preimageHead k 1 (exitCarry Z.reverse 1)/10) 1
      ((preimageHead k 1 (exitCarry Z.reverse 1)+
        exitCarry (aligned Z 1 1).reverse 1)%10) 4=T++[10]

theorem phase38_phase40_original_zero_pullback
    (A T : List Nat) (v b : Nat)
    (hA : bounded A) (hN : bounded (aligned A 0 1))
    (hAr : exitCarry A.reverse 1=1) (hAf : exitCarry A 0=1)
    (hState : Terminal16State (A++[16]) 3)
    (hPair : TargetPair v b)
    (hMap : paddedScan (aligned A 0 1) 1 1
      (4+exitCarry (aligned A 0 1).reverse 1) 4=(6::v::b::T)++[10]) :
    ∃ k Z, OriginalThirtyEightFortyCut A T v b k Z := by
  have hLength : A.length=T.length+3 := by
    apply three_length
    simpa only [padded_scan_length,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd] using
      congrArg List.length hMap
  have hAne : A≠[] := length_nonempty A T.length 3 (by decide) hLength
  obtain ⟨a,D,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hD : bounded D := fun n hn => hA n
    (by rw [hAword]; exact List.mem_cons_of_mem a hn)
  let r0 := exitCarry D.reverse 1
  have hr0 : r0≤1 := exit_bound D.reverse 1 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  let G0 := aligned D (a/10) 1
  have hNword0 : aligned A 0 1=preimageHead a 0 r0::G0 := by
    simpa only [hAword,G0,preimageHead,r0,Nat.add_zero] using aligned_cons a D 0 1
  have hG0 : bounded G0 := fun n hn => hN n
    (by rw [hNword0]; exact List.mem_cons_of_mem (preimageHead a 0 r0) hn)
  have hq0 : exitCarry G0.reverse 1≤1 := exit_bound G0.reverse 1 (by decide)
    (fun n hn => hG0 n (List.mem_reverse.mp hn))
  have hReverse : (a+r0)/10=1 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,r0] using hAr
  have hStateBounds := terminal16_head_bounds (A++[16]) 3 hState
  have ha13 : a≤13 := by
    simpa only [hAword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hStateBounds.2
  have hFirstHead : (preimageHead a 0 r0+1)%10+4+
      (preimageHead a 0 r0+exitCarry G0.reverse 1)/10=6 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hNword0,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  obtain ⟨ha10,hrOne⟩ := first_row a r0 (exitCarry G0.reverse 1)
    ha13 hr0 hq0 hReverse hFirstHead
  have hDrOne : exitCarry D.reverse 1=1 := hrOne
  have hNword : aligned A 0 1=1::aligned D 1 1 := by
    simpa only [hAword,ha10,hDrOne,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] using aligned_cons a D 0 1
  have hG : bounded (aligned D 1 1) := fun n hn => hN n
    (by rw [hNword]; exact List.mem_cons_of_mem 1 hn)
  have hqG : exitCarry (aligned D 1 1).reverse 1≤1 :=
    exit_bound (aligned D 1 1).reverse 1 (by decide)
      (fun n hn => hG n (List.mem_reverse.mp hn))
  have hPad1 := one_padding (exitCarry (aligned D 1 1).reverse 1) hqG
  have hCut1 : paddedScan (aligned D 1 1) 0 1
      (1+exitCarry (aligned D 1 1).reverse 1) 4=(v::b::T)++[10] := by
    have hh := congrArg List.tail hMap
    rw [hNword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hPad1] using hh
  have hDState : Terminal16State (D++[16]) 7 :=
    terminal16_normal_step (D++[16]) 3 10
      (by simpa only [hAword,ha10,List.cons_append] using hState)
      (by decide) (by decide)
  have hDLength : D.length=T.length+2 := by
    apply first_tail_length
    simpa only [hAword,List.length_cons] using hLength
  have hDne : D≠[] := length_nonempty D T.length 2 (by decide) hDLength
  obtain ⟨j,E,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hE : bounded E := fun n hn => hD n
    (by rw [hDword]; exact List.mem_cons_of_mem j hn)
  have hj : j≤18 := hD j (by rw [hDword]; exact List.mem_cons_self)
  let s := exitCarry E.reverse 1
  have hs : s≤1 := exit_bound E.reverse 1 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  let g := preimageHead j 1 s
  let I := aligned E ((j+1)/10) 1
  have hGword : aligned D 1 1=g::I := by
    simpa only [hDword,g,I,preimageHead,s] using aligned_cons j E 1 1
  have hI : bounded I := fun n hn => hG n
    (by rw [hGword]; exact List.mem_cons_of_mem g hn)
  have hqI : exitCarry I.reverse 1≤1 := exit_bound I.reverse 1 (by decide)
    (fun n hn => hI n (List.mem_reverse.mp hn))
  have hDReverse : (j+s)/10=1 := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry,s] using hDrOne
  have hDBounds := terminal16_head_bounds (D++[16]) 7 hDState
  have hjLo : 7≤j+1 := by
    simpa only [hDword,List.cons_append,List.headD_cons] using hDBounds.1
  have hjHi : j≤17 := by
    simpa only [hDword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hDBounds.2
  have hMiddleHead : g%10+1+(g+exitCarry I.reverse 1)/10=v := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut1
    simpa only [hGword,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using hh
  have hExcess : j=17 → s≠1 := by
    intro hj17 hsOne
    apply terminal16_excess_reverse_impossible (E++[16]) 7
    · simpa only [hDword,hj17,List.cons_append,Nat.reduceAdd] using hDState
    · intro n hn
      rcases List.mem_append.mp hn with he|h16
      · exact hE n he
      · have hn16 : n=16 := by simpa only [List.mem_singleton] using h16
        subst n
        decide
    · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv,s] using hsOne
  have hMiddle := middle_rows j s (exitCarry I.reverse 1) v hj hs hqI
    (target_firsts v b hPair) hDReverse hjLo hjHi hExcess hMiddleHead
  obtain ⟨hjDiv,hjNormalLo,hjNormalHi,hjPad⟩ :=
    middle_coefficients j v s (exitCarry I.reverse 1) hMiddle hqI
  have hEImage : bounded (aligned E 1 1) := by simpa only [I,hjDiv] using hI
  have hGword' : aligned D 1 1=g::aligned E 1 1 := by
    simpa only [I,hjDiv] using hGword
  have hPad2 : (g+exitCarry (aligned E 1 1).reverse 1)%10=
      g%10+exitCarry (aligned E 1 1).reverse 1 := by
    simpa only [I,hjDiv] using hjPad
  have hCut2 : paddedScan (aligned E 1 1) (g/10) 1
      (g%10+exitCarry (aligned E 1 1).reverse 1) 4=(b::T)++[10] := by
    have hh := congrArg List.tail hCut1
    rw [hGword',padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons,Nat.add_zero,hPad2] using hh
  have hEState : Terminal16State (E++[16]) (j-7) :=
    terminal16_normal_step (E++[16]) 7 j
      (by simpa only [hDword,List.cons_append] using hDState) hjNormalLo hjNormalHi
  have hELength : E.length=T.length+1 := by
    apply second_tail_length
    simpa only [hDword,List.length_cons] using hDLength
  have hEne : E≠[] := length_nonempty E T.length 1 (by decide) hELength
  obtain ⟨k,Z,hEword⟩ := List.exists_cons_of_ne_nil hEne
  have hZ : bounded Z := fun n hn => hE n
    (by rw [hEword]; exact List.mem_cons_of_mem k hn)
  have hk : k≤18 := hE k (by rw [hEword]; exact List.mem_cons_self)
  let r := exitCarry Z.reverse 1
  have hr : r≤1 := exit_bound Z.reverse 1 (by decide)
    (fun n hn => hZ n (List.mem_reverse.mp hn))
  let gk := preimageHead k 1 r
  let J := aligned Z ((k+1)/10) 1
  have hIword : aligned E 1 1=gk::J := by
    simpa only [hEword,gk,J,preimageHead,r] using aligned_cons k Z 1 1
  have hJ : bounded J := fun n hn => hEImage n
    (by rw [hIword]; exact List.mem_cons_of_mem gk hn)
  have hqJ : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hEReverse : (k+r)/10=s := by
    simp only [s,hEword,List.reverse_cons,exit_append,exitCarry,r]
  have hEBounds := terminal16_head_bounds (E++[16]) (j-7) hEState
  have hkLo : j-7≤k+1 := by
    simpa only [hEword,List.cons_append,List.headD_cons] using hEBounds.1
  have hkHi : k≤j-7+10 := by
    simpa only [hEword,List.cons_append,List.headD_cons] using hEBounds.2
  have hThirdHead : (gk+g/10)%10+g%10+(gk+exitCarry J.reverse 1)/10=b := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut2
    simpa only [hIword,padded_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hRows := third_rows j v s b k r (exitCarry J.reverse 1)
    hMiddle hPair hk hr hqJ hEReverse hkLo hkHi hThirdHead
  obtain ⟨hv9,hj13,hkDiv,hkNormalLo,hkNormalHi⟩ :=
    surviving_coefficients v b j k r hRows
  have hEight := middle_eight j v s hMiddle hj13 hv9
  have hg8 : g=8 := hEight.2
  have hState6 : Terminal16State (E++[16]) 6 := by
    simpa only [hj13,Nat.reduceSub] using hEState
  have hZState : Terminal16State (Z++[16]) (k-6) :=
    terminal16_normal_step (Z++[16]) 6 k
      (by simpa only [hEword,List.cons_append] using hState6) hkNormalLo hkNormalHi
  have hLastCut : paddedScan J ((gk+g/10)/10) 1
      ((gk+exitCarry J.reverse 1)%10) 4=T++[10] := by
    have hh := congrArg List.tail hCut2
    rw [hIword,padded_scan_cons] at hh
    simpa only [List.cons_append,List.tail_cons] using hh
  have hZf : exitCarry Z 1=1 := by
    simpa only [hAword,hDword,hEword,ha10,hj13,exitCarry,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,hkDiv] using hAf
  exact ⟨k,Z,
    { source_word := by simpa only [hDword,hEword,ha10,hj13] using hAword
      target_first := hv9
      bounded_tail := hZ
      bounded_image := by simpa only [J,hkDiv] using hJ
      forward_tail := hZf
      tail_state := hZState
      rows := by simpa only [hv9,hj13,r] using hRows
      original_full40 := hMap
      full_residual := by
        simpa only [J,hkDiv,hg8,gk,r,Nat.reduceDiv,Nat.add_zero] using hLastCut }⟩

#print axioms phase38_phase40_original_zero_pullback
end PhaseThirtyEightFortyOriginalZeroPullback
end UniformCapLeftTailDynamics
