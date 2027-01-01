import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME original36 state and complete original38 map refine the
actual phase37 source. Every final tail and full residual is retained.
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
namespace PhaseThirtySixThirtyEightOriginalZeroPullback

def sourceHead (x r : Nat) : Nat := x%10+(x+r)%10

abbrev FirstRows (a r : Nat) : Prop :=
  (a=1 ∧ r=1) ∨ (a=6 ∧ r=0)

abbrev FinalRows (c r : Nat) : Prop :=
  (c=3 ∧ r=0) ∨ (c=7 ∧ r=1)

private theorem three_length (n m : Nat)
    (h : n+1=m+1+1+1+1) : n=m+3 := by omega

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

private theorem first_rows (a r q : Nat)
    (ha : a≤11) (hr : r≤1) (hq : q≤1)
    (hReverse : (a+r)/10=0)
    (hHead : (sourceHead a r+1)%10+2+(sourceHead a r+q)/10=6) :
    FirstRows a r := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
    a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases has with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [FirstRows,sourceHead,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem first_coefficients (a r q : Nat)
    (h : FirstRows a r) (hq : q≤1) :
    a/10=0 ∧ 1≤a ∧ a≤10 ∧
      (sourceHead a r+q)%10=sourceHead a r%10+q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals rcases hqs with rfl|rfl
  all_goals decide

private theorem second_row (a r b s q : Nat)
    (hFirst : FirstRows a r) (hb : b≤18)
    (hs : s≤1) (hq : q≤1) (hReverse : (b+s)/10=r)
    (hLo : a-1≤b+1) (hHi : b≤a-1+10)
    (hHead : (sourceHead b s+(sourceHead a r+1)/10)%10+
      sourceHead a r%10+(sourceHead b s+q)/10=10) :
    a=6 ∧ r=0 ∧ b=8 ∧ s=0 := by
  have hbs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨
    b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨
    b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hss : s=0 ∨ s=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hFirst with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hss with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [sourceHead,Nat.reduceAdd,Nat.reduceSub,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem third_row (c r q : Nat)
    (hc : c≤13) (hr : r≤1) (hq : q≤1)
    (hReverse : (c+r)/10=0)
    (hHead : (sourceHead c r+1)%10+6+(sourceHead c r+q)/10=13) :
    FinalRows c r := by
  have hcs : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨
    c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hrs with rfl|rfl
  all_goals rcases hqs with rfl|rfl
  all_goals simp_all only [FinalRows,sourceHead,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod]
  all_goals (first | decide | omega)

private theorem final_coefficients (c r : Nat) (h : FinalRows c r) :
    c/10=0 ∧ 3≤c ∧ c≤12 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals decide

private theorem padding_six (q : Nat) (hq : q≤1) :
    (16+q)%10=6+q := by
  have hqs : q=0 ∨ q=1 := by omega
  rcases hqs with rfl|rfl
  all_goals decide

structure OriginalThirtySixThirtyEightCut
    (S Z : List Nat) (k c : Nat) (D : List Nat) : Prop where
  source_word : S=6::8::c::D
  bounded_tail : bounded D
  bounded_image : bounded (aligned D 0 0)
  forward_tail : exitCarry D 0=0
  tail_state : Terminal16State (D++[4,10]) (c-3)
  rows : FinalRows c (exitCarry D.reverse 0)
  original_full38 : paddedScan (aligned S 0 0) 1 0
    (2+exitCarry (aligned S 0 0).reverse 0) 8=6::10::13::k::Z
  full_residual :
    paddedScan (aligned D 0 0)
      ((sourceHead c (exitCarry D.reverse 0)+1)/10) 0
      ((sourceHead c (exitCarry D.reverse 0)+
        exitCarry (aligned D 0 0).reverse 0)%10) 8=k::Z

theorem phase36_phase38_original_zero_pullback
    (S Z : List Nat) (k : Nat)
    (hS : bounded S) (hI : bounded (aligned S 0 0))
    (hSr : exitCarry S.reverse 0=0) (hSf : exitCarry S 0=0)
    (hState : Terminal16State (S++[4,10]) 1)
    (hMap : paddedScan (aligned S 0 0) 1 0
      (2+exitCarry (aligned S 0 0).reverse 0) 8=6::10::13::k::Z) :
    ∃ c D, OriginalThirtySixThirtyEightCut S Z k c D := by
  have hLength : S.length=Z.length+3 := by
    apply three_length
    simpa only [padded_scan_length,aligned_length,List.length_cons] using
      congrArg List.length hMap
  have hSne : S≠[] := length_nonempty S Z.length 3 (by decide) hLength
  obtain ⟨a,B,hSword⟩ := List.exists_cons_of_ne_nil hSne
  have hB : bounded B := fun n hn => hS n
    (by rw [hSword]; exact List.mem_cons_of_mem a hn)
  let r := exitCarry B.reverse 0
  have hr : r≤1 := exit_bound B.reverse 0 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  let G := aligned B (a/10) 0
  let g := sourceHead a r
  have hIword : aligned S 0 0=g::G := by
    simpa only [hSword,g,G,sourceHead,r,Nat.add_zero] using aligned_cons a B 0 0
  have hG : bounded G := fun n hn => hI n
    (by rw [hIword]; exact List.mem_cons_of_mem g hn)
  have hqG : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hSReverse : (a+r)/10=0 := by
    simpa only [hSword,List.reverse_cons,exit_append,exitCarry,r] using hSr
  have hBounds := terminal16_head_bounds (S++[4,10]) 1 hState
  have ha : a≤11 := by
    simpa only [hSword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBounds.2
  have hHead : (g+1)%10+2+(g+exitCarry G.reverse 0)/10=6 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hIword,padded_scan_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hFirst := first_rows a r (exitCarry G.reverse 0) ha hr hqG hSReverse hHead
  obtain ⟨haDiv,haLo,haHi,hPad1⟩ := first_coefficients a r
    (exitCarry G.reverse 0) hFirst hqG
  have hBImage : bounded (aligned B 0 0) := by simpa only [G,haDiv] using hG
  have hCut1 : paddedScan (aligned B 0 0) ((g+1)/10) 0
      (g%10+exitCarry (aligned B 0 0).reverse 0) 8=10::13::k::Z := by
    have hh := congrArg List.tail hMap
    rw [hIword,padded_scan_cons] at hh
    simpa only [List.tail_cons,hPad1,G,haDiv] using hh
  have hBState : Terminal16State (B++[4,10]) (a-1) :=
    terminal16_normal_step (B++[4,10]) 1 a
      (by simpa only [hSword,List.cons_append] using hState) haLo haHi
  have hBLength : B.length=Z.length+2 := by
    apply first_tail_length
    simpa only [hSword,List.length_cons] using hLength
  have hBne : B≠[] := length_nonempty B Z.length 2 (by decide) hBLength
  obtain ⟨b,E,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hE : bounded E := fun n hn => hB n
    (by rw [hBword]; exact List.mem_cons_of_mem b hn)
  have hb : b≤18 := hB b (by rw [hBword]; exact List.mem_cons_self)
  let s := exitCarry E.reverse 0
  have hs : s≤1 := exit_bound E.reverse 0 (by decide)
    (fun n hn => hE n (List.mem_reverse.mp hn))
  let J := aligned E (b/10) 0
  let gb := sourceHead b s
  have hBImageWord : aligned B 0 0=gb::J := by
    simpa only [hBword,gb,J,sourceHead,s,Nat.add_zero] using aligned_cons b E 0 0
  have hJ : bounded J := fun n hn => hBImage n
    (by rw [hBImageWord]; exact List.mem_cons_of_mem gb hn)
  have hqJ : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hBReverse : (b+s)/10=r := by
    simp only [r,hBword,List.reverse_cons,exit_append,exitCarry,s]
  have hBBounds := terminal16_head_bounds (B++[4,10]) (a-1) hBState
  have hbLo : a-1≤b+1 := by
    simpa only [hBword,List.cons_append,List.headD_cons] using hBBounds.1
  have hbHi : b≤a-1+10 := by
    simpa only [hBword,List.cons_append,List.headD_cons] using hBBounds.2
  have hSecondHead : (gb+(g+1)/10)%10+g%10+
      (gb+exitCarry J.reverse 0)/10=10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut1
    simpa only [hBImageWord,padded_scan_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  obtain ⟨ha6,hr0,hb8,hs0⟩ := second_row a r b s
    (exitCarry J.reverse 0) hFirst hb hs hqJ hBReverse hbLo hbHi hSecondHead
  have hg12 : g=12 := by simp only [g,sourceHead,ha6,hr0,Nat.reduceAdd,Nat.reduceMod]
  have hgb16 : gb=16 := by simp only [gb,sourceHead,hb8,hs0,Nat.reduceAdd,Nat.reduceMod]
  have hEImage : bounded (aligned E 0 0) := by
    simpa only [J,hb8,Nat.reduceDiv] using hJ
  have hqE : exitCarry (aligned E 0 0).reverse 0≤1 :=
    exit_bound (aligned E 0 0).reverse 0 (by decide)
      (fun n hn => hEImage n (List.mem_reverse.mp hn))
  have hPad2 := padding_six (exitCarry (aligned E 0 0).reverse 0) hqE
  have hCut2 : paddedScan (aligned E 0 0) 1 0
      (6+exitCarry (aligned E 0 0).reverse 0) 8=13::k::Z := by
    have hh := congrArg List.tail hCut1
    rw [hBImageWord,padded_scan_cons] at hh
    simpa only [List.tail_cons,hg12,hgb16,J,hb8,Nat.reduceAdd,
      Nat.reduceDiv,hPad2] using hh
  have hBState5 : Terminal16State (B++[4,10]) 5 := by
    simpa only [ha6,Nat.reduceSub] using hBState
  have hEState : Terminal16State (E++[4,10]) 3 :=
    terminal16_normal_step (E++[4,10]) 5 8
      (by simpa only [hBword,hb8,List.cons_append] using hBState5)
      (by decide) (by decide)
  have hELength : E.length=Z.length+1 := by
    apply second_tail_length
    simpa only [hBword,List.length_cons] using hBLength
  have hEne : E≠[] := length_nonempty E Z.length 1 (by decide) hELength
  obtain ⟨c,D,hEword⟩ := List.exists_cons_of_ne_nil hEne
  have hD : bounded D := fun n hn => hE n
    (by rw [hEword]; exact List.mem_cons_of_mem c hn)
  let t := exitCarry D.reverse 0
  have ht : t≤1 := exit_bound D.reverse 0 (by decide)
    (fun n hn => hD n (List.mem_reverse.mp hn))
  let K := aligned D (c/10) 0
  let gc := sourceHead c t
  have hEImageWord : aligned E 0 0=gc::K := by
    simpa only [hEword,gc,K,sourceHead,t,Nat.add_zero] using aligned_cons c D 0 0
  have hK : bounded K := fun n hn => hEImage n
    (by rw [hEImageWord]; exact List.mem_cons_of_mem gc hn)
  have hqK : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hEReverse : (c+t)/10=0 := by
    simpa only [s,hEword,List.reverse_cons,exit_append,exitCarry,t] using hs0
  have hEBounds := terminal16_head_bounds (E++[4,10]) 3 hEState
  have hc : c≤13 := by
    simpa only [hEword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hEBounds.2
  have hThirdHead : (gc+1)%10+6+(gc+exitCarry K.reverse 0)/10=13 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hCut2
    simpa only [hEImageWord,padded_scan_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hRows := third_row c t (exitCarry K.reverse 0) hc ht hqK hEReverse hThirdHead
  obtain ⟨hcDiv,hcLo,hcHi⟩ := final_coefficients c t hRows
  have hDState : Terminal16State (D++[4,10]) (c-3) :=
    terminal16_normal_step (D++[4,10]) 3 c
      (by simpa only [hEword,List.cons_append] using hEState) hcLo hcHi
  have hLastCut : paddedScan K ((gc+1)/10) 0
      ((gc+exitCarry K.reverse 0)%10) 8=k::Z := by
    have hh := congrArg List.tail hCut2
    rw [hEImageWord,padded_scan_cons] at hh
    simpa only [List.tail_cons] using hh
  have hDf : exitCarry D 0=0 := by
    simpa only [hSword,hBword,hEword,ha6,hb8,exitCarry,Nat.add_zero,
      Nat.reduceDiv,hcDiv] using hSf
  exact ⟨c,D,
    { source_word := by simpa only [hBword,hEword,ha6,hb8] using hSword
      bounded_tail := hD
      bounded_image := by simpa only [K,hcDiv] using hK
      forward_tail := hDf
      tail_state := hDState
      rows := by simpa only [t] using hRows
      original_full38 := hMap
      full_residual := by simpa only [K,hcDiv,gc,t] using hLastCut }⟩

#print axioms phase36_phase38_original_zero_pullback
end PhaseThirtySixThirtyEightOriginalZeroPullback
end UniformCapLeftTailDynamics
