import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoFiftyFive

/-! Complete actual uniform phase56--60 words.  The consumed five at phase60
fixes a backward head chain, then the SAME K2 phase53--56 carry witnesses. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyThreeTwoSameJ
open PhaseFortyThreeTwoTrailingSources PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoSixty

def phase56Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[8+exitCarry D 1])
    ((4+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def phase58Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    ((5+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

def phase60Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)



/-- The complete eight/sixteen collars retain terminal16. -/
theorem phase56_eight_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 56) 0 8 16)
      (D++[8,8]) (Z++[16,16])) :
    phase56Prefix D=Z++[16] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (8+exitCarry D 1)/10=0 := by omega
  have hfm : (8+exitCarry D 1)%10=8+exitCarry D 1 := by omega
  have hlo : digits (D++[8,8]) 1=digits D 1++[8+exitCarry D 1,8] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[8,8]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[8,8]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 56).lowIn=1 := rfl
  have hH0 : (tableFrame 56).highLeft0=[4] := rfl
  have hH1 : (tableFrame 56).highLeft1=[5] := rfl
  have hR : (tableFrame 56).highRight0=[] := rfl
  have hTL : (tableFrame 56).targetLeft=[] := rfl
  have hTR : (tableFrame 56).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[8,8]).reverse 0=0 then
        (tableFrame 56).highLeft0 else (tableFrame 56).highLeft1)=
      [4+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[8,8]) 1 0 [8]
      [4+exitCarry D.reverse 0] []=Z++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[8+exitCarry D 1]).length=
      ((4+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (D++[8,8]) 1 0 [8]
      [4+exitCarry D.reverse 0] []=phase56Prefix D++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase56Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase56Prefix D++[16,16]=(Z++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The modified phase57 frame is literally the existing phase51 frame.
The existing complete map is reused with the same sixteen/fourteen collars. -/
theorem phase57_sixteen_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 57) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    exitCarry A 0=1 ∧ exitCarry A.reverse 1=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
  have hf : leftFrame (tableFrame 57) 1 7 14=
      leftFrame (tableFrame 51) 1 7 14 := rfl
  exact phase51_sixteen_aligned A Z (by simpa only [hf] using h)


/-- The complete phase58 map retains terminal10 and actual reverse inlet1. -/
theorem phase58_fourteen_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 58) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase58Prefix D=Z++[10] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (fun x hx => hD x (List.mem_reverse.mp hx))
  have hcq : (14+exitCarry D 1)/10=1 := by omega
  have hcm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  have hlo : digits (D++[14,14]) 1=
      digits D 1++[4+exitCarry D 1,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 58).lowIn=1 := rfl
  have hH0 : (tableFrame 58).highLeft0=[5] := rfl
  have hH1 : (tableFrame 58).highLeft1=[6] := rfl
  have hR : (tableFrame 58).highRight0=[] := rfl
  have hTL : (tableFrame 58).targetLeft=[] := rfl
  have hTR : (tableFrame 58).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 58).highLeft0 else (tableFrame 58).highLeft1)=
      [5+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 1 1 [5]
      [5+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[4+exitCarry D 1]).length=
      ((5+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 1 1 [5]
      [5+exitCarry D.reverse 1] []=phase58Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase58Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase58Prefix D++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The complete phase59 terminal2 fixes forward outlet1.
Its actual prefix guard fixes reverse inlet1 outlet1. Empty A is covered. -/
theorem phase59_ten_aligned (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 59) 1 1 2)
      (A++[10,10]) (Z++[2,2])) :
    exitCarry A 0=1 ∧ exitCarry A.reverse 1=1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (10+exitCarry A 0)/10=1 := by omega
  have hfm : (10+exitCarry A 0)%10=exitCarry A 0 := by omega
  have hlo : digits (A++[10,10]) 0=digits A 0++[exitCarry A 0,1] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[10,10]).reverse 1).reverse=
      (digits A.reverse 1).reverse++[1,1] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[10,10]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 59).prefix0=false := rfl
  have hp1 : (tableFrame 59).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 1=0 then false else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 1=1 := by
    by_cases hz : exitCarry A.reverse 1=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 59).lowIn=0 := rfl
  have hH0 : (tableFrame 59).highLeft0=[] := rfl
  have hH1 : (tableFrame 59).highLeft1=[] := rfl
  have hR : (tableFrame 59).highRight0.length=1 := rfl
  have hTL : (tableFrame 59).targetLeft=[] := rfl
  have hTR : (tableFrame 59).targetRight.length=1 := rfl
  have hwnd : window (A++[10,10]) 0 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0).length=(digits A.reverse 1).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [exitCarry A 0,1,1]) (l₂' := [1,1,1]) hlen
  have hsum : exitCarry A 0+1=1+exitCarry A 0 := by omega
  have hraw : window (A++[10,10]) 0 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [1+exitCarry A 0,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [1+exitCarry A 0])++[2,2]=(Z++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 0=1 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : N152CarrySeparation.NeutralRunInverse.aligned A 0 1++[2]=
      Z++[2] := by
    simpa only [hAf,Nat.reduceAdd] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩


/-- The literal target-left coefficient at phase60 is five.
It is retained before cancellation of the two uniform terminal4 cells. -/
theorem phase60_two_consumed (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 60) 0 2 4)
      (D++[2,2]) (Z++[4,4])) :
    phase60Prefix D=5::Z := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (2+exitCarry D 1)/10=0 := by omega
  have hfm : (2+exitCarry D 1)%10=2+exitCarry D 1 := by omega
  have hlo : digits (D++[2,2]) 1=digits D 1++[2+exitCarry D 1,2] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[2,2]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[2,2]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 60).lowIn=1 := rfl
  have hH0 : (tableFrame 60).highLeft0=[5] := rfl
  have hH1 : (tableFrame 60).highLeft1=[6] := rfl
  have hR : (tableFrame 60).highRight0=[] := rfl
  have hTL : (tableFrame 60).targetLeft=[5] := rfl
  have hTR : (tableFrame 60).targetRight.length=0 := rfl
  have hpad :
      (if exitCarry (D++[2,2]).reverse 0=0 then
        (tableFrame 60).highLeft0 else (tableFrame 60).highLeft1)=
      [5+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[2,2]) 1 0 [2]
      [5+exitCarry D.reverse 0] []=(5::Z)++[4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[2+exitCarry D 1]).length=
      ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (D++[2,2]) 1 0 [2]
      [5+exitCarry D.reverse 0] []=phase60Prefix D++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase60Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase60Prefix D++[4,4]=(5::Z)++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he


abbrev ActualFiftySixSixtyEdges (Q : Nat → List Nat) : Prop :=
  Accept (leftFrame (tableFrame 56) 0 8 16)
    (Q 56++[8,8]) (Q 57++[16,16]) ∧
  Accept (leftFrame (tableFrame 57) 1 7 14)
    (Q 57++[16,16]) (Q 58++[14,14]) ∧
  Accept (leftFrame (tableFrame 58) 1 5 10)
    (Q 58++[14,14]) (Q 59++[10,10]) ∧
  Accept (leftFrame (tableFrame 59) 1 1 2)
    (Q 59++[10,10]) (Q 60++[2,2]) ∧
  Accept (leftFrame (tableFrame 60) 0 2 4)
    (Q 60++[2,2]) (Q 61++[4,4])

abbrev FiftySixSixtyTrace (Q : Nat → List Nat) : Prop :=
  ActualFiftySixSixtyEdges Q ∧
  bounded (Q 56) ∧ bounded (Q 57) ∧ bounded (Q 58) ∧
  bounded (Q 59) ∧ bounded (Q 60) ∧ bounded (Q 61) ∧
  phase56Prefix (Q 56)=Q 57++[16] ∧
  exitCarry (Q 57) 0=1 ∧ exitCarry (Q 57).reverse 1=0 ∧
  Q 58=N152CarrySeparation.NeutralRunInverse.aligned (Q 57) 0 1 ∧
  phase58Prefix (Q 58)=Q 59++[10] ∧
  exitCarry (Q 59) 0=1 ∧ exitCarry (Q 59).reverse 1=1 ∧
  Q 60=N152CarrySeparation.NeutralRunInverse.aligned (Q 59) 0 1 ∧
  phase60Prefix (Q 60)=5::Q 61

/-- The original head12, phase50, phase51--53 and phase54/55 traces are
returned literally before the complete new phase56--60 equations. -/
theorem returning_phase56_sixty_complete
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyTrace Q := by
  have hprior := returning_phase54_fiftyfive_complete Q h
  have he56 := h 56 (by decide)
  change Accept (leftFrame (tableFrame 56) 0 8 16)
    (Q 56++[8,8]) (Q 57++[16,16]) at he56
  have he57 := h 57 (by decide)
  change Accept (leftFrame (tableFrame 57) 1 7 14)
    (Q 57++[16,16]) (Q 58++[14,14]) at he57
  have he58 := h 58 (by decide)
  change Accept (leftFrame (tableFrame 58) 1 5 10)
    (Q 58++[14,14]) (Q 59++[10,10]) at he58
  have he59 := h 59 (by decide)
  change Accept (leftFrame (tableFrame 59) 1 1 2)
    (Q 59++[10,10]) (Q 60++[2,2]) at he59
  have he60 := h 60 (by decide)
  change Accept (leftFrame (tableFrame 60) 0 2 4)
    (Q 60++[2,2]) (Q 61++[4,4]) at he60
  have he61 := h 61 (by decide)
  change Accept (leftFrame (tableFrame 61) 0 4 8)
    (Q 61++[4,4]) (Q 62++[8,8]) at he61
  have h56 : bounded (Q 56) := fun x hx => he56.1 x (List.mem_append_left _ hx)
  have h57 : bounded (Q 57) := fun x hx => he57.1 x (List.mem_append_left _ hx)
  have h58 : bounded (Q 58) := fun x hx => he58.1 x (List.mem_append_left _ hx)
  have h59 : bounded (Q 59) := fun x hx => he59.1 x (List.mem_append_left _ hx)
  have h60 : bounded (Q 60) := fun x hx => he60.1 x (List.mem_append_left _ hx)
  have h61 : bounded (Q 61) := fun x hx => he61.1 x (List.mem_append_left _ hx)
  have hm56 := phase56_eight_complete (Q 56) (Q 57) he56
  have hm57 := phase57_sixteen_aligned (Q 57) (Q 58) he57
  have hm58 := phase58_fourteen_complete (Q 58) (Q 59) he58
  have hm59 := phase59_ten_aligned (Q 59) (Q 60) he59
  have hm60 := phase60_two_consumed (Q 60) (Q 61) he60
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2,
    ⟨he56,he57,he58,he59,he60⟩,h56,h57,h58,h59,h60,h61,
    hm56,hm57.1,hm57.2.1,hm57.2.2,hm58,
    hm59.1,hm59.2.1,hm59.2.2,hm60⟩

/-- The two aligned maps use low inlet0. These are necessary actual
head/outlet rows, without an independent-bit realization assertion. -/
def FiftySixSixtyRows (d r a q b c v e w : Nat) : Prop :=
  (d=9 ∧ r=0 ∧ a=4 ∧ q=0 ∧ b=8 ∧ c=14 ∧ v=1 ∧ e=9 ∧ w=0) ∨
  ((d=1 ∨ d=10) ∧ a=6 ∧ q=0 ∧ b=12 ∧ c=9 ∧ v=1 ∧ e=9 ∧ w=0) ∨
  ((d=3 ∨ d=12) ∧ a=8 ∧ q=1 ∧ b=17 ∧ c=14 ∧ v=1 ∧ e=9 ∧ w=0)

abbrev FiftySixSixtyHeadRows (Q : Nat → List Nat) : Prop :=
  FiftySixSixtyRows ((Q 56).headD 0) (exitCarry (Q 56).tail.reverse 0)
    ((Q 57).headD 0) (exitCarry (Q 57).tail.reverse 1)
    ((Q 58).headD 0) ((Q 59).headD 0)
    (exitCarry (Q 59).tail.reverse 1)
    ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0)


private theorem phase60_five_scalar (e w : Nat)
    (he : e≤18) (hw : w≤1)
    (h : (e+1)%10+5+(e+w)/10=5) : e=9 ∧ w=0 := by
  have hm : (e+1)%10=0 := by omega
  have hq : (e+w)/10=0 := by omega
  have he9 : e=9 := by omega
  exact ⟨he9,by omega⟩

private theorem phase59_nine_scalar (c v : Nat)
    (hc : c≤18) (hv : v≤1) (hq : (c+v)/10=1)
    (h : c%10+(c+v)%10=9) :
    (c=9 ∧ v=1) ∨ (c=14 ∧ v=1) := by
  by_cases hsmall : c<10
  · exact Or.inl (by omega)
  · have hm : c%10=c-10 := by omega
    have hn : (c+v)%10=c+v-10 := by omega
    rw [hm,hn] at h
    exact Or.inr (by omega)

private theorem phase58_nine_fourteen_scalar (b u c : Nat)
    (hb : b≤18) (hu : u≤1) (hc : c=9 ∨ c=14)
    (h : c=(b+1)%10+5+(b+u)/10) :
    (b=3 ∧ c=9) ∨ (b=8 ∧ c=14) ∨
      (b=12 ∧ c=9) ∨ (b=17 ∧ c=14) := by
  by_cases hsmall : b<10
  · by_cases hnine : b=9
    · have he : c=5+(9+u)/10 := by
        simpa only [hnine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using h
      exact False.elim (by omega)
    · have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (b+u)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at h
      rcases hc with h9|h14
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
  · have hm : (b+1)%10=b-9 := by omega
    have hq : (b+u)/10=1 := by omega
    rw [hm,hq] at h
    rcases hc with h9|h14
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem phase56_four_six_eight_scalar (d r a : Nat)
    (hd : d≤18) (hr : r≤1) (ha : a=4 ∨ a=6 ∨ a=8)
    (h : a=(d+1)%10+4+(d+r)/10) :
    (d=9 ∧ r=0 ∧ a=4) ∨
      ((d=1 ∨ d=10) ∧ a=6) ∨
      ((d=3 ∨ d=12) ∧ a=8) := by
  by_cases hnine : d=9
  · have he : a=4+(9+r)/10 := by
      simpa only [hnine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using h
    exact Or.inl (by omega)
  · by_cases hsmall : d<10
    · have hm : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
      have hq : (d+r)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hq] at h
      rcases ha with h4|h6|h8
      · exact False.elim (by omega)
      · exact Or.inr (Or.inl ⟨Or.inl (by omega),h6⟩)
      · exact Or.inr (Or.inr ⟨Or.inl (by omega),h8⟩)
    · have hm : (d+1)%10=d-9 := by omega
      have hq : (d+r)/10=1 := by omega
      rw [hm,hq] at h
      rcases ha with h4|h6|h8
      · exact False.elim (by omega)
      · exact Or.inr (Or.inl ⟨Or.inr (by omega),h6⟩)
      · exact Or.inr (Or.inr ⟨Or.inr (by omega),h8⟩)

private theorem complete_sixty_scalar
    (d r a q b u c v e w : Nat)
    (hd : d≤18) (hr : r≤1) (hq : q≤1)
    (hb : b≤18) (hu : u≤1) (hc : c≤18) (hv : v≤1)
    (he : e≤18) (hw : w≤1)
    (h56 : a=(d+1)%10+4+(d+r)/10)
    (h57q : (a+q)/10=0) (h57 : b=a%10+(a+q)%10)
    (h58 : c=(b+1)%10+5+(b+u)/10)
    (h59q : (c+v)/10=1) (h59 : e=c%10+(c+v)%10)
    (h60 : (e+1)%10+5+(e+w)/10=5) :
    FiftySixSixtyRows d r a q b c v e w := by
  obtain ⟨he9,hw0⟩ := phase60_five_scalar e w he hw h60
  have hcrows := phase59_nine_scalar c v hc hv h59q (h59.symm.trans he9)
  have hcset : c=9 ∨ c=14 := by
    rcases hcrows with ⟨h9,_⟩|⟨h14,_⟩
    · exact Or.inl h9
    · exact Or.inr h14
  have hv1 : v=1 := by
    rcases hcrows with ⟨_,h1⟩|⟨_,h1⟩ <;> exact h1
  have hbrows := phase58_nine_fourteen_scalar b u c hb hu hcset h58
  have haq : a+q<10 := by omega
  have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hqm : (a+q)%10=a+q := Nat.mod_eq_of_lt haq
  have hblinear : b=2*a+q := by
    rw [ham,hqm] at h57
    omega
  have hanext :
      (a=4 ∧ q=0 ∧ b=8 ∧ c=14) ∨
      (a=6 ∧ q=0 ∧ b=12 ∧ c=9) ∨
      (a=8 ∧ q=1 ∧ b=17 ∧ c=14) := by
    rcases hbrows with ⟨hb3,hc9⟩|⟨hb8,hc14⟩|⟨hb12,hc9⟩|⟨hb17,hc14⟩
    · have ha1 : a=1 := by omega
      exact False.elim (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have haset : a=4 ∨ a=6 ∨ a=8 := by
    rcases hanext with ⟨h4,_,_,_⟩|⟨h6,_,_,_⟩|⟨h8,_,_,_⟩
    · exact Or.inl h4
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr h8)
  have hdrows := phase56_four_six_eight_scalar d r a hd hr haset h56
  rcases hanext with ⟨ha4,hq0,hb8,hc14⟩|⟨ha6,hq0,hb12,hc9⟩|⟨ha8,hq1,hb17,hc14⟩
  · have hd9 : d=9 ∧ r=0 := by
      rcases hdrows with hh|hh|hh <;> omega
    exact Or.inl ⟨hd9.1,hd9.2,ha4,hq0,hb8,hc14,hv1,he9,hw0⟩
  · have hdset : d=1 ∨ d=10 := by
      rcases hdrows with hh|hh|hh <;> omega
    exact Or.inr (Or.inl ⟨hdset,ha6,hq0,hb12,hc9,hv1,he9,hw0⟩)
  · have hdset : d=3 ∨ d=12 := by
      rcases hdrows with hh|hh|hh <;> omega
    exact Or.inr (Or.inr ⟨hdset,ha8,hq1,hb17,hc14,hv1,he9,hw0⟩)


private theorem nonempty_word_cons (D : List Nat) (hne : D≠[]) :
    ∃ d : Nat, ∃ R : List Nat, D=d::R := by
  cases D with
  | nil => exact False.elim (hne rfl)
  | cons d R => exact ⟨d,R,rfl⟩

/-- The complete phase56--60 equations precede every head projection.
All following parameters remain the literal outlets of the original tails. -/
theorem fiftysix_sixty_actual_head_rows
    (Q : Nat → List Nat) (htrace : FiftySixSixtyTrace Q) :
    FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q := by
  have hkeep := htrace
  obtain ⟨hEdges,h56,h57,h58,h59,h60,h61,hmap56,h57f,h57r,
    h58word,hmap58,h59f,h59r,h60word,hmap60⟩ := htrace
  have h57ne : Q 57≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,exitCarry] using h57f
    omega
  have h59ne : Q 59≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,exitCarry] using h59f
    omega
  have h58len : (Q 58).length=(Q 57).length := by
    rw [h58word]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have h60len : (Q 60).length=(Q 59).length := by
    rw [h60word]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have h58ne : Q 58≠[] := by
    intro hn
    exact h57ne (List.length_eq_zero_iff.mp
      (h58len.symm.trans (by simp only [hn,List.length_nil])))
  have h60ne : Q 60≠[] := by
    intro hn
    exact h59ne (List.length_eq_zero_iff.mp
      (h60len.symm.trans (by simp only [hn,List.length_nil])))
  have h56ne : Q 56≠[] := by
    intro hn
    have hh : (1:Nat)=(Q 57).length+1 := by
      simpa [hn,phase56Prefix,digits,exitCarry] using congrArg List.length hmap56
    have hz : (Q 57).length=0 := by omega
    exact h57ne (List.length_eq_zero_iff.mp hz)
  obtain ⟨d,D,hdword⟩ := nonempty_word_cons (Q 56) h56ne
  obtain ⟨a,A,haword⟩ := nonempty_word_cons (Q 57) h57ne
  obtain ⟨b,X,hbword⟩ := nonempty_word_cons (Q 58) h58ne
  obtain ⟨c,C,hcword⟩ := nonempty_word_cons (Q 59) h59ne
  obtain ⟨e,E,heword⟩ := nonempty_word_cons (Q 60) h60ne
  have hd : d≤18 := h56 d (by rw [hdword]; simp)
  have hb : b≤18 := h58 b (by rw [hbword]; simp)
  have hc : c≤18 := h59 c (by rw [hcword]; simp)
  have he : e≤18 := h60 e (by rw [heword]; simp)
  have hD : bounded D := by
    intro x hx
    apply h56 x
    rw [hdword]
    exact List.mem_cons_of_mem d hx
  have hA : bounded A := by
    intro x hx
    apply h57 x
    rw [haword]
    exact List.mem_cons_of_mem a hx
  have hX : bounded X := by
    intro x hx
    apply h58 x
    rw [hbword]
    exact List.mem_cons_of_mem b hx
  have hC : bounded C := by
    intro x hx
    apply h59 x
    rw [hcword]
    exact List.mem_cons_of_mem c hx
  have hE : bounded E := by
    intro x hx
    apply h60 x
    rw [heword]
    exact List.mem_cons_of_mem e hx
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hq : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hu : exitCarry X.reverse 1≤1 := exit_bound X.reverse 1 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hv : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hw : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have h56head : a=(d+1)%10+4+(d+exitCarry D.reverse 0)/10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hmap56
    rw [hdword,haword] at hh
    simpa only [phase56Prefix,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_assoc] using hh.symm
  have h57q : (a+exitCarry A.reverse 1)/10=0 := by
    have hh := h57r
    rw [haword] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have h57head : b=a%10+(a+exitCarry A.reverse 1)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) h58word
    rw [hbword,haword] at hh
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have h58head : c=(b+1)%10+5+(b+exitCarry X.reverse 1)/10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hmap58
    rw [hbword,hcword] at hh
    simpa only [phase58Prefix,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_assoc] using hh.symm
  have h59q : (c+exitCarry C.reverse 1)/10=1 := by
    have hh := h59r
    rw [hcword] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have h59head : e=c%10+(c+exitCarry C.reverse 1)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) h60word
    rw [heword,hcword] at hh
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have h60head : (e+1)%10+5+(e+exitCarry E.reverse 0)/10=5 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hmap60
    rw [heword] at hh
    simpa only [phase60Prefix,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_assoc] using hh
  have hrows := complete_sixty_scalar d (exitCarry D.reverse 0)
    a (exitCarry A.reverse 1) b (exitCarry X.reverse 1)
    c (exitCarry C.reverse 1) e (exitCarry E.reverse 0)
    hd hr hq hb hu hc hv he hw h56head h57q h57head h58head h59q h59head h60head
  refine ⟨hkeep,?_⟩
  simpa only [FiftySixSixtyHeadRows,hdword,haword,hbword,hcword,heword,
    List.headD_cons,List.tail_cons] using hrows

/-- This universal head/outlet filter preserves all complete earlier traces.
No K2, K3, or K5 hypothesis is used in the filter itself. -/
theorem returning_phase56_sixty_head_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q := by
  have hprior := returning_phase56_sixty_complete Q h
  have hnew := fiftysix_sixty_actual_head_rows Q hprior.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hnew.1,hnew.2⟩


/-- Three necessary SAME-K2 rows; s and t are actual suffix outlets. -/
def TwoSixtyRows (p s t d a q b c e : Nat) : Prop :=
  (p=0 ∧ s=0 ∧ t=0 ∧ d=9 ∧ a=4 ∧ q=0 ∧ b=8 ∧ c=14 ∧ e=9) ∨
  (p=0 ∧ s=0 ∧ t=1 ∧ d=10 ∧ a=6 ∧ q=0 ∧ b=12 ∧ c=9 ∧ e=9) ∨
  (p=0 ∧ s=1 ∧ t=1 ∧ d=12 ∧ a=8 ∧ q=1 ∧ b=17 ∧ c=14 ∧ e=9)

private theorem two_sixty_scalar (p s t d r a q b c v e w : Nat)
    (hp : p≤1) (hs : s≤1) (ht : t≤1)
    (hd : d=9+4*p+2*s+t)
    (hrows : FiftySixSixtyRows d r a q b c v e w) :
    p=0 ∧ TwoSixtyRows p s t d a q b c e ∧ q=s ∧ v=1 ∧ w=0 := by
  rcases hrows with
    ⟨hd9,hr0,ha4,hq0,hb8,hc14,hv1,he9,hw0⟩|
    ⟨hdset,ha6,hq0,hb12,hc9,hv1,he9,hw0⟩|
    ⟨hdset,ha8,hq1,hb17,hc14,hv1,he9,hw0⟩
  · have hp0 : p=0 := by omega
    have hs0 : s=0 := by omega
    have ht0 : t=0 := by omega
    exact ⟨hp0,Or.inl ⟨hp0,hs0,ht0,hd9,ha4,hq0,hb8,hc14,he9⟩,
      by omega,hv1,hw0⟩
  · have hd10 : d=10 := by rcases hdset with hh|hh <;> omega
    have hp0 : p=0 := by omega
    have hs0 : s=0 := by omega
    have ht1 : t=1 := by omega
    exact ⟨hp0,Or.inr (Or.inl ⟨hp0,hs0,ht1,hd10,ha6,hq0,hb12,hc9,he9⟩),
      by omega,hv1,hw0⟩
  · have hd12 : d=12 := by rcases hdset with hh|hh <;> omega
    have hp0 : p=0 := by omega
    have hs1 : s=1 := by omega
    have ht1 : t=1 := by omega
    exact ⟨hp0,Or.inr (Or.inr ⟨hp0,hs1,ht1,hd12,ha8,hq1,hb17,hc14,he9⟩),
      by omega,hv1,hw0⟩


abbrev TwoSixtyWords (Q : Nat → List Nat) : Prop :=
  ∃ (p : Nat) (S V A B : List Nat),
    Q 53=9::(7+p)::S ∧
    p=exitCarry (Q 51).tail.tail.reverse 1 ∧ p≤1 ∧
    bounded S ∧ S≠[] ∧ exitCarry S 0=1 ∧ exitCarry S.reverse 1≤1 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    bounded V ∧ V≠[] ∧ V.length=S.length ∧
    A=V++[2] ∧ bounded A ∧ A≠[] ∧ A.length=S.length+1 ∧
    Q 54=(14+2*p+exitCarry S.reverse 1)::A ∧
    Q 55=(14+2*p+exitCarry S.reverse 1)::B ∧
    bounded B ∧ B≠[] ∧ B.length=A.length ∧
    exitCarry A 1=0 ∧ exitCarry B 1=0 ∧ exitCarry B.reverse 0≤1 ∧
    phase54HeadResidual A (14+2*p+exitCarry S.reverse 1)=B++[4] ∧
    Q 56=(9+4*p+2*exitCarry S.reverse 1+exitCarry B.reverse 0)::
      N152CarrySeparation.NeutralRunInverse.aligned B 1 0 ∧
    p=0 ∧
    TwoSixtyRows p (exitCarry S.reverse 1) (exitCarry B.reverse 0)
      ((Q 56).headD 0) ((Q 57).headD 0)
      (exitCarry (Q 57).tail.reverse 1)
      ((Q 58).headD 0) ((Q 59).headD 0) ((Q 60).headD 0) ∧
    exitCarry (Q 51).tail.tail.reverse 1=0 ∧
    exitCarry (Q 57).tail.reverse 1=exitCarry S.reverse 1 ∧
    exitCarry (Q 59).tail.reverse 1=1 ∧
    exitCarry (Q 60).tail.reverse 0=0

/-- Append to the exact original25 fields on the SAME p/S/V/A/B.
The actual phase51 following outlet is zero in every surviving row. -/
theorem two_fiftyfive_sixty_sources
    (Q : Nat → List Nat) (hwords : TwoFiftyFiveWords Q)
    (hrows : FiftySixSixtyHeadRows Q) :
    TwoFiftyFiveWords Q ∧ TwoSixtyWords Q := by
  have hkeep := hwords
  obtain ⟨p,S,V,A,B,h53,hpdef,hp,hS,hSne,hSf,hs,hVword,hV,hVne,hVlen,
    hAword,hA,hAne,hAlen,h54,h55,hB,hBne,hBlen,hAf,hBf,ht,hmap54,h56⟩ := hwords
  have hhead : (Q 56).headD 0=
      9+4*p+2*exitCarry S.reverse 1+exitCarry B.reverse 0 := by
    simpa only [h56,List.headD_cons]
  have hnew := two_sixty_scalar p (exitCarry S.reverse 1) (exitCarry B.reverse 0)
    ((Q 56).headD 0) (exitCarry (Q 56).tail.reverse 0)
    ((Q 57).headD 0) (exitCarry (Q 57).tail.reverse 1)
    ((Q 58).headD 0) ((Q 59).headD 0)
    (exitCarry (Q 59).tail.reverse 1)
    ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0)
    hp hs ht hhead hrows
  exact ⟨hkeep,p,S,V,A,B,h53,hpdef,hp,hS,hSne,hSf,hs,hVword,hV,hVne,hVlen,
    hAword,hA,hAne,hAlen,h54,h55,hB,hBne,hBlen,hAf,hBf,ht,hmap54,h56,
    hnew.1,hnew.2.1,hpdef.symm.trans hnew.1,
    hnew.2.2.1,hnew.2.2.2.1,hnew.2.2.2.2⟩

/-- Extend the full K2 producer with every original predicate retained.
The generic later filter is applied to the same original Q. -/
theorem returning_phase43_two_sixty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q := by
  have hprior := returning_phase43_two_fiftyfive Q h hsix hp hk2
  have hfull := returning_phase56_sixty_head_rows Q h
  have hnew := two_fiftyfive_sixty_sources Q hprior.2.2.2 hfull.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2,
    hfull.2.2.2.2.1,hfull.2.2.2.2.2,hnew.2⟩

/-- The original terminal2/second9 and full K2 predicates precede the
new phase56--60 trace, actual head rows and SAME-witness refinement. -/
theorem returning_phase12_two_second9_two_sixty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q := by
  have hprior := returning_phase12_two_second9_two_fiftyfive Q h P hrow12 h9 hk2
  have hfull := returning_phase56_sixty_head_rows Q h
  have hnew := two_fiftyfive_sixty_sources Q hprior.2.2.2.2 hfull.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2,
    hfull.2.2.2.2.1,hfull.2.2.2.2.2,hnew.2⟩

#print axioms phase56_eight_complete
#print axioms phase57_sixteen_aligned
#print axioms phase58_fourteen_complete
#print axioms phase59_ten_aligned
#print axioms phase60_two_consumed
#print axioms returning_phase56_sixty_complete
#print axioms fiftysix_sixty_actual_head_rows
#print axioms returning_phase56_sixty_head_rows
#print axioms two_fiftyfive_sixty_sources
#print axioms returning_phase43_two_sixty
#print axioms returning_phase12_two_second9_two_sixty
end PhaseFortyThreeTwoSixty
end UniformCapLeftTailDynamics
