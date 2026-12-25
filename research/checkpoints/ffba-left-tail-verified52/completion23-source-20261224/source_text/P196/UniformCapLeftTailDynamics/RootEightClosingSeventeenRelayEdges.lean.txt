import P196.UniformCapGluing.Core
import P196.N152CarrySeparation.NeutralRunInverse
import P196.UniformCapLeftTailDynamics.RootEightClosingOneArithmetic

/-! The actual phase-six third-eleven prefix and the complete moving-seven
border. The reverse scan of the phase-six prefix starts at ONE. -/
namespace UniformCapLeftTailDynamics.ClosingSeventeenRelay
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def elevenPrefix (V : List Nat) : List Nat :=
  List.zipWith (·+·) (digits V 0++[1+exitCarry V 0])
    ((1+exitCarry V.reverse 1)::(digits V.reverse 1).reverse)

theorem phase6_eleven_two_prefix (V Z : List Nat)
    (h : Accept (leftFrame (tableFrame 6) 0 2 4)
      (V++[11,2,2,2,2]) (Z++[4,4])) :
    Z=elevenPrefix V++[4,4] := by
  have hV : bounded V := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have ha : exitCarry V 0≤1 := exit_bound V 0 (by decide) hV
  have hc : exitCarry V.reverse 1≤1 :=
    exit_bound V.reverse 1 (by decide) (by simpa [bounded] using hV)
  have hamod : (11+exitCarry V 0)%10=1+exitCarry V 0 := by omega
  have hadiv : (11+exitCarry V 0)/10=1 := by omega
  have hlo : digits (V++[11,2,2,2,2]) 0 =
      digits V 0++[1+exitCarry V 0,3,2,2,2] := by
    simp [digits_append,digits,hamod,hadiv]
  have hhi : (digits (V++[11,2,2,2,2]).reverse 0).reverse =
      (digits V.reverse 1).reverse++[1,2,2,2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (V++[11,2,2,2,2]).reverse 0 =
      exitCarry V.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 6).lowIn=0 := rfl
  have hH0 : (tableFrame 6).highLeft0=[1] := rfl
  have hH1 : (tableFrame 6).highLeft1=[2] := rfl
  have hR : (tableFrame 6).highRight0=[] := rfl
  have hTL : (tableFrame 6).targetLeft=[] := rfl
  have hTR : (tableFrame 6).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (V++[11,2,2,2,2]).reverse 0=0 then
        (tableFrame 6).highLeft0 else (tableFrame 6).highLeft1) =
      [1+exitCarry V.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry V.reverse 1=0
    · simp [hz,hH0]
    · have h1 : exitCarry V.reverse 1=1 := by omega
      simp [h1,hH1]
  have hw : window (V++[11,2,2,2,2]) 0 0 [2]
      [1+exitCarry V.reverse 1] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits V 0++[1+exitCarry V 0]).length =
      ((1+exitCarry V.reverse 1)::(digits V.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [3,2,2,2,2]) (l₂' := [1,2,2,2,2]) hlen
  have hraw : window (V++[11,2,2,2,2]) 0 0 [2]
      [1+exitCarry V.reverse 1] [] =
      elevenPrefix V++[4,4,4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [elevenPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (elevenPrefix V++[4,4])++[4,4,4]=Z++[4,4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

theorem phase7_four_four_prefix (K Z : List Nat)
    (h : Accept (leftFrame (tableFrame 7) 0 4 8)
      (K++[4,4,4,4]) (Z++[8,8])) :
    ∃ T : List Nat, K=8::T ∧ bounded T ∧ exitCarry T.reverse 0=1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned T 0 0++
        [8+exitCarry T 0,8,8] := by
  have hK : bounded K := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hk : exitCarry K 0≤1 := exit_bound K 0 (by decide) hK
  have hl : (tableFrame 7).lowIn=0 := rfl
  have hH0 : (tableFrame 7).highLeft0=[] := rfl
  have hH1 : (tableFrame 7).highLeft1=[] := rfl
  have hR : (tableFrame 7).highRight0.length=1 := rfl
  have hTL : (tableFrame 7).targetLeft=[17] := rfl
  have hTR : (tableFrame 7).targetRight.length=0 := rfl
  have hp0 : (tableFrame 7).prefix0=true := rfl
  have hp1 : (tableFrame 7).prefix1=false := rfl
  have hex : exitCarry (K++[4,4,4,4]).reverse 0 =
      exitCarry K.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hw : window (K++[4,4,4,4]) 0 0 [4] [] [4] =
      17::(Z++[8,8]) := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (K++[4,4,4,4]) 0 0 [4] [] [4] =
      N152CarrySeparation.NeutralRunInverse.aligned K 0 0++
        [8+exitCarry K 0,8,8,8,8] := by
    rw [odd_window,aligned_append]
    have hk01 : exitCarry K 0=0 ∨ exitCarry K 0=1 := by omega
    rcases hk01 with hk0|hk1
    · simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hk0]
    · simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hk1]
  have he0 : (N152CarrySeparation.NeutralRunInverse.aligned K 0 0++
      [8+exitCarry K 0,8,8])++[8,8]=(17::Z)++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have he := List.append_cancel_right he0
  have hguard : exitCarry K.reverse 0=0 := by
    have hg : (if exitCarry K.reverse 0=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry K.reverse 0=0
    · exact hz
    · simp [hz] at hg
  cases K with
  | nil =>
      have hh := congrArg (fun L : List Nat => L.headD 0) he
      change (8 : Nat)=17 at hh
      omega
  | cons a T =>
      have ha : a≤18 := hK a (by simp)
      have hT : bounded T := by
        intro y hy
        exact hK y (by simp [hy])
      have hj : exitCarry T.reverse 0≤1 :=
        exit_bound T.reverse 0 (by decide) (by simpa [bounded] using hT)
      have hout : (a+exitCarry T.reverse 0)/10=0 := by
        simpa [List.reverse_cons,exit_append,exitCarry] using hguard
      have hhead : (a+0)%10+(a+exitCarry T.reverse 0)%10=17 := by
        have hh := congrArg (fun L : List Nat => L.headD 0) he
        simpa only [aligned_cons,List.cons_append,List.headD_cons] using hh
      obtain ⟨ha8,hj1⟩ := nonnine_cell_unique a 8 0
        (exitCarry T.reverse 0) 1 ha (by decide) (by decide) hj (by decide)
        (by simpa using hout) (by simpa using hhead) (by rw [hhead]; decide)
      subst a
      have he1 :
          17::(N152CarrySeparation.NeutralRunInverse.aligned T 0 0++
            [8+exitCarry T 0,8,8])=17::Z := by
        simpa only [aligned_cons,hj1,exitCarry,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,List.cons_append] using he
      exact ⟨T,rfl,hT,hj1,(List.cons.inj he1).2.symm⟩

/-- The phase-six pad depends on the SAME reverse inlet-one scan. -/
theorem eleven_aligned_head (W E T : List Nat)
    (hW : bounded W) (hE : bounded E)
    (hform : E=N152CarrySeparation.NeutralRunInverse.aligned W 1 1)
    (hrev : exitCarry W.reverse 1=0)
    (hborder : elevenPrefix E=8::T) :
    ∃ B : List Nat,
      (W=3::B ∧ exitCarry B.reverse 1=0 ∧ E.headD 0=7) ∨
      (W=7::B ∧ exitCarry B.reverse 1=1 ∧ E.headD 0=16) := by
  cases W with
  | nil =>
      have he : E=[] := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits] using hform
      rw [he] at hborder
      have hh := congrArg (fun L : List Nat => L.headD 0) hborder
      change (3 : Nat)=8 at hh
      omega
  | cons w B =>
      let j := exitCarry B.reverse 1
      let e := (w+1)%10+(w+j)%10
      let F := N152CarrySeparation.NeutralRunInverse.aligned B ((w+1)/10) 1
      have hw : w≤18 := hW w (by simp)
      have hB : bounded B := by
        intro x hx
        exact hW x (by simp [hx])
      have hj : j≤1 :=
        exit_bound B.reverse 1 (by decide) (by simpa [bounded] using hB)
      have hout : (w+j)/10=0 := by
        simpa [List.reverse_cons,exit_append,exitCarry,j] using hrev
      have hcons : E=e::F := by
        rw [hform,aligned_cons]
      have he : e≤18 := by
        apply hE e
        rw [hcons]
        simp
      have hF : bounded F := by
        intro x hx
        apply hE x
        rw [hcons]
        simp [hx]
      have hc : exitCarry F.reverse 1≤1 :=
        exit_bound F.reverse 1 (by decide) (by simpa [bounded] using hF)
      have hex : exitCarry E.reverse 1=(e+exitCarry F.reverse 1)/10 := by
        rw [hcons]
        simp [List.reverse_cons,exit_append,exitCarry]
      have hh := congrArg (fun L : List Nat => L.headD 0) hborder
      rw [hcons] at hh
      change (e+0)%10+(1+exitCarry (e::F).reverse 1)=8 at hh
      rw [←hcons,hex] at hh
      simp only [Nat.add_zero] at hh
      have hpre : (e+exitCarry F.reverse 1)/10+e%10=7 := by omega
      have hecases : e=7 ∨ e=16 :=
        existingRootEightClosingDigitPreimage e (exitCarry F.reverse 1) 7
          he hc (by decide) (Or.inl hpre)
      have hehead : E.headD 0=e := by
        rw [hcons]
        rfl
      rcases hecases with he7|he16
      · have hd : (w+1)%10+(w+j)%10=7 := he7
        obtain ⟨hw3,hj0⟩ := nonnine_cell_unique w 3 1 j 0
          hw (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hd) (by rw [hd]; decide)
        exact ⟨B,Or.inl ⟨by simp only [hw3],hj0,hehead.trans he7⟩⟩
      · have hd : (w+1)%10+(w+j)%10=16 := he16
        obtain ⟨hw7,hj1⟩ := nonnine_cell_unique w 7 1 j 1
          hw (by decide) (by decide) hj (by decide)
          (by simpa using hout) (by simpa using hd) (by rw [hd]; decide)
        exact ⟨B,Or.inr ⟨by simp only [hw7],hj1,hehead.trans he16⟩⟩

#print axioms phase6_eleven_two_prefix
#print axioms phase7_four_four_prefix
#print axioms eleven_aligned_head
end UniformCapLeftTailDynamics.ClosingSeventeenRelay
