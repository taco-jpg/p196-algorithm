import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenLaterSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
import Lean.PrivateName

/-! The K7/Q49-head2 row is refined on its same actual words.
Only the accepted zero-border scalar head lemma is reused from raw609.
The aligned inlet here is 1,1 with source reverse1 outlet zero; the
different complete raw609 impossibility theorem is not applied. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenTwoOpening

macro "ffba_seven_two_zero_border_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
    `UniformCapLeftTailDynamics.PhaseFortyEightNineExclusionRaw.phase48_nine_head_eighteen))

def sevenTwoPhase48Tail (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 1++[2+exitCarry E 1])
    ((8+exitCarry E.reverse 0)::(digits E.reverse 0).reverse)

def sevenTwoPhase46Tail (T : List Nat) : List Nat :=
  List.zipWith (·+·) (digits T 1++[4+exitCarry T 1])
    (exitCarry T.reverse 1::(digits T.reverse 1).reverse)

private theorem aligned_low_zero_eighteen_source
    (z u : Nat) (hz : z≤18) (hu : u≤1)
    (hzero : (z+u)/10=0)
    (hhead : 18=(z+1)%10+(z+u)%10) :
    z=8 ∧ u=1 := by
  have _ := hz
  have hzu : z+u<10 := by omega
  have hz9 : z≤9 := by omega
  have hzum : (z+u)%10=z+u := Nat.mod_eq_of_lt hzu
  by_cases hz9eq : z=9
  · rw [hz9eq] at hhead
    simp only [Nat.reduceAdd,Nat.reduceMod] at hhead
    omega
  · have hzm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    rw [hzm,hzum] at hhead
    omega

abbrev SevenTwoPhase48Sources (Z Y H : List Nat) : Prop :=
  bounded Z ∧ bounded Y ∧ bounded H ∧
  Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
  sevenPhase48Residual Y 9=H++[4] ∧
  exitCarry Z 1=1 ∧ exitCarry Z.reverse 1=0 ∧
  exitCarry Y.reverse 0=1 ∧ exitCarry H 0=0 ∧ exitCarry H.reverse 0=1 ∧
  ∃ P E A,
    Z=8::P ∧ Y=18::E ∧ H=9::A ∧
    bounded P ∧ bounded E ∧ bounded A ∧
    P≠[] ∧ E≠[] ∧ A≠[] ∧
    exitCarry P 0=1 ∧ exitCarry P.reverse 1=1 ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
    exitCarry A 0=0 ∧ exitCarry A.reverse 0=1 ∧
    sevenTwoPhase48Tail E=A++[4]

/-- The full terminal4 map precedes the three head cuts. The true
aligned tail inlet becomes zero only after the actual source head8. -/
theorem phase48_seven_two_complete
    (Z Y H : List Nat)
    (hZ : bounded Z) (hY : bounded Y) (hH : bounded H)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)
    (hmap : sevenPhase48Residual Y 9=H++[4])
    (hZf : exitCarry Z 1=1) (hZr : exitCarry Z.reverse 1=0)
    (hYr : exitCarry Y.reverse 0=1)
    (hHf : exitCarry H 0=0) (hHr : exitCarry H.reverse 0=1) :
    SevenTwoPhase48Sources Z Y H := by
  have hYne : Y≠[] := by
    intro hn
    have hh := hYr
    rw [hn] at hh
    change (0:Nat)=1 at hh
    omega
  have hHne : H≠[] := by
    intro hn
    have hh := hHr
    rw [hn] at hh
    change (0:Nat)=1 at hh
    omega
  have hZne : Z≠[] := by
    intro hn
    apply hYne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hYword
  obtain ⟨z,P,hZword⟩ := List.exists_cons_of_ne_nil hZne
  obtain ⟨e,E,hYcons⟩ := List.exists_cons_of_ne_nil hYne
  obtain ⟨a,A,hHword⟩ := List.exists_cons_of_ne_nil hHne
  have hP : bounded P := by
    intro x hx
    apply hZ x
    rw [hZword]
    exact List.mem_cons_of_mem z hx
  have hE : bounded E := by
    intro x hx
    apply hY x
    rw [hYcons]
    exact List.mem_cons_of_mem e hx
  have hA : bounded A := by
    intro x hx
    apply hH x
    rw [hHword]
    exact List.mem_cons_of_mem a hx
  have hz : z≤18 := hZ z (by rw [hZword]; exact List.mem_cons_self)
  have he : e≤18 := hY e (by rw [hYcons]; exact List.mem_cons_self)
  have hu : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hv : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hs : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hEr : (e+exitCarry E.reverse 0)/10=1 := by
    simpa only [hYcons,List.reverse_cons,exit_append,exitCarry] using hYr
  have hAr : (a+exitCarry A.reverse 0)/10=1 := by
    simpa only [hHword,List.reverse_cons,exit_append,exitCarry] using hHr
  have hZrScalar : (z+exitCarry P.reverse 1)/10=0 := by
    simpa only [hZword,List.reverse_cons,exit_append,exitCarry] using hZr
  have hzero :
      List.zipWith (·+·) (digits Y 1++[2+exitCarry Y 1])
        (0::(digits Y.reverse 0).reverse)=H++[4] := by
    simpa only [sevenPhase48Residual,hYr,Nat.reduceAdd,Nat.reduceMod] using hmap
  have ha : a=(e+1)%10 := by
    have hh := congrArg (fun B : List Nat => B.headD 0) hzero
    simpa only [hYcons,hHword,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh.symm
  have he18 : e=18 := ffba_seven_two_zero_border_head e a
    (exitCarry E.reverse 0) (exitCarry A.reverse 0) he hv hs hEr hAr ha
  have ha9 : a=9 := by
    simpa only [he18,Nat.reduceAdd,Nat.reduceMod] using ha
  have hAlignedHead : e=(z+1)%10+(z+exitCarry P.reverse 1)%10 := by
    have hh := congrArg (fun B : List Nat => B.headD 0) hYword
    simpa only [hYcons,hZword,aligned_cons,List.headD_cons] using hh
  have h18 : 18=(z+1)%10+(z+exitCarry P.reverse 1)%10 := by
    simpa only [he18] using hAlignedHead
  have hsource := aligned_low_zero_eighteen_source z
    (exitCarry P.reverse 1) hz hu hZrScalar h18
  have hz8 := hsource.1
  have hPr := hsource.2
  have hZ8 : Z=8::P := by simpa only [hz8] using hZword
  have hY18 : Y=18::E := by simpa only [he18] using hYcons
  have hH9 : H=9::A := by simpa only [ha9] using hHword
  have hPf : exitCarry P 0=1 := by
    simpa only [hZ8,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hZf
  have hPne : P≠[] := by
    intro hn
    have hh := hPf
    rw [hn] at hh
    change (0:Nat)=1 at hh
    omega
  have hEword : E=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 := by
    have hh := congrArg List.tail hYword
    simpa only [hY18,hZ8,aligned_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv] using hh
  have hEne : E≠[] := by
    intro hn
    have hlen : E.length=P.length := by
      rw [hEword]
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    apply hPne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hlen.symm
  have hAf : exitCarry A 0=0 := by
    simpa only [hH9,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hHf
  have hArOne : exitCarry A.reverse 0=1 := by
    rw [ha9] at hAr
    omega
  have hAne : A≠[] := by
    intro hn
    have hh := hArOne
    rw [hn] at hh
    change (0:Nat)=1 at hh
    omega
  have heMod : (18+exitCarry E.reverse 0)%10=8+exitCarry E.reverse 0 := by omega
  have hhi : (digits (18::E).reverse 0).reverse=
      (8+exitCarry E.reverse 0)::(digits E.reverse 0).reverse := by
    simpa only [heMod] using (ffba_twelve_nine_nine_reverse_digits_cons 18 E 0)
  have htail : sevenTwoPhase48Tail E=A++[4] := by
    have hh := hzero
    rw [hY18,hH9] at hh
    rw [hhi] at hh
    have ht := congrArg List.tail hh
    simpa only [sevenTwoPhase48Tail,digits,exitCarry,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons] using ht
  exact ⟨hZ,hY,hH,hYword,hmap,hZf,hZr,hYr,hHf,hHr,
    P,E,A,hZ8,hY18,hH9,hP,hE,hA,hPne,hEne,hAne,hPf,hPr,hEword,hAf,hArOne,htail⟩

private theorem phase46_seven_zero_eight_scalar
    (w u n d : Nat)
    (hw : 4≤w) (hu : u≤1) (hn : n≤18) (hd : d≤1)
    (hcarry : (w+u)/10=0) (hnword : n=2*w+u)
    (hhead : 8=(n+1)%10+6+(n+d)/10) :
    w=5 ∧ u=0 ∧ n=10 := by
  have _ := hcarry
  by_cases hsmall : n<10
  · by_cases hn9 : n=9
    · rw [hn9] at hhead
      simp only [Nat.reduceAdd,Nat.reduceMod] at hhead
      omega
    · have hm : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
      have hdiv : (n+d)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hm,hdiv] at hhead
      omega
  · have hm : (n+1)%10=n-9 := by omega
    have hdiv : (n+d)/10=1 := by omega
    rw [hm,hdiv] at hhead
    omega

abbrev SevenTwoPhase46Sources (M W N Z : List Nat) : Prop :=
  bounded M ∧ bounded W ∧ bounded N ∧
  M≠[] ∧ sevenFollowingResidual M 0=W++[16] ∧
  exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
  N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1 ∧
  Z=sevenPhase46Residual N 0 0 ∧ Z.headD 0=8 ∧
  ∃ R T,
    W=5::R ∧ N=10::T ∧ bounded R ∧ bounded T ∧ R≠[] ∧ T≠[] ∧
    exitCarry R 0=1 ∧ exitCarry R.reverse 1=0 ∧
    T=N152CarrySeparation.NeutralRunInverse.aligned R 0 1 ∧
    exitCarry N.reverse 1=1 ∧ Z=8::sevenTwoPhase46Tail T

/-- The earlier terminal16 equation excludes the otherwise possible
W-head0 source of Z-head8. The full phase46 tail collar remains. -/
theorem phase46_seven_zero_eight_complete
    (M W N Z : List Nat)
    (hM : bounded M) (hW : bounded W) (hN : bounded N)
    (hMne : M≠[]) (h44 : sevenFollowingResidual M 0=W++[16])
    (hWf : exitCarry W 0=1) (hWr : exitCarry W.reverse 1=0)
    (hNword : N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1)
    (hZword : Z=sevenPhase46Residual N 0 0) (hz8 : Z.headD 0=8) :
    SevenTwoPhase46Sources M W N Z := by
  have hWne : W≠[] := by
    intro hn
    have hh := hWf
    rw [hn] at hh
    change (0:Nat)=1 at hh
    omega
  have hNne : N≠[] := by
    intro hn
    have hlen : N.length=W.length := by
      rw [hNword]
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    apply hWne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hlen.symm
  obtain ⟨m,B,hMword⟩ := List.exists_cons_of_ne_nil hMne
  obtain ⟨w,R,hWword⟩ := List.exists_cons_of_ne_nil hWne
  obtain ⟨n,T,hNcons⟩ := List.exists_cons_of_ne_nil hNne
  have hR : bounded R := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem w hx
  have hT : bounded T := by
    intro x hx
    apply hN x
    rw [hNcons]
    exact List.mem_cons_of_mem n hx
  have hn : n≤18 := hN n (by rw [hNcons]; exact List.mem_cons_self)
  have hu : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hd : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hwlow : 4≤w := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h44
    have hw : w=(m+1)%10+4+exitCarry (m::B).reverse 0 := by
      simpa only [sevenFollowingResidual,hMword,hWword,digits,
        List.cons_append,List.zipWith_cons_cons,List.headD_cons,
        Nat.add_zero,Nat.add_assoc] using hh.symm
    omega
  have hWrScalar : (w+exitCarry R.reverse 1)/10=0 := by
    simpa only [hWword,List.reverse_cons,exit_append,exitCarry] using hWr
  have hwmod : w%10=w := Nat.mod_eq_of_lt (by omega)
  have hsumMod : (w+exitCarry R.reverse 1)%10=w+exitCarry R.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hnlinear : n=2*w+exitCarry R.reverse 1 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hNword
    have hnfirst : n=w%10+(w+exitCarry R.reverse 1)%10 := by
      simpa only [hNcons,hWword,aligned_cons,List.headD_cons,Nat.add_zero] using hh
    rw [hwmod,hsumMod] at hnfirst
    omega
  have hzScalar : 8=(n+1)%10+6+(n+exitCarry T.reverse 1)/10 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hZword
    simpa only [hz8,sevenPhase46Residual,hNcons,digits,
      List.reverse_cons,exit_append,exitCarry,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceMul,Nat.add_zero,
      Nat.zero_add,Nat.add_assoc] using hh
  have hscalar := phase46_seven_zero_eight_scalar w (exitCarry R.reverse 1)
    n (exitCarry T.reverse 1) hwlow hu hn hd hWrScalar hnlinear hzScalar
  have hw5 := hscalar.1
  have hRr := hscalar.2.1
  have hn10 := hscalar.2.2
  have hW5 : W=5::R := by simpa only [hw5] using hWword
  have hN10 : N=10::T := by simpa only [hn10] using hNcons
  have hRf : exitCarry R 0=1 := by
    simpa only [hW5,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWf
  have hRne : R≠[] := by
    intro hn
    have hh := hRf
    rw [hn] at hh
    change (0:Nat)=1 at hh
    omega
  have hTword : T=N152CarrySeparation.NeutralRunInverse.aligned R 0 1 := by
    have hh := congrArg List.tail hNword
    simpa only [hN10,hW5,aligned_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv] using hh
  have hTne : T≠[] := by
    intro hn
    have hlen : T.length=R.length := by
      rw [hTword]
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    apply hRne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hlen.symm
  have hNr : exitCarry N.reverse 1=1 := by
    have hh : (10+exitCarry T.reverse 1)/10=1 := by omega
    simpa only [hN10,List.reverse_cons,exit_append,exitCarry] using hh
  have hN10r : exitCarry (10::T).reverse 1=1 := by
    simpa only [hN10] using hNr
  have hmod : (10+exitCarry T.reverse 1)%10=exitCarry T.reverse 1 := by omega
  have hhi : (digits (10::T).reverse 1).reverse=
      exitCarry T.reverse 1::(digits T.reverse 1).reverse := by
    simpa only [hmod] using (ffba_twelve_nine_nine_reverse_digits_cons 10 T 1)
  have hZtail : Z=8::sevenTwoPhase46Tail T := by
    have hh := hZword
    rw [hN10] at hh
    unfold sevenPhase46Residual at hh
    rw [hhi,hN10r] at hh
    simpa only [sevenTwoPhase46Tail,digits,exitCarry,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      List.cons_append,List.zipWith_cons_cons] using hh
  exact ⟨hM,hW,hN,hMne,h44,hWf,hWr,hNword,hZword,hz8,
    R,T,hW5,hN10,hR,hT,hRne,hTne,hRf,hRr,hTword,hNr,hZtail⟩

def SevenTwoEarlyRows (l u m r : Nat) : Prop :=
  (l=0 ∧ u=0 ∧ m=0) ∨ (l=4 ∧ u=1 ∧ m=9 ∧ r=1)

private theorem phase44_seven_zero_five_scalar
    (l u m r : Nat)
    (hu : u≤1) (hm : m≤18) (hr : r≤1)
    (hmword : m=2*l+u)
    (hhead : 5=(m+1)%10+4+(m+r)/10) :
    SevenTwoEarlyRows l u m r := by
  by_cases hsmall : m<9
  · have hmod : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
    have hdiv : (m+r)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hmod,hdiv] at hhead
    exact Or.inl (by omega)
  · by_cases hm9 : m=9
    · rw [hm9] at hhead
      simp only [Nat.reduceAdd,Nat.reduceMod] at hhead
      exact Or.inr (by omega)
    · have hmod : (m+1)%10=m-9 := by omega
      have hdiv : (m+r)/10=1 := by omega
      rw [hmod,hdiv] at hhead
      omega

abbrev SevenTwoPhase44Sources (L M W : List Nat) : Prop :=
  bounded L ∧ bounded M ∧ L≠[] ∧
  exitCarry L 0=0 ∧ exitCarry L.reverse 0=0 ∧
  M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 ∧
  sevenFollowingResidual M 0=W++[16] ∧ W.headD 0=5 ∧
  ∃ l A m B,
    L=l::A ∧ M=m::B ∧ bounded A ∧ bounded B ∧
    exitCarry A 0=0 ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 ∧
    SevenTwoEarlyRows l (exitCarry A.reverse 0) m (exitCarry B.reverse 0)

/-- Both earlier source rows retain the complete terminal16 equation.
The following suffixes are allowed to be empty. -/
theorem phase44_seven_zero_five_complete
    (L M W : List Nat)
    (hL : bounded L) (hM : bounded M) (hLne : L≠[])
    (hLf : exitCarry L 0=0) (hLr : exitCarry L.reverse 0=0)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0)
    (hmap : sevenFollowingResidual M 0=W++[16]) (hw5 : W.headD 0=5) :
    SevenTwoPhase44Sources L M W := by
  have hMne : M≠[] := by
    intro hn
    have hlen : M.length=L.length := by
      rw [hMword]
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
    apply hLne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hlen.symm
  have hWne : W≠[] := by
    intro hn
    have hh := hw5
    rw [hn] at hh
    change (0:Nat)=5 at hh
    omega
  obtain ⟨l,A,hLword⟩ := List.exists_cons_of_ne_nil hLne
  obtain ⟨m,B,hMcons⟩ := List.exists_cons_of_ne_nil hMne
  obtain ⟨w,R,hWword⟩ := List.exists_cons_of_ne_nil hWne
  have hA : bounded A := by
    intro x hx
    apply hL x
    rw [hLword]
    exact List.mem_cons_of_mem l hx
  have hB : bounded B := by
    intro x hx
    apply hM x
    rw [hMcons]
    exact List.mem_cons_of_mem m hx
  have hm : m≤18 := hM m (by rw [hMcons]; exact List.mem_cons_self)
  have hu : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hLrScalar : (l+exitCarry A.reverse 0)/10=0 := by
    simpa only [hLword,List.reverse_cons,exit_append,exitCarry] using hLr
  have hld : l/10=0 := Nat.div_eq_of_lt (by omega)
  have hlm : l%10=l := Nat.mod_eq_of_lt (by omega)
  have hlsum : (l+exitCarry A.reverse 0)%10=l+exitCarry A.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hmlinear : m=2*l+exitCarry A.reverse 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMword
    have hmfirst : m=l%10+(l+exitCarry A.reverse 0)%10 := by
      simpa only [hMcons,hLword,aligned_cons,List.headD_cons,Nat.add_zero] using hh
    rw [hlm,hlsum] at hmfirst
    omega
  have hw : w=5 := by simpa only [hWword,List.headD_cons] using hw5
  have hfirst : 5=(m+1)%10+4+(m+exitCarry B.reverse 0)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    simpa only [sevenFollowingResidual,hMcons,hWword,hw,digits,
      List.reverse_cons,exit_append,exitCarry,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh.symm
  have hrows := phase44_seven_zero_five_scalar l (exitCarry A.reverse 0)
    m (exitCarry B.reverse 0) hu hm hr hmlinear hfirst
  have hAf : exitCarry A 0=0 := by
    simpa only [hLword,exitCarry,Nat.add_zero,hld] using hLf
  have hBword : B=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 := by
    have hh := congrArg List.tail hMword
    simpa only [hMcons,hLword,aligned_cons,List.tail_cons,Nat.add_zero,hld] using hh
  exact ⟨hL,hM,hLne,hLf,hLr,hMword,hmap,hw5,
    l,A,m,B,hLword,hMcons,hA,hB,hAf,hBword,hrows⟩

abbrev SevenTwoOpeningTrace (Q : Nat → List Nat) : Prop :=
  ∃ L M W N Z Y H,
    Q 43=6::7::L ∧ Q 45=8::8::W ∧ Q 46=(16::N)++[14] ∧
    Q 47=14::Z ∧ Q 48=9::Y ∧ Q 49=2::H ∧
    SevenTwoPhase44Sources L M W ∧ SevenTwoPhase46Sources M W N Z ∧
    SevenTwoPhase48Sources Z Y H ∧
    ((Q 43).tail.tail.headD 0=0 ∨ (Q 43).tail.tail.headD 0=4) ∧
    (Q 45).tail.tail.headD 0=5 ∧ (Q 46).tail.headD 0=10 ∧
    (Q 47).tail.headD 0=8 ∧ exitCarry (Q 47).tail.tail.reverse 1=1 ∧
    (Q 48).tail.headD 0=18 ∧ (Q 49).tail.headD 0=9 ∧
    exitCarry (Q 49).tail.tail.reverse 0=1

/-- The complete preceding K7 trace stays first. Every new suffix is
identified by the same Q43/45/46/47/48/49 words before its ports are used. -/
theorem returning_phase43_seven_two_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (hz2 : (Q 49).headD 0=2) :
    SevenContinuationTrace Q ∧ SevenTwoOpeningTrace Q := by
  have hprior := returning_phase43_seven_later_sources Q h hsix hp hk7
  have hactual := hprior.2.2.2.2.2.2.2
  obtain ⟨hp6,ht1,hy7,hu0,L,U,W,V,c,
    hQ43,hL,hLne,hcdef,hc,hQ44,hQ45,hU,hUne,hUf,hUr,hUshape,
    hW,hWne,hWf,hWr,hW9,hVdef,hV,hQ46,h46map,hQ47,hQ48,h48map,
    hFollowing,h46,h48,hrows⟩ := hactual
  have hfirst :
      c=0 ∧ exitCarry W.reverse 1=0 ∧
      exitCarry (Q 47).tail.reverse 1=0 ∧
      (Q 48).headD 0=9 ∧ exitCarry (Q 48).tail.reverse 0=1 ∧
      exitCarry (Q 49).tail.reverse 0=1 := by
    rcases hrows with
      ⟨hc0,hq0,hr0,ha14,hb9,hv1,hzTwo,hk1⟩|
      ⟨hc0,hq1,hr1,ha15,hb12,hz5,hk0⟩|
      ⟨hc1,hq0,hr1,ha16,hb14,hz7,hk0⟩
    · exact ⟨hc0,hq0,hr0,hb9,hv1,hk1⟩
    · have hbad : (5:Nat)=2 := hz5.symm.trans hz2
      omega
    · have hbad : (7:Nat)=2 := hz7.symm.trans hz2
      omega
  obtain ⟨hc0,hq0,hZrActual,hQ48nine,hYrActual,hHrActual⟩ := hfirst
  have hLr : exitCarry L.reverse 0=0 := hcdef.symm.trans hc0
  obtain ⟨hSix,L0,M,c0,W0,hKword,hL0,hL0ne,hL0f,hc0def,hc0bound,
    hMdef0,hM,hMne,hKalign,hUshape0,hW0,hW0ne,hW0f,hW0r,hW09,
    hres44,hlenMW0,hlenL0W0⟩ := hFollowing
  have hLsame : L0=L := (List.cons.inj hKword).2.symm
  have hc00 : c0=0 := by
    have hh := hc0def
    rw [hLsame] at hh
    exact hh.symm.trans hLr
  have hU8 : U=8::W := by simpa only [hc0,Nat.add_zero] using hUshape
  have hU08 : U=8::W0 := by simpa only [hc00,Nat.add_zero] using hUshape0
  have hWsame : W0=W := (List.cons.inj (hU08.symm.trans hU8)).2
  have hMdef : M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 := by
    simpa only [hLsame] using hMdef0
  have hLf : exitCarry L 0=0 := by simpa only [hLsame] using hL0f
  have hres44zero : sevenFollowingResidual M 0=W++[16] := by
    simpa only [hc00,hWsame] using hres44
  have h46zero : SevenPhase46Sources W V (Q 47) 0 0 := by
    simpa only [hc0,hq0] using h46
  obtain ⟨N,Z,hNdef,hN,hNne,hNlen,hVshape,hQ47shape,
    hZdef,hZ,hZtwo,hZlen,hZf⟩ := h46zero
  have hV16 : V=16::N := by
    simpa only [Nat.reduceMul,Nat.add_zero] using hVshape
  have hQ47fourteen : Q 47=14::Z := by
    simpa only [Nat.reduceMul,Nat.add_zero] using hQ47shape
  have hQ47tail : (Q 47).tail=Z := by
    simp only [hQ47fourteen,List.tail_cons]
  have hZr : exitCarry Z.reverse 1=0 := by
    simpa only [hQ47tail] using hZrActual
  have h48zero : SevenPhase48Sources Z (Q 48) (Q 49) 0 0 := by
    simpa only [hc0,hq0,hQ47tail] using h48
  obtain ⟨hDword,hFull48,r,b,z,Y,H,hrdef,hr,hbdef,hblo,hbhi,
    hYdef,hY,hYlen,hQ48shape,hQ49shape,hH,hHtwo,hHlen,hHf,hHr,hres48,hLate⟩ := h48zero
  have hb9 : b=9 := by simpa only [hQ48shape,List.headD_cons] using hQ48nine
  have hzTwo : z=2 := by simpa only [hQ49shape,List.headD_cons] using hz2
  have hQ48nineWord : Q 48=9::Y := by simpa only [hb9] using hQ48shape
  have hQ49two : Q 49=2::H := by simpa only [hzTwo] using hQ49shape
  have hYrOne : exitCarry Y.reverse 0=1 := by
    simpa only [hQ48shape,List.tail_cons] using hYrActual
  have hHrOne : exitCarry H.reverse 0=1 := by
    simpa only [hQ49shape,List.tail_cons] using hHrActual
  have hresNine : sevenPhase48Residual Y 9=H++[4] := by
    simpa only [hb9] using hres48
  have h48new := phase48_seven_two_complete Z Y H hZ hY hH hYdef
    hresNine hZf hZr hYrOne hHf hHrOne
  have h48keep := h48new
  obtain ⟨_,_,_,_,_,_,_,_,_,_,P,E,A,hZ8,hY18,hH9,
    hP,hE,hA,hPne,hEne,hAne,hPf,hPr,hEdef,hAf,hAr,h48tail⟩ := h48new
  have hzEight : Z.headD 0=8 := by simp only [hZ8,List.headD_cons]
  have h46new := phase46_seven_zero_eight_complete M W N Z
    hM hW hN hMne hres44zero hWf hq0 hNdef hZdef hzEight
  have h46keep := h46new
  obtain ⟨_,_,_,_,_,_,_,_,_,_,R,T,hW5,hN10,hR,hT,hRne,hTne,
    hRf,hRr,hTdef,hNr,h46tail⟩ := h46new
  have hwFive : W.headD 0=5 := by simp only [hW5,List.headD_cons]
  have h44new := phase44_seven_zero_five_complete L M W hL hM hLne
    hLf hLr hMdef hres44zero hwFive
  have h44keep := h44new
  obtain ⟨_,_,_,_,_,_,_,_,l,A0,m,B0,hLword,hMword,hA0,hB0,hA0f,hB0def,hEarly⟩ := h44new
  have hLchoice : L.headD 0=0 ∨ L.headD 0=4 := by
    rcases hEarly with ⟨hl0,_,_⟩|⟨hl4,_,_,_⟩
    · exact Or.inl (by simpa only [hLword,List.headD_cons] using hl0)
    · exact Or.inr (by simpa only [hLword,List.headD_cons] using hl4)
  have hQ45double : Q 45=8::8::W :=
    hQ45.trans (congrArg (fun X : List Nat => 8::X) hU8)
  have hQ46full : Q 46=(16::N)++[14] := by
    simpa only [hV16] using hQ46
  have hQ43third : (Q 43).tail.tail.headD 0=0 ∨ (Q 43).tail.tail.headD 0=4 := by
    simpa only [hQ43,List.tail_cons] using hLchoice
  have hQ45third : (Q 45).tail.tail.headD 0=5 := by
    simpa only [hQ45double,List.tail_cons] using hwFive
  have hQ46second : (Q 46).tail.headD 0=10 := by
    simp only [hQ46full,hN10,List.cons_append,List.tail_cons,List.headD_cons]
  have hQ47second : (Q 47).tail.headD 0=8 := by
    simpa only [hQ47fourteen,List.tail_cons] using hzEight
  have hQ47following : exitCarry (Q 47).tail.tail.reverse 1=1 := by
    simpa only [hQ47fourteen,hZ8,List.tail_cons] using hPr
  have hQ48second : (Q 48).tail.headD 0=18 := by
    simp only [hQ48nineWord,hY18,List.tail_cons,List.headD_cons]
  have hQ49second : (Q 49).tail.headD 0=9 := by
    simp only [hQ49two,hH9,List.tail_cons,List.headD_cons]
  have hQ49following : exitCarry (Q 49).tail.tail.reverse 0=1 := by
    simpa only [hQ49two,hH9,List.tail_cons] using hAr
  have hnew : SevenTwoOpeningTrace Q :=
    ⟨L,M,W,N,Z,Y,H,hQ43,hQ45double,hQ46full,hQ47fourteen,
      hQ48nineWord,hQ49two,h44keep,h46keep,h48keep,hQ43third,
      hQ45third,hQ46second,hQ47second,hQ47following,hQ48second,
      hQ49second,hQ49following⟩
  exact ⟨hprior,hnew⟩

/-- Retain the original terminal2/phase33-second9 interface and its full
continuation, with both the K7 and Q49-head2 hypotheses explicit. -/
theorem returning_phase12_two_second9_seven_two_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (hz2 : (Q 49).headD 0=2) :
    SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧ SevenTwoOpeningTrace Q := by
  have hkeep := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hsix : (Q 37).tail.headD 0=6 := hkeep.1.2.1.2.2.1
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 := hkeep.2.2.2.2.1
  exact ⟨hkeep,returning_phase43_seven_two_opening Q h hsix hp hk7 hz2⟩

#print axioms phase48_seven_two_complete
#print axioms phase46_seven_zero_eight_complete
#print axioms phase44_seven_zero_five_complete
#print axioms returning_phase43_seven_two_opening
#print axioms returning_phase12_two_second9_seven_two_opening
end PhaseFortyThreeSevenTwoOpening
end UniformCapLeftTailDynamics
