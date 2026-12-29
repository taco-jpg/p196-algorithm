import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix
import Lean.PrivateName
import Init.Data.List.Nat.TakeDrop

/-! Common same-word phase34/36 opening below the actual phase37 prefix
8,6,6,8,12. Complete terminal maps and true carries are retained.
The accepted shifted-nine obstruction is reused without a new
source-word induction or a phase12-terminal premise. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelveTerminalSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFiveOnePullback
open PhaseThirtySixCommonInverseSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "common34_existing_zero_cell_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback
    `UniformCapLeftTailDynamics.PhaseThirtyFiveOnePullback.phase34_zero_cell_factor))

namespace PhaseThirtyFourThirtySixCommonSources

def phase34Scan (A : List Nat) (i p : Nat) : List Nat :=
  List.zipWith (·+·) (digits A i++[4+exitCarry A i])
    (p::(digits A.reverse 1).reverse)

theorem phase34_scan_cons (a : Nat) (A : List Nat) (i p : Nat) :
    phase34Scan (a::A) i p=((a+i)%10+p)::
      phase34Scan A ((a+i)/10) ((a+exitCarry A.reverse 1)%10) := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a A 1
  unfold phase34Scan
  rw [hh] <;> rfl

private theorem zip_add_comm (A B : List Nat) :
    List.zipWith (·+·) A B=List.zipWith (·+·) B A := by
  induction A generalizing B with
  | nil => cases B <;> rfl
  | cons a A ih =>
    cases B with
    | nil => rfl
    | cons b B =>
      simp only [List.zipWith_cons_cons,Nat.add_comm,ih]

private theorem phase34_scan_reverse (A : List Nat) (i p : Nat) :
    (phase34Scan A i p).reverse=
      List.zipWith (·+·) (digits A.reverse 1++[p])
        ((4+exitCarry A i)::(digits A i).reverse) := by
  have hlen : (digits A i++[4+exitCarry A i]).length=
      (p::(digits A.reverse 1).reverse).length := by simp [digits_length]
  unfold phase34Scan
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  exact zip_add_comm _ _

/-- The full reversed scan retains the actual forward-exit pad. -/
theorem phase34_nine_shifted_identity (A : List Nat) (hA : bounded A) :
    ShiftedNinePrefix.word (14::A.reverse) 5=
      9::(phase34Scan A 1 9).reverse := by
  have he : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hm : (14+exitCarry A 1)%10=4+exitCarry A 1 := by omega
  have hh : (digits (14::A.reverse).reverse 1).reverse=
      (4+exitCarry A 1)::(digits A 1).reverse := by
    simp only [List.reverse_cons,List.reverse_reverse,digits_append,
      digits,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,hm]
  unfold ShiftedNinePrefix.word
  rw [hh]
  simp only [digits,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd]
  rw [phase34_scan_reverse]

/-- The accepted shifted-nine theorem excludes these same two ports. -/
theorem phase34_nine_reverse_zero_impossible
    (A : List Nat) (hA : bounded A) (hImage : bounded (phase34Scan A 1 9))
    (hsource : exitCarry A.reverse 1=0)
    (htarget : exitCarry (phase34Scan A 1 9).reverse 1=0) : False := by
  have hword := phase34_nine_shifted_identity A hA
  have hInput : bounded (14::A.reverse) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hA x (List.mem_reverse.mp hx)
  have hOutput : bounded (ShiftedNinePrefix.word (14::A.reverse) 5) := by
    intro x hx
    rw [hword] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hImage x (List.mem_reverse.mp hx)
  have hSource : exitCarry (14::A.reverse) 0=0 := hsource
  have hOne := ShiftedNinePrefix.source_zero_target_one
    (14::A.reverse) 5 hInput hSource hOutput
  rw [hword] at hOne
  change exitCarry (phase34Scan A 1 9).reverse 1=1 at hOne
  omega

abbrev OpeningRows (j k r : Nat) : Prop :=
  (j=2 ∧ k=11 ∧ r=1) ∨ (j=2 ∧ k=16 ∧ r=0) ∨
  (j=7 ∧ k=1 ∧ r=1) ∨ (j=7 ∧ k=6 ∧ r=0)

private theorem aligned_two_scalar
    (j k r u v : Nat) (hj : j≤18) (hk : k≤18) (hr : r≤1)
    (hzero : (j+(k+r)/10)/10=0)
    (hu : u=j%10+(j+(k+r)/10)%10)
    (hv : v=(k+j/10)%10+(k+r)%10)
    (huSet : u=5 ∨ u=14) (hvSet : v=3 ∨ v=12) :
    OpeningRows j k r := by
  have hq : (k+r)/10≤1 := by omega
  have hj9 : j≤9 := by omega
  have hjd : j/10=0 := Nat.div_eq_of_lt (by omega)
  have hjm : j%10=j := Nat.mod_eq_of_lt (by omega)
  have hjqm : (j+(k+r)/10)%10=j+(k+r)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hjm,hjqm] at hu
  rw [hjd,Nat.add_zero] at hv
  have hFirst : (j=2 ∧ (k+r)/10=1) ∨ (j=7 ∧ (k+r)/10=0) := by
    rcases huSet with h5 | h14
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  rcases hFirst with ⟨hj2,hq1⟩ | ⟨hj7,hq0⟩
  · have hk9 : 9≤k := by omega
    have hknine : k≠9 := by
      intro h9
      have hr1 : r=1 := by omega
      have hv9 : v=9 := by
        simpa only [h9,hr1,Nat.reduceAdd,Nat.reduceMod] using hv
      rcases hvSet with h3 | h12 <;> omega
    have hk10 : 10≤k := by omega
    have hkm : k%10=k-10 := by omega
    have hkrm : (k+r)%10=k+r-10 := by omega
    rw [hkm,hkrm] at hv
    rcases hvSet with h3 | h12
    · exact Or.inl ⟨hj2,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨hj2,by omega,by omega⟩)
  · have hklt : k<10 := by omega
    have hkrlt : k+r<10 := by omega
    rw [Nat.mod_eq_of_lt hklt,Nat.mod_eq_of_lt hkrlt] at hv
    rcases hvSet with h3 | h12
    · exact Or.inr (Or.inr (Or.inl ⟨hj7,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hj7,by omega,by omega⟩))

/-- These rows use the actual aligned word and the full terminal4 cut. -/
theorem phase36_aligned_opening_rows
    (J U T : List Nat) (hJ : bounded J) (hU : bounded U)
    (hJr : exitCarry J.reverse 1=0)
    (hUword : U=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (hmap : phase18Prefix U=(8::6::6::8::12::T)++[4]) :
    ∃ j k A, J=j::k::A ∧ bounded A ∧
      OpeningRows j k (exitCarry A.reverse 1) := by
  obtain ⟨a0,a1,a2,a3,b,R,hUshape,hR,hRne,ha0,ha1,ha2,ha3,
    hb,hbi,hcut,hstate⟩ :=
    phase36_eight_six_six_eight_twelve_source_prefix U T hU hmap
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned J 0 1=
      a2::a3::b::R :=
    (List.cons.inj (List.cons.inj (hUword.symm.trans hUshape)).2).2
  cases J with
  | nil =>
    have hbad : ([] : List Nat)=a2::a3::b::R := hAligned
    cases hbad
  | cons j B =>
    have hj : j≤18 := hJ j List.mem_cons_self
    have hB : bounded B := fun x hx => hJ x (List.mem_cons_of_mem j hx)
    cases B with
    | nil =>
      have hbad := congrArg List.length hAligned
      simp only [N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil] at hbad
      omega
    | cons k A =>
      have hk : k≤18 := hB k List.mem_cons_self
      have hA : bounded A := fun x hx => hB x (List.mem_cons_of_mem k hx)
      have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hzero : (j+(k+exitCarry A.reverse 1)/10)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hJr
      have hu : a2=j%10+(j+(k+exitCarry A.reverse 1)/10)%10 := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hAligned
        simpa only [aligned_cons,List.headD_cons,Nat.add_zero,
          List.reverse_cons,exit_append,exitCarry] using hh.symm
      have hv : a3=(k+j/10)%10+(k+exitCarry A.reverse 1)%10 := by
        have hh := congrArg (fun X : List Nat => X.tail.headD 0) hAligned
        simpa only [aligned_cons,List.tail_cons,List.headD_cons,Nat.add_zero]
          using hh.symm
      exact ⟨j,k,A,rfl,hA,
        aligned_two_scalar j k (exitCarry A.reverse 1) a2 a3
          hj hk hr hzero hu hv ha2 ha3⟩

abbrev TwoSevenSources (a f m p j : Nat) : Prop :=
  (a=10 ∧ f=1 ∧ m=2 ∧ p=0 ∧ j=2) ∨
  (a=15 ∧ f=0 ∧ m=11 ∧ p=1 ∧ j=2) ∨
  (a=13 ∧ f=0 ∧ m=7 ∧ p=0 ∧ j=7) ∨
  (a=17 ∧ f=1 ∧ m=16 ∧ p=1 ∧ j=7)

private theorem phase34_two_seven_scalar
    (a f m p r j : Nat) (ha : a≤18) (hf : f≤1) (hr : r≤1)
    (hsource : (a+f)/10=1)
    (hm : m=(a+1)%10+(a+f)%10) (hmb : m≤18)
    (hp : p=(m+r)/10) (hcell : m%10+p=j) (hj : j=2 ∨ j=7) :
    TwoSevenSources a f m p j := by
  have ha9 : 9≤a := by omega
  have hane : a≠9 := by
    intro h9
    have hf1 : f=1 := by omega
    have hm0 : m=0 := by
      simpa only [h9,hf1,Nat.reduceAdd,Nat.reduceMod] using hm
    have hp0 : p=0 := by omega
    rcases hj with h2 | h7 <;> omega
  have ha10 : 10≤a := by omega
  have ham : (a+1)%10=a+1-10 := by omega
  have hafm : (a+f)%10=a+f-10 := by omega
  have hlin : m+19=2*a+f := by
    rw [ham,hafm] at hm
    omega
  by_cases hsmall : m<10
  · have hmm : m%10=m := Nat.mod_eq_of_lt hsmall
    rw [hmm] at hcell
    have hp0 : p=0 := by omega
    rcases hj with hj2 | hj7
    · exact Or.inl ⟨by omega,by omega,by omega,hp0,hj2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,hp0,hj7⟩))
  · have hmm : m%10=m-10 := by omega
    have hp1 : p=1 := by omega
    rw [hmm,hp1] at hcell
    rcases hj with hj2 | hj7
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hp1,hj2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,hp1,hj7⟩))

/-- The complete phase34 pullback keeps the actual K and aligned L. -/
theorem phase34_two_seven_pullback
    (K L A : List Nat) (j k : Nat)
    (hK : bounded K) (hKne : K≠[]) (hL : bounded L)
    (hKr : exitCarry K.reverse 1=1) (hKf : exitCarry K 1=1)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1)
    (hmap : phase34AfterFive (0::L)=(5::j::k::A)++[10])
    (hj : j=2 ∨ j=7) :
    ∃ a m B M, K=a::B ∧ L=m::M ∧ bounded B ∧ bounded M ∧
      M=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
      exitCarry B 1=1 ∧
      TwoSevenSources a (exitCarry B.reverse 1) m (exitCarry L.reverse 1) j ∧
      phase34AfterCell m M=(k::A)++[10] := by
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons a B =>
    have ha : a≤18 := hK a List.mem_cons_self
    have hB : bounded B := fun x hx => hK x (List.mem_cons_of_mem a hx)
    let f := exitCarry B.reverse 1
    have hf : f≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hsource : (a+f)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,f] using hKr
    let m := (a+1)%10+(a+f)%10
    let M := N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 1
    have hLfull : L=m::M := by
      simpa only [aligned_cons,m,f,M] using hLword
    have hLM : bounded (m::M) := by simpa only [hLfull] using hL
    have hm : m≤18 := hLM m List.mem_cons_self
    have hM : bounded M := fun x hx => hLM x (List.mem_cons_of_mem m hx)
    have hr : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
    have hp : exitCarry L.reverse 1=(m+exitCarry M.reverse 1)/10 := by
      simp only [hLfull,List.reverse_cons,exit_append,exitCarry]
    have hcut : (m%10+exitCarry (m::M).reverse 1)::
        phase34AfterCell m M=j::k::(A++[10]) := by
      have hh := hmap
      rw [hLfull,common34_existing_zero_cell_factor m M hLM] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    have hcell : m%10+exitCarry L.reverse 1=j := by
      simpa only [hLfull] using (List.cons.inj hcut).1
    have hresidual : phase34AfterCell m M=(k::A)++[10] :=
      (List.cons.inj hcut).2
    have hrows := phase34_two_seven_scalar a f m (exitCarry L.reverse 1)
      (exitCarry M.reverse 1) j ha hf hr hsource rfl hm hp hcell hj
    have ha10 : 10≤a := by
      rcases hrows with ⟨h10,_,_,_,_⟩ | ⟨h15,_,_,_,_⟩ |
        ⟨h13,_,_,_,_⟩ | ⟨h17,_,_,_,_⟩ <;> omega
    have had : (a+1)/10=1 := by omega
    have hMword : M=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 := by
      dsimp only [M]
      rw [had]
    have hBf : exitCarry B 1=1 := by
      simpa only [exitCarry,had] using hKf
    exact ⟨a,m,B,M,rfl,hLfull,hB,hM,hMword,hBf,hrows,hresidual⟩

private theorem phase34_small_pad_upper
    (M : List Nat) (m : Nat) (hM : bounded M) (hm : m=2 ∨ m=11) :
    (phase34AfterCell m M).headD 0≤12 := by
  cases M with
  | nil =>
    rcases hm with rfl | rfl <;>
      simp only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] <;> decide
  | cons n N =>
    have hr : exitCarry (n::N).reverse 1≤1 :=
      exit_bound (n::N).reverse 1 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
    have hnmod : (n+m/10)%10<10 := Nat.mod_lt _ (by decide)
    have hhead : (phase34AfterCell m (n::N)).headD 0=
        (n+m/10)%10+(m+exitCarry (n::N).reverse 1)%10 := rfl
    rw [hhead]
    rcases hm with rfl | rfl <;> omega

private theorem phase34_seven_pad_lower
    (M : List Nat) (hM : bounded M) :
    7≤(phase34AfterCell 7 M).headD 0 := by
  cases M with
  | nil => decide
  | cons n N =>
    have hr : exitCarry (n::N).reverse 1≤1 :=
      exit_bound (n::N).reverse 1 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
    have hhead : (phase34AfterCell 7 (n::N)).headD 0=
        n%10+(7+exitCarry (n::N).reverse 1)%10 := rfl
    rw [hhead]
    omega

private theorem phase34_sixteen_pad_lower
    (M : List Nat) (hM : bounded M) :
    6≤(phase34AfterCell 16 M).headD 0 := by
  cases M with
  | nil => decide
  | cons n N =>
    have hr : exitCarry (n::N).reverse 1≤1 :=
      exit_bound (n::N).reverse 1 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
    have hhead : (phase34AfterCell 16 (n::N)).headD 0=
        (n+1)%10+(16+exitCarry (n::N).reverse 1)%10 := rfl
    rw [hhead]
    omega

/-- The complete sixteen-source residual with output6 would retain
reverse outlet0 in both the source and its full nine-padded image. -/
theorem phase34_sixteen_six_reverse_impossible
    (M A : List Nat) (hM : bounded M) (hA : bounded A)
    (hAr : exitCarry A.reverse 1=0)
    (hmap : phase34AfterCell 16 M=(6::A)++[10]) : False := by
  cases M with
  | nil =>
    have hbad : (12:Nat)=6 := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceDiv,
        Nat.reduceAdd,Nat.reduceMod] using
        congrArg (fun X : List Nat => X.headD 0) hmap
    omega
  | cons n N =>
    have hn : n≤18 := hM n List.mem_cons_self
    have hN : bounded N := fun x hx => hM x (List.mem_cons_of_mem n hx)
    have hc : exitCarry (n::N).reverse 1≤1 :=
      exit_bound (n::N).reverse 1 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
    have hhead : (n+1)%10+(16+exitCarry (n::N).reverse 1)%10=6 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [phase34AfterCell,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.reduceDiv] using hh
    have hc0 : exitCarry (n::N).reverse 1=0 := by omega
    have hlow : (n+1)%10=0 := by omega
    have hrev : (n+exitCarry N.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hc0
    have hn9 : n=9 := by omega
    have hNr : exitCarry N.reverse 1=0 := by omega
    subst n
    have hscan : phase34AfterCell 16 (9::N)=6::phase34Scan N 1 9 := by
      change phase34Scan (9::N) 1 ((16+exitCarry (9::N).reverse 1)%10)=_
      rw [hc0,phase34_scan_cons,hNr] <;> rfl
    have htail : phase34Scan N 1 9=A++[10] := by
      rw [hscan] at hmap
      exact (List.cons.inj hmap).2
    have hImage : bounded (phase34Scan N 1 9) := by
      intro x hx
      rw [htail] at hx
      rcases List.mem_append.mp hx with ha | hten
      · exact hA x ha
      · have hx10 : x=10 := by simpa only [List.mem_singleton] using hten
        simpa only [hx10] using (by decide : (10:Nat)≤18)
    have hOut : exitCarry (phase34Scan N 1 9).reverse 1=0 := by
      simpa only [htail,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAr
    exact phase34_nine_reverse_zero_impossible N hN hImage hNr hOut

abbrev CommonOpeningSources (K L J U T : List Nat) : Prop :=
  bounded K ∧ K≠[] ∧ bounded L ∧ bounded J ∧ bounded U ∧
    exitCarry K.reverse 1=1 ∧ exitCarry K 1=1 ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=0 ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 ∧
    phase34AfterFive (0::L)=(5::J)++[10] ∧
    U=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    phase18Prefix U=(8::6::6::8::12::T)++[4] ∧
    ∃ a m B M A b R,
      K=a::B ∧ L=m::M ∧ J=2::11::A ∧
      bounded B ∧ bounded M ∧ bounded A ∧ A≠[] ∧
      M=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
      exitCarry B 1=1 ∧
      ((a=10 ∧ m=2 ∧ exitCarry B.reverse 1=1 ∧ exitCarry L.reverse 1=0) ∨
       (a=15 ∧ m=11 ∧ exitCarry B.reverse 1=0 ∧ exitCarry L.reverse 1=1)) ∧
      exitCarry A 1=1 ∧ exitCarry A.reverse 1=1 ∧
      phase34AfterCell m M=(11::A)++[10] ∧
      U=14::10::5::3::b::R ∧
      N152CarrySeparation.NeutralRunInverse.aligned A 1 1=b::R ∧
      bounded R ∧ R≠[] ∧ (b=9 ∨ b=18) ∧ b/10≤1 ∧
      T++[4]=phase36Scan R (b/10) ((b+exitCarry R.reverse 0)%10) ∧
      (b+exitCarry R.reverse 0)%10+b/10=9+exitCarry R.reverse 0

/-- The full same-word phase34/36 join leaves exactly J=2::11::A.
The initial four rows, both remaining K/L arms and all terminal cuts
are distinguished; no earlier phase12 hypothesis is introduced. -/
theorem phase34_phase36_two_eleven_sources
    (K L J U T : List Nat)
    (hK : bounded K) (hKne : K≠[]) (hL : bounded L)
    (hJ : bounded J) (hU : bounded U)
    (hKr : exitCarry K.reverse 1=1) (hKf : exitCarry K 1=1)
    (hJf : exitCarry J 0=1) (hJr : exitCarry J.reverse 1=0)
    (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1)
    (hcut34 : phase34AfterFive (0::L)=(5::J)++[10])
    (hUword : U=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (hcut36 : phase18Prefix U=(8::6::6::8::12::T)++[4]) :
    CommonOpeningSources K L J U T := by
  refine ⟨hK,hKne,hL,hJ,hU,hKr,hKf,hJf,hJr,hLword,hcut34,
    hUword,hcut36,?_⟩
  obtain ⟨j,k,A,hJword,hA,hRows⟩ :=
    phase36_aligned_opening_rows J U T hJ hU hJr hUword hcut36
  have hj : j=2 ∨ j=7 := by
    rcases hRows with ⟨hj2,_,_⟩ | ⟨hj2,_,_⟩ | ⟨hj7,_,_⟩ | ⟨hj7,_,_⟩
    · exact Or.inl hj2
    · exact Or.inl hj2
    · exact Or.inr hj7
    · exact Or.inr hj7
  obtain ⟨a,m,B,M,hKword,hLfull,hB,hM,hMword,hBf,hSources,hResidual⟩ :=
    phase34_two_seven_pullback K L A j k hK hKne hL hKr hKf hLword
      (by simpa only [hJword] using hcut34) hj
  have hHead : (phase34AfterCell m M).headD 0=k := by
    simpa only [List.cons_append,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hResidual
  have hGood : j=2 ∧ k=11 ∧ exitCarry A.reverse 1=1 := by
    rcases hRows with ⟨hj2,hk11,hr1⟩ | ⟨hj2,hk16,hr0⟩ |
      ⟨hj7,hk1,hr1⟩ | ⟨hj7,hk6,hr0⟩
    · exact ⟨hj2,hk11,hr1⟩
    · have hmSet : m=2 ∨ m=11 := by
        rcases hSources with ⟨_,_,hm2,_,_⟩ | ⟨_,_,hm11,_,_⟩ |
          ⟨_,_,_,_,hj7⟩ | ⟨_,_,_,_,hj7⟩
        · exact Or.inl hm2
        · exact Or.inr hm11
        · omega
        · omega
      have hUpper := phase34_small_pad_upper M m hM hmSet
      rw [hHead] at hUpper
      omega
    · rcases hSources with ⟨_,_,_,_,hj2⟩ | ⟨_,_,_,_,hj2⟩ |
        ⟨_,_,hm7,_,_⟩ | ⟨_,_,hm16,_,_⟩
      · omega
      · omega
      · have hLower := phase34_seven_pad_lower M hM
        rw [←hm7,hHead] at hLower
        omega
      · have hLower := phase34_sixteen_pad_lower M hM
        rw [←hm16,hHead] at hLower
        omega
    · rcases hSources with ⟨_,_,_,_,hj2⟩ | ⟨_,_,_,_,hj2⟩ |
        ⟨_,_,hm7,_,_⟩ | ⟨_,_,hm16,_,_⟩
      · omega
      · omega
      · have hLower := phase34_seven_pad_lower M hM
        rw [←hm7,hHead] at hLower
        omega
      · exact False.elim (phase34_sixteen_six_reverse_impossible M A hM hA hr0
          (by simpa only [hm16,hk6] using hResidual))
  obtain ⟨hj2,hk11,hAr⟩ := hGood
  subst j
  rw [hk11] at hJword hResidual
  have hAf : exitCarry A 1=1 := by
    simpa only [hJword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJf
  have hArms :
      (a=10 ∧ m=2 ∧ exitCarry B.reverse 1=1 ∧ exitCarry L.reverse 1=0) ∨
      (a=15 ∧ m=11 ∧ exitCarry B.reverse 1=0 ∧ exitCarry L.reverse 1=1) := by
    rcases hSources with ⟨ha,hf,hm,hp,_⟩ | ⟨ha,hf,hm,hp,_⟩ |
      ⟨_,_,_,_,h27⟩ | ⟨_,_,_,_,h27⟩
    · exact Or.inl ⟨ha,hm,hf,hp⟩
    · exact Or.inr ⟨ha,hm,hf,hp⟩
    · omega
    · omega
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned J 0 1=
      5::3::N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
    simp only [hJword,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hAr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  obtain ⟨a0,a1,a2,a3,b,R,hUshape,hR,hRne,ha0,ha1,ha2,ha3,
    hb,hbi,hcut,hstate⟩ :=
    phase36_eight_six_six_eight_twelve_source_prefix U T hU hcut36
  have hPair : N152CarrySeparation.NeutralRunInverse.aligned A 1 1=b::R := by
    have hh := hUword.symm.trans hUshape
    rw [hAligned] at hh
    exact (List.cons.inj (List.cons.inj
      (List.cons.inj (List.cons.inj hh).2).2).2).2
  have hAne : A≠[] := by
    intro hn
    have hbad : ([] : List Nat)=b::R := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hPair
    cases hbad
  have hUexact : U=14::10::5::3::b::R := by
    rw [hUword,hAligned,hPair]
  exact ⟨a,m,B,M,A,b,R,hKword,hLfull,hJword,hB,hM,hA,hAne,
    hMword,hBf,hArms,hAf,hAr,hResidual,hUexact,hPair,hR,hRne,hb,hbi,hcut,hstate⟩

abbrev Phase37CommonOpeningTrace (Q : Nat → List Nat) (T : List Nat) : Prop :=
  ∃ K L J,
    Q 33=12::9::K ∧ Q 34=5::0::L ∧ Q 35=7::5::J ∧
    Q 37=8::6::6::8::12::T ∧ CommonOpeningSources K L J (Q 36) T

/-- The eleven-field accepted coupling is retained without a phase12
premise. Its original K/L/J witnesses feed the same physical phase36 map. -/
theorem returning_phase37_eight_six_six_eight_twelve_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (T : List Nat) (h37prefix : Q 37=8::6::6::8::12::T) :
    Head12CompleteTrace Q ∧ Phase37CommonOpeningTrace Q T := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  have hSaved := hkeep
  obtain ⟨_,_,_,_,_,_,_,_,hterminal,_,hCouple⟩ := hSaved
  have hSix : (Q 37).tail.headD 0=6 := by
    simp only [h37prefix,List.tail_cons,List.headD_cons]
  have hFive : (Q 35).tail.headD 0=5 := by
    rcases hCouple with ⟨_,h5,_,_,_⟩ | ⟨_,_,hOther,_,_⟩
    · exact h5
    · rcases hOther with h8 | h9 <;> omega
  obtain ⟨T33,h33,hT33,hT33r,hT33f,hterms⟩ := hterminal
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,hLword,hL,h34,h35,hJ,hJne,
    hSourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,
    hVr,hVnine,hcut34,hcut36,hrest⟩ := hterms
  have hs5 : s=5 := by
    simpa only [h35,List.tail_cons,List.headD_cons] using hFive
  have hFront : b=9 ∧ u=0 ∧ exitCarry K.reverse 1=1 := by
    rcases hSourceRows with ⟨hb,hKr,hu,_,_⟩ | ⟨_,_,_,hs6,_⟩ | ⟨_,_,_,hs6,_⟩
    · exact ⟨hb,hu,hKr⟩
    · omega
    · omega
  obtain ⟨hb9,hu0,hKr⟩ := hFront
  have hV6 : V.headD 0=6 := by
    simpa only [h37,List.tail_cons] using hSix
  have he : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hJr : exitCarry J.reverse 1=0 := by
    have hh : 6=10+exitCarry J.reverse 1-4 := by
      simpa only [hs5,hV6,Nat.reduceMul] using hVhead
    rw [Nat.add_comm 10 (exitCarry J.reverse 1),
      Nat.add_sub_assoc (by decide : 4≤10) (exitCarry J.reverse 1)] at hh
    have hc : (0 : Nat)+6=exitCarry J.reverse 1+6 := hh
    exact (Nat.add_right_cancel hc).symm
  have hL11 : L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 := by
    simpa only [hb9,Nat.reduceAdd,Nat.reduceDiv] using hLword
  have hUword : Q 36=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
    simpa only [hs5,hJr,Nat.reduceMul,Nat.add_zero] using h36
  have h31 := hkeep.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hU,hMap36,_⟩ := h31
  have hRaw := phase34_phase36_two_eleven_sources K L J (Q 36) T
    hK hKne hL hJ hU hKr hKf hJf hJr hL11
    (by simpa only [hu0,hs5] using hcut34) hUword
    (hMap36.trans (congrArg (fun X : List Nat => X++[4]) h37prefix))
  have h33exact : Q 33=12::9::K := by rw [h33,hTb,hb9]
  have h34exact : Q 34=5::0::L := by simpa only [hu0] using h34
  have h35exact : Q 35=7::5::J := by simpa only [hs5] using h35
  exact ⟨hkeep,K,L,J,h33exact,h34exact,h35exact,h37prefix,hRaw⟩

end PhaseThirtyFourThirtySixCommonSources
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_scan_cons
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_nine_shifted_identity
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_nine_reverse_zero_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase36_aligned_opening_rows
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_two_seven_pullback
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_sixteen_six_reverse_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.phase34_phase36_two_eleven_sources
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixCommonSources.returning_phase37_eight_six_six_eight_twelve_sources
