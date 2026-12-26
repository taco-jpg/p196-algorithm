import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import Lean.PrivateName

/-! The three new raw phase48/47 lemmas extracted from the reviewed
43d24 physical source. Only accepted pre514 project imports are needed.
The original residual definition is copied exactly under a distinct name.
This module does not assert the physical K2 wrapper or existence of a cap. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyEightThirteenPullbackRaw

macro "ffba_phase48_raw_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

/-- Exact phase48 source residual, separated from later physical imports. -/
def phase48SourceResidual (Y : List Nat) (b : Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 0++[2+exitCarry Y 0])
    ((b+exitCarry Y.reverse 0)::(digits Y.reverse 0).reverse)

/-- The whole residual after the actual phase48 coefficient13. -/
def phase48ThirteenResidual (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[2+exitCarry B 1])
    (((13+exitCarry B.reverse 0)%10)::(digits B.reverse 0).reverse)

private theorem phase48_thirteen_factor (B : List Nat) :
    phase48SourceResidual (13::B) 5=
      (3+(5+(13+exitCarry B.reverse 0)/10))::phase48ThirteenResidual B := by
  have hhi := ffba_phase48_raw_reverse_digits_cons 13 B 0
  unfold phase48SourceResidual phase48ThirteenResidual
  rw [hhi]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

private theorem phase48_thirteen_head_scalar
    (b e q r : Nat) (hb : b≤18) (he : e≤1) (hq : q≤1)
    (hqdef : q=(b+e)/10) (hr : r=0 ∨ r=4)
    (hmap : r=(b+1)%10+(13+q)%10) :
    r=4 ∧ ((b=0 ∧ q=0) ∨ (b=9 ∧ e=1 ∧ q=1)) := by
  have hm13 : (13+q)%10=3+q := by omega
  rw [hm13] at hmap
  have hr4 : r=4 := by rcases hr with hh|hh <;> omega
  refine ⟨hr4,?_⟩
  by_cases hb9 : b=9
  · have hqe : q=e := by
      rw [hb9] at hqdef
      omega
    have hq1 : q=1 := by
      have hh : r=3+q := by
        simpa only [hb9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hmap
      omega
    exact Or.inr ⟨hb9,by omega,hq1⟩
  · by_cases hsmall : b<10
    · have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      have hq0 : q=0 := by
        have hh : (b+e)/10=0 := Nat.div_eq_of_lt (by omega)
        exact hqdef.trans hh
      rw [hm,hq0] at hmap
      exact Or.inl ⟨by omega,hq0⟩
    · have hm : (b+1)%10=b-9 := by omega
      have hq1 : q=1 := by omega
      rw [hm,hq1] at hmap
      exact False.elim (by omega)

/-- Necessary actual-word ports. Z is the phase47 tail, Y the phase48
tail, and R the phase49 double tail. All following outlets are genuine. -/
abbrev Phase48ThirdPorts (Z Y R : List Nat) : Prop :=
  R.headD 0=4 ∧
    ((Z.tail.headD 0=0 ∧ exitCarry Z.tail.tail.reverse 1=0 ∧
       Y.tail.headD 0=0 ∧ exitCarry Y.tail.reverse 0=0) ∨
     (Z.tail.headD 0=4 ∧ exitCarry Z.tail.tail.reverse 1=1 ∧
       Y.tail.headD 0=9 ∧ exitCarry Y.tail.tail.reverse 0=1 ∧
       exitCarry Y.tail.reverse 0=1))

/-- Keep the complete original map, its full shortened residual and the
same aligned words, alongside the literal decompositions. -/
abbrev Phase48ThirdSources (Z Y R : List Nat) : Prop :=
  Phase48ThirdPorts Z Y R ∧
  Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
  phase48SourceResidual Y 5=(9::R)++[4] ∧
  ∃ (G B F E A : List Nat) (g b : Nat),
    Z=6::G ∧ Y=13::B ∧ G=g::F ∧ B=b::E ∧ R=4::A ∧
    bounded G ∧ bounded B ∧ bounded F ∧ bounded E ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 ∧
    exitCarry G.reverse 1=0 ∧
    phase48ThirteenResidual B=R++[4]

/-- The coefficient13 contributes at least3 to the same next target
cell, excluding the actual r0 arm. No new nonempty physical premise is used. -/
theorem phase48_thirteen_actual_pullback
    (Z Y R : List Nat)
    (hZ : bounded Z) (hY : bounded Y)
    (hZtwo : 2≤Z.length) (hYtwo : 2≤Y.length)
    (hZhead : Z.headD 0=6) (hZnext : exitCarry Z.tail.reverse 1=0)
    (hYhead : Y.headD 0=13)
    (hYmap : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)
    (hmap : phase48SourceResidual Y 5=(9::R)++[4])
    (hRne : R≠[]) (hRheads : R.headD 0=0 ∨ R.headD 0=4) :
    Phase48ThirdSources Z Y R := by
  have hZne : Z≠[] := by
    intro hh
    simp only [hh,List.length_nil] at hZtwo
    omega
  have hYne : Y≠[] := by
    intro hh
    simp only [hh,List.length_nil] at hYtwo
    omega
  obtain ⟨z,G,hZcons⟩ := List.exists_cons_of_ne_nil hZne
  obtain ⟨y,B,hYcons⟩ := List.exists_cons_of_ne_nil hYne
  have hz6 : z=6 := by simpa only [hZcons,List.headD_cons] using hZhead
  have hy13 : y=13 := by simpa only [hYcons,List.headD_cons] using hYhead
  subst z y
  have hGne : G≠[] := by
    intro hh
    simp only [hZcons,hh,List.length_cons,List.length_nil] at hZtwo
    omega
  have hBne : B≠[] := by
    intro hh
    simp only [hYcons,hh,List.length_cons,List.length_nil] at hYtwo
    omega
  obtain ⟨g,F,hGcons⟩ := List.exists_cons_of_ne_nil hGne
  obtain ⟨b,E,hBcons⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨r,A,hRcons⟩ := List.exists_cons_of_ne_nil hRne
  have hG : bounded G := by
    intro a ha
    apply hZ a
    rw [hZcons]
    exact List.mem_cons_of_mem 6 ha
  have hB : bounded B := by
    intro a ha
    apply hY a
    rw [hYcons]
    exact List.mem_cons_of_mem 13 ha
  have hF : bounded F := by
    intro a ha
    apply hG a
    rw [hGcons]
    exact List.mem_cons_of_mem g ha
  have hE : bounded E := by
    intro a ha
    apply hB a
    rw [hBcons]
    exact List.mem_cons_of_mem b ha
  have hb : b≤18 := hB b (by rw [hBcons]; simp)
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hq : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hu : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hBalign : B=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 := by
    have hh := congrArg List.tail hYmap
    simpa only [hYcons,hZcons,aligned_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv] using hh
  have hGzero : exitCarry G.reverse 1=0 := by
    simpa only [hZcons,List.tail_cons] using hZnext
  have hresidual : phase48ThirteenResidual B=R++[4] := by
    have hh := congrArg List.tail hmap
    rw [hYcons,phase48_thirteen_factor] at hh
    simpa only [List.cons_append,List.tail_cons] using hh
  have hqdef : exitCarry B.reverse 0=(b+exitCarry E.reverse 0)/10 := by
    rw [hBcons]
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hrmap : r=(b+1)%10+(13+exitCarry B.reverse 0)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hresidual
    rw [hBcons,hRcons] at hh
    rw [hqdef]
    simpa only [phase48ThirteenResidual,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry] using hh.symm
  have hrset : r=0 ∨ r=4 := by
    simpa only [hRcons,List.headD_cons] using hRheads
  obtain ⟨hr4,hbrows⟩ := phase48_thirteen_head_scalar
    b (exitCarry E.reverse 0) (exitCarry B.reverse 0) r
    hb he hq hqdef hrset hrmap
  have hRfour : R=4::A := by simpa only [hr4] using hRcons
  have hgzero : (g+exitCarry F.reverse 1)/10=0 := by
    have hh := hGzero
    rw [hGcons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hbmap : b=g%10+(g+exitCarry F.reverse 1)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hBalign
    rw [hBcons,hGcons] at hh
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have hsum : g+exitCarry F.reverse 1<10 := by omega
  have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hgum : (g+exitCarry F.reverse 1)%10=g+exitCarry F.reverse 1 :=
    Nat.mod_eq_of_lt hsum
  rw [hgm,hgum] at hbmap
  have hports : Phase48ThirdPorts Z Y R := by
    refine ⟨by simpa only [hRfour,List.headD_cons],?_⟩
    rcases hbrows with ⟨hb0,hq0⟩|⟨hb9,he1,hq1⟩
    · have hg0 : g=0 := by omega
      have hu0 : exitCarry F.reverse 1=0 := by omega
      left
      simpa only [hZcons,hYcons,hGcons,hBcons,List.tail_cons,List.headD_cons]
        using And.intro hg0 (And.intro hu0 (And.intro hb0 hq0))
    · have hg4 : g=4 := by omega
      have hu1 : exitCarry F.reverse 1=1 := by omega
      right
      simpa only [hZcons,hYcons,hGcons,hBcons,List.tail_cons,List.headD_cons]
        using And.intro hg4 (And.intro hu1 (And.intro hb9 (And.intro he1 hq1)))
  exact ⟨hports,hYmap,hmap,G,B,F,E,A,g,b,hZcons,hYcons,hGcons,hBcons,hRfour,
    hG,hB,hF,hE,hBalign,hGzero,hresidual⟩

#print axioms phase48_thirteen_actual_pullback
end PhaseFortyEightThirteenPullbackRaw
end UniformCapLeftTailDynamics
