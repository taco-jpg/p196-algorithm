import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneFiftyThreeComplete

/-! A uniform phase49--52 filter on the actual words.  The complete
phase50 terminal16 equation and the entire earlier trace are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete PhaseFiftyHeadExclusion
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyNineFiftyTwoHeadRows

/-- These are necessary rows of the actual head and following outlets. -/
def FortyNineFiftyTwoRows (a q b c k e : Nat) : Prop :=
  (a=0 ∧ q=1 ∧ b=2 ∧ c=3 ∧ k=0 ∧ e=6) ∨
  (a=2 ∧ q=1 ∧ b=6 ∧ c=7 ∧ k=1 ∧ e=15) ∨
  (a=5 ∧ q=0 ∧ b=11 ∧ c=3 ∧ k=0 ∧ e=6) ∨
  (a=7 ∧ q=0 ∧ b=15 ∧ c=7 ∧ k=1 ∧ e=15)

private theorem forty_nine_fifty_two_scalar
    (a q b u c k e : Nat)
    (hq : q≤1) (hu : u≤1) (haq : a+q<10)
    (hb : b=(a+1)%10+(a+q)%10)
    (hc : c=b%10+1+(b+u)/10)
    (hnext : FiftyOneHeadRows c k e) :
    FortyNineFiftyTwoRows a q b c k e := by
  have hcset : c=3 ∨ c=7 := by
    rcases hnext with ⟨h3,_,_⟩|⟨h7,_,_⟩
    · exact Or.inl h3
    · exact Or.inr h7
  have hmod : (a+q)%10=a+q := Nat.mod_eq_of_lt haq
  have ha8 : a≤8 := by
    by_cases hsmall : a≤8
    · exact hsmall
    · have ha9 : a=9 := by omega
      have hq0 : q=0 := by omega
      have hb9 : b=9 := by
        simpa only [ha9,hq0,Nat.reduceAdd,Nat.reduceMod] using hb
      have hc9 : c=10+(9+u)/10 := by
        simpa only [hb9,Nat.reduceMod,Nat.reduceAdd] using hc
      omega
  have ha1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
  have hblinear : b=2*a+q+1 := by
    rw [ha1,hmod] at hb
    omega
  have hbhi : b≤18 := by omega
  by_cases hsmall : b<10
  · have hb8 : b≤8 := by
      by_cases hbound : b≤8
      · exact hbound
      · have hb9 : b=9 := by omega
        have hc9 : c=10+(9+u)/10 := by
          simpa only [hb9,Nat.reduceMod,Nat.reduceAdd] using hc
        omega
    have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
    have hbu : (b+u)/10=0 := Nat.div_eq_of_lt (by omega)
    have hcsmall : c=b+1 := by
      simpa only [hbm,hbu,Nat.add_zero] using hc
    rcases hnext with ⟨h3,hk,he⟩|⟨h7,hk,he⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · have hb10 : 10≤b := by omega
    have hbm : b%10=b-10 := by omega
    have hbu : (b+u)/10=1 := by omega
    have hclarge : c=b-10+2 := by
      rw [hbm,hbu] at hc
      omega
    rcases hnext with ⟨h3,hk,he⟩|⟨h7,hk,he⟩
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Complete actual words, both source outlets, and the terminal16 map.
The recorded following parameters are literal outlets of these suffixes. -/
abbrev FortyNineFiftyTwoWords (A D E : List Nat) : Prop :=
  bounded A ∧ bounded D ∧ bounded E ∧
  exitCarry A 1=0 ∧ exitCarry A.reverse 0=0 ∧
  D=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 ∧
  phase50Prefix D=E++[16] ∧
  ∃ a : Nat, ∃ T : List Nat, ∃ b : Nat, ∃ X : List Nat,
    ∃ c : Nat, ∃ Y : List Nat,
    A=a::T ∧ D=b::X ∧ E=c::Y ∧
    bounded T ∧ bounded X ∧ bounded Y ∧
    X=N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 0 ∧
    (a+exitCarry T.reverse 0)/10=0 ∧
    b=(a+1)%10+(a+exitCarry T.reverse 0)%10 ∧
    c=b%10+1+(b+exitCarry X.reverse 0)/10 ∧
    exitCarry T.reverse 0≤1 ∧ exitCarry X.reverse 0≤1

/-- The full terminal16 map is used before taking its head.  Empty A is
excluded by its actual forward-inlet1 outlet0; empty E is excluded by the
actual phase51/52 row.  No suffix carry is selected independently. -/
theorem phase49_phase50_actual_rows
    (A D E F : List Nat)
    (hA : bounded A) (hD : bounded D) (hE : bounded E)
    (hAf : exitCarry A 1=0) (hAr : exitCarry A.reverse 0=0)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
    (hmap : phase50Prefix D=E++[16])
    (hnext : FiftyOneHeadRows (E.headD 0)
      (exitCarry E.tail.reverse 1) (F.headD 0)) :
    FortyNineFiftyTwoWords A D E ∧
      FortyNineFiftyTwoRows (A.headD 0) (exitCarry A.tail.reverse 0)
        (D.headD 0) (E.headD 0) (exitCarry E.tail.reverse 1) (F.headD 0) := by
  have hcset : E.headD 0=3 ∨ E.headD 0=7 := by
    rcases hnext with ⟨h3,_,_⟩|⟨h7,_,_⟩
    · exact Or.inl h3
    · exact Or.inr h7
  cases A with
  | nil =>
    have hbad : (1:Nat)=0 := hAf
    exact False.elim (by omega)
  | cons a T =>
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hq : exitCarry T.reverse 0≤1 :=
      exit_bound T.reverse 0 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hquot : (a+exitCarry T.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    have haq : a+exitCarry T.reverse 0<10 := by omega
    have hDshape :
        D=((a+1)%10+(a+exitCarry T.reverse 0)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 0 :=
      hDword.trans (aligned_cons a T 1 0)
    cases D with
    | nil => cases hDshape
    | cons b X =>
      have hb : b=(a+1)%10+(a+exitCarry T.reverse 0)%10 :=
        (List.cons.inj hDshape).1
      have hXword :
          X=N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 0 :=
        (List.cons.inj hDshape).2
      have hX : bounded X := by
        intro x hx
        exact hD x (List.mem_cons_of_mem b hx)
      have hu : exitCarry X.reverse 0≤1 :=
        exit_bound X.reverse 0 (by decide)
          (fun x hx => hX x (List.mem_reverse.mp hx))
      cases E with
      | nil =>
        change (0:Nat)=3 ∨ 0=7 at hcset
        exact False.elim (by omega)
      | cons c Y =>
        have hY : bounded Y := by
          intro x hx
          exact hE x (List.mem_cons_of_mem c hx)
        have hh := congrArg (fun Z : List Nat => Z.headD 0) hmap
        have hc : c=b%10+1+(b+exitCarry X.reverse 0)/10 := by
          simpa only [phase50Prefix,digits,Nat.add_zero,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
            exit_append,exitCarry,Nat.add_assoc] using hh.symm
        have hrow := forty_nine_fifty_two_scalar a (exitCarry T.reverse 0)
          b (exitCarry X.reverse 0) c (exitCarry Y.reverse 1) (F.headD 0)
          hq hu haq hb hc
          (by simpa only [List.headD_cons,List.tail_cons] using hnext)
        refine ⟨?_,?_⟩
        · exact ⟨hA,hD,hE,hAf,hAr,hDword,hmap,a,T,b,X,c,Y,
            rfl,rfl,rfl,hT,hX,hY,hXword,hquot,hb,hc,hq,hu⟩
        · simpa only [List.headD_cons,List.tail_cons] using hrow

abbrev FortyNineFiftyTwoTrace (Q : Nat → List Nat) : Prop :=
  FortyNineFiftyTwoWords (Q 49) (Q 50) (Q 51) ∧
  FortyNineFiftyTwoRows ((Q 49).headD 0)
    (exitCarry (Q 49).tail.reverse 0) ((Q 50).headD 0)
    ((Q 51).headD 0) (exitCarry (Q 51).tail.reverse 1) ((Q 52).headD 0)

/-- The entire uniform trace is retained.  Every new word and carry is
from the same original Q; no K2, K3, K5 or K6 hypothesis is used. -/
theorem returning_phase49_fiftytwo_head_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q := by
  have hkeep := returning_phase51_fiftythree_complete Q h
  have htrace := hkeep.1.2.2.2.2.2.1
  obtain ⟨hEdges,U,h45word,hU,hUne,hUr,h45r,h46word,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := htrace
  have hnew := hkeep.2.2
  obtain ⟨hNewEdges,h51,h52,h53,h51f,h51r,h52word,h52map,
    h53map,h53r,hrows,hSuffix⟩ := hnew
  refine ⟨hkeep.1,hkeep.2.1,hkeep.2.2,?_⟩
  exact phase49_phase50_actual_rows (Q 49) (Q 50) (Q 51) (Q 52)
    h49 h50 h51 h49f h49r h50word h50map hrows

#print axioms phase49_phase50_actual_rows
#print axioms returning_phase49_fiftytwo_head_rows
end PhaseFortyNineFiftyTwoHeadRows
end UniformCapLeftTailDynamics
