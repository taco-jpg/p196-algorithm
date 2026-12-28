import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineLowSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourFourteenSources
import Lean.PrivateName

/-! Join the identical phase32 terminal16 and phase34 terminal10 words.
The phase34 outputs11,a with a at most16 select the source prefix10,18.
Both original source2/source11 arms are retained until the complete
phase32 equation excludes the latter. Source-only; native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseThirtyTwoTenFourteenFollowing PhaseThirtyTwoThirtyFourFourteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "three_seven32_ten_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineLowSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineLowSources.phase32_ten_head_upper))

macro "three_seven34_zero_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.zero_reverse_small_aligned_head))

namespace PhaseThirtyTwoThirtyFourThreeSevenSources

theorem phase32_small_source_head_upper
    (L K : List Nat) (u i : Nat)
    (hL : bounded L) (hLne : L≠[]) (hKne : K≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=K++[16]) :
    K.headD 0≤11 := by
  rcases hui with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases L with
    | nil => exact False.elim (hLne rfl)
    | cons x X =>
      cases K with
      | nil => exact False.elim (hKne rfl)
      | cons k Y =>
        let q := exitCarry (x::X).reverse 0
        have hq : q≤1 := exit_bound (x::X).reverse 0 (by decide)
          (fun z hz => hL z (List.mem_reverse.mp hz))
        have hcell : x%10+(1+q)%10=k := by
          simpa only [phase32AfterSecond,digits,Nat.add_zero,
            List.cons_append,List.zipWith_cons_cons,List.headD_cons,q] using
            congrArg (fun Z : List Nat => Z.headD 0) hmap
        have hpad : (1+q)%10=1+q := Nat.mod_eq_of_lt (by omega)
        have hx : x%10<10 := Nat.mod_lt _ (by decide)
        rw [hpad] at hcell
        simp only [List.headD_cons]
        omega
  · exact Nat.le_trans
      (three_seven32_ten_upper L K hL hLne hKne hmap) (by decide)

theorem phase32_ten_fourteen_following_lower
    (L T : List Nat) (u i : Nat) (hL : bounded L) (hTne : T≠[])
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hmap : phase32AfterSecond L u i=(10::14::T)++[16]) :
    4≤T.headD 0 := by
  obtain ⟨a,p,C,hLword,hC,ha,hp,hFirst,hLast⟩ :=
    phase32_ten_fourteen_cut_sources L T u i hL hui hmap
  have hp8 : p%10≤8 := by
    rcases hp with rfl | rfl <;> decide
  have hLower := phase32_remainder_target_head_lower
    p (p/10) C T hC hp8 hTne hLast
  rcases hp with rfl | rfl
  · simp only [Nat.reduceMod] at hLower
    omega
  · simpa only [Nat.reduceMod] using hLower

private theorem phase34_terminal_two_source_ne_nil
    (p a : Nat) (G B : List Nat)
    (hmap : phase34AfterCell p G=(a::B)++[10]) : G≠[] := by
  intro hn
  have hbad : ([] : List Nat)=B++[10] := by
    simpa only [hn,phase34AfterCell,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.cons_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
  exact thirtyfour_append_ten_ne_nil B hbad.symm

theorem phase34_nine_small_aligned_source_upper
    (S G B : List Nat) (a : Nat)
    (hS : bounded S) (hG : bounded G)
    (hSr : exitCarry S.reverse 1=0)
    (hGr : exitCarry G.reverse 1=0)
    (hGword : G=aligned S 1 1)
    (hmap : phase34AfterCell 9 G=(a::B)++[10]) (ha : a≤16) :
    S≠[] ∧ S.headD 0≤3 := by
  have hGne := phase34_terminal_two_source_ne_nil 9 a G B hmap
  cases S with
  | nil =>
    have hGnil : G=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hGword
    exact False.elim (hGne hGnil)
  | cons x X =>
    have hx : x≤18 := hS x List.mem_cons_self
    have hX : bounded X := fun z hz => hS z (List.mem_cons_of_mem x hz)
    have hrX : exitCarry X.reverse 1≤1 := exit_bound X.reverse 1 (by decide)
      (fun z hz => hX z (List.mem_reverse.mp hz))
    let v := (x+1)%10+(x+exitCarry X.reverse 1)%10
    let H := aligned X ((x+1)/10) 1
    have hGform : G=v::H := by
      simpa only [aligned_cons,v,H] using hGword
    have hSource : (x+exitCarry X.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    have hGrform : exitCarry (v::H).reverse 1=0 := by
      simpa only [hGform] using hGr
    have hvq : (v+exitCarry H.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hGrform
    have hv9 : v≤9 := by omega
    have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
    have hcell : v+9=a := by
      simpa only [hGform,phase34AfterCell,digits,hGrform,
        Nat.reduceDiv,Nat.add_zero,Nat.reduceMod,hvm,
        List.cons_append,List.zipWith_cons_cons,List.headD_cons] using
        congrArg (fun Z : List Nat => Z.headD 0) hmap
    have hv7 : v≤7 := by omega
    have hx3 := three_seven34_zero_head x (exitCarry X.reverse 1) v
      hrX hSource rfl hv7
    exact ⟨by intro hn; cases hn, by simpa only [List.headD_cons] using hx3⟩

theorem phase34_eleven_aligned_opening_sources_general
    (C M T : List Nat) (hC : bounded C) (hM : bounded M)
    (hCr : exitCarry C.reverse 1=1)
    (hMword : M=aligned C 1 1)
    (hmap : phase34AfterCell 2 M=(11::T)++[10]) :
    ∃ x v S G,
      C=x::S ∧ bounded S ∧ bounded G ∧ G=aligned S 1 1 ∧ M=v::G ∧
      ((x=14 ∧ exitCarry S.reverse 1=0 ∧ v=9 ∧
          exitCarry G.reverse 1=0) ∨
       (x=18 ∧ exitCarry S.reverse 1=1 ∧ v=18)) ∧
      phase34AfterCell v G=T++[10] := by
  cases C with
  | nil =>
    have hMnil : M=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hMword
    have hbad : ([] : List Nat)=T++[10] := by
      simpa only [hMnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    exact False.elim (thirtyfour_append_ten_ne_nil T hbad.symm)
  | cons x S =>
    have hx : x≤18 := hC x List.mem_cons_self
    have hS : bounded S := fun z hz => hC z (List.mem_cons_of_mem x hz)
    have hrS : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
      (fun z hz => hS z (List.mem_reverse.mp hz))
    let v := (x+1)%10+(x+exitCarry S.reverse 1)%10
    let G := aligned S ((x+1)/10) 1
    have hMform : M=v::G := by
      simpa only [aligned_cons,v,G] using hMword
    have hv : v≤18 := hM v (by rw [hMform]; exact List.mem_cons_self)
    have hG : bounded G := fun z hz => hM z
      (by rw [hMform]; exact List.mem_cons_of_mem v hz)
    have hrG : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hcell :
        (v+2/10)%10+(2+(v+exitCarry G.reverse 1)/10)%10=11 := by
      simpa only [hMform,phase34AfterCell,digits,List.reverse_cons,
        exit_append,exitCarry,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons] using
        congrArg (fun Z : List Nat => Z.headD 0) hmap
    have hFirst := fifth18_first_eleven_source 2 v (exitCarry G.reverse 1)
      (Or.inl rfl) hv hrG hcell
    have hvset : v=9 ∨ v=18 :=
      hFirst.1.elim (fun hh => Or.inl hh.2.1) Or.inr
    have hSource : (x+exitCarry S.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    have hSelected := thirtyfour_selected_aligned_source x
      (exitCarry S.reverse 1) v hx hrS hSource hvset rfl
    have hinlet : (x+1)/10=1 := by
      rcases hSelected with hh | hh
      · simpa only [hh.1] using (show ((14:Nat)+1)/10=1 by decide)
      · simpa only [hh.1] using (show ((18:Nat)+1)/10=1 by decide)
    have hGword : G=aligned S 1 1 := by
      dsimp only [G]
      rw [hinlet]
    have hRows :
        (x=14 ∧ exitCarry S.reverse 1=0 ∧ v=9 ∧
          exitCarry G.reverse 1=0) ∨
        (x=18 ∧ exitCarry S.reverse 1=1 ∧ v=18) := by
      rcases hSelected with h14 | h18
      · have hGr : exitCarry G.reverse 1=0 := by
          rcases hFirst.1 with h9 | hv18
          · exact h9.2.2
          · exact False.elim
              ((by decide : ¬(9:Nat)=18) (h14.2.2.symm.trans hv18))
        exact Or.inl ⟨h14.1,h14.2.1,h14.2.2,hGr⟩
      · exact Or.inr h18
    have hCut : phase34AfterCell v G=T++[10] := by
      have hh := hmap
      rw [hMform,fifth18_phase34_cell_cons 2 v G hFirst.2] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    exact ⟨x,v,S,G,rfl,hS,hG,hGword,hMform,hRows,hCut⟩

theorem phase32_phase34_small_opening_sources
    (C M B L : List Nat) (b m a u i : Nat)
    (hC : bounded C) (hM : bounded M) (hL : bounded L) (hLne : L≠[])
    (hMword : M=aligned C 1 1)
    (hRows : (b=10 ∧ m=2 ∧ exitCarry C.reverse 1=1) ∨
      (b=15 ∧ m=11 ∧ exitCarry C.reverse 1=0))
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (h32 : phase32AfterSecond L u i=(b::C)++[16])
    (h34 : phase34AfterCell m M=(11::a::B)++[10]) (ha : a≤16) :
    phase32AfterSecond L u i=(b::C)++[16] ∧
    phase34AfterCell m M=(11::a::B)++[10] ∧
    b=10 ∧ m=2 ∧ exitCarry C.reverse 1=1 ∧
      ∃ S G, C=18::S ∧ M=18::G ∧ bounded S ∧ bounded G ∧
        S≠[] ∧ G≠[] ∧ exitCarry S.reverse 1=1 ∧
        G=aligned S 1 1 ∧ phase34AfterCell 18 G=(a::B)++[10] := by
  have hUpper := phase32_small_source_head_upper L (b::C) u i
    hL hLne (by intro hn; cases hn) hui h32
  have hb11 : b≤11 := by simpa only [List.headD_cons] using hUpper
  have hSelected : b=10 ∧ m=2 ∧ exitCarry C.reverse 1=1 := by
    rcases hRows with hh | hh
    · exact hh
    · have hb15 := hh.1
      omega
  obtain ⟨hb10,hm2,hCr⟩ := hSelected
  have h342 : phase34AfterCell 2 M=(11::a::B)++[10] := by
    simpa only [hm2] using h34
  obtain ⟨x,v,S,G,hCshape,hS,hG,hGword,hMshape,hFirst,hCut⟩ :=
    phase34_eleven_aligned_opening_sources_general
      C M (a::B) hC hM hCr hMword h342
  have hFinal : x=18 ∧ v=18 ∧ exitCarry S.reverse 1=1 := by
    rcases hFirst with h14 | h18
    · have h9 : phase34AfterCell 9 G=(a::B)++[10] := by
        simpa only [h14.2.2.1] using hCut
      have hSmall := phase34_nine_small_aligned_source_upper
        S G B a hS hG h14.2.1 h14.2.2.2 hGword h9 ha
      have h32fourteen :
          phase32AfterSecond L u i=(10::14::S)++[16] := by
        simpa only [hb10,hCshape,h14.1] using h32
      have hLower := phase32_ten_fourteen_following_lower
        L S u i hL hSmall.1 hui h32fourteen
      omega
    · exact ⟨h18.1,h18.2.2,h18.2.1⟩
  obtain ⟨hx18,hv18,hSr⟩ := hFinal
  have hCut18 : phase34AfterCell 18 G=(a::B)++[10] := by
    simpa only [hv18] using hCut
  have hGne := phase34_terminal_two_source_ne_nil 18 a G B hCut18
  have hSne : S≠[] := by
    intro hn
    have hGnil : G=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hGword
    exact hGne hGnil
  exact ⟨h32,h34,hb10,hm2,hCr,S,G,
    by simpa only [hx18] using hCshape,
    by simpa only [hv18] using hMshape,
    hS,hG,hSne,hGne,hSr,hGword,hCut18⟩

#print axioms phase32_small_source_head_upper
#print axioms phase32_ten_fourteen_following_lower
#print axioms phase34_nine_small_aligned_source_upper
#print axioms phase34_eleven_aligned_opening_sources_general
#print axioms phase32_phase34_small_opening_sources

end PhaseThirtyTwoThirtyFourThreeSevenSources
end UniformCapLeftTailDynamics
