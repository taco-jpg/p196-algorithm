import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete

/-! The original phase46--48 maps exclude the simultaneous prefixes
Q47=[16,11,8]++F and Q49=[7,8,12,15,z]++C for every z<=9.
The literal phase46 terminal suffix [10,13] is retained. The local
obstruction permits an arbitrary retained state suffix and both empty
tail cases are handled through the complete phase48 map.
The original z=8 public interfaces remain unchanged as specializations.
No K3 hypothesis, independent realization, or future trace is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseFortySixFiftyComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyEightOriginalK7FifteenEightExclusion

private theorem first_fifteen_row (f s u : Nat)
    (hf : f≤16) (hs : s≤1) (hu : u≤1)
    (hr : (f+s)/10=1)
    (hh : (f%10+(f+s)%10+1)%10+
      (8+(f%10+(f+s)%10+u)/10)=15) :
    f=13 ∧ s=0 := by
  have hfc : f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨
      f=13 ∨ f=14 ∨ f=15 ∨ f=16 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hfc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    constructor <;> omega

private theorem following_head_lower (f s u : Nat)
    (hf0 : 6≤f) (hf9 : f≤9) (hs : s≤1) (hu : u≤1)
    (hr : (f+s)/10=0) :
    10≤((f+1)%10+(f+s)%10)%10+
      (6+((f+1)%10+(f+s)%10+u)/10) := by
  have hfc : f=6 ∨ f=7 ∨ f=8 ∨ f=9 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hfc with rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;> rcases huc with rfl|rfl <;>
    omega

private theorem state_six_head_upper (f : Nat) (G W : List Nat)
    (hState : Terminal16State ((f::G)++W) 6) : f≤16 := by
  have hb := terminal16_head_bounds ((f::G)++W) 6 hState
  simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hb.2

private theorem state_seven_head_lower (f : Nat) (G W : List Nat)
    (hState : Terminal16State ((f::G)++W) 7) : 6≤f := by
  have hb := terminal16_head_bounds ((f::G)++W) 7 hState
  have hLo : 7≤f+1 := by
    simpa only [List.cons_append,List.headD_cons] using hb.1
  omega

private theorem zero_reverse_head_upper (f s : Nat)
    (hr : (f+s)/10=0) : f≤9 := by omega

/-- A full phase48 map, its actual source port, and a state on the same
source suffice. The state suffix W is retained literally and may be empty. -/
theorem phase48_fifteen_small_state_six_impossible
    (F C W : List Nat) (z : Nat) (hz : z≤9)
    (hF : bounded F) (hFI : bounded (aligned F 0 1))
    (hFr : exitCarry F.reverse 1=1)
    (hState : Terminal16State (F++W) 6)
    (hMap : paddedScan (aligned F 0 1) 1 0
      (8+exitCarry (aligned F 0 1).reverse 0) 2=(15::z::C)++[4]) : False := by
  cases F with
  | nil =>
    have hh := congrArg List.length hMap
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [List.length_nil,List.length_append,List.length_cons] at hh
    omega
  | cons f G =>
    have hf : f≤16 := state_six_head_upper f G W hState
    have hG : bounded G := fun x hx => hF x (List.mem_cons_of_mem f hx)
    let s := exitCarry G.reverse 1
    let I := aligned G (f/10) 1
    let u := exitCarry I.reverse 0
    have hs : s≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hIWord : aligned (f::G) 0 1=
        (f%10+(f+s)%10)::I := by
      simpa only [s,I,Nat.add_zero] using aligned_cons f G 0 1
    have hI : bounded I := by
      intro x hx
      apply hFI x
      rw [hIWord]
      exact List.mem_cons_of_mem (f%10+(f+s)%10) hx
    have hu : u≤1 := exit_bound I.reverse 0 (by decide)
      (fun x hx => hI x (List.mem_reverse.mp hx))
    have hr : (f+s)/10=1 := by
      simpa only [s,List.reverse_cons,exit_append,exitCarry] using hFr
    have hHead : (f%10+(f+s)%10+1)%10+
        (8+(f%10+(f+s)%10+u)/10)=15 := by
      have hh := congrArg (fun V : List Nat => V.headD 0) hMap
      rw [hIWord,padded_scan_cons] at hh
      simpa only [List.cons_append,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,u] using hh
    obtain ⟨hf13,hs0⟩ := first_fifteen_row f s u hf hs hu hr hHead
    subst f
    have hGr : exitCarry G.reverse 1=0 := hs0
    have hGI : bounded (aligned G 1 1) := by
      simpa only [I,Nat.reduceDiv] using hI
    have hGIrBit : exitCarry (aligned G 1 1).reverse 0≤1 := by
      simpa only [I,u,Nat.reduceDiv] using hu
    have hImage : aligned (13::G) 0 1=6::aligned G 1 1 := by
      simpa only [hGr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
        using aligned_cons 13 G 0 1
    have hImageReverse : exitCarry (6::aligned G 1 1).reverse 0=0 := by
      have he : (6+exitCarry (aligned G 1 1).reverse 0)/10=0 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using he
    have hScan : paddedScan (6::aligned G 1 1) 1 0 8 2=
        (15::z::C)++[4] := by
      simpa only [hImage,hImageReverse,Nat.add_zero] using hMap
    have hCell := (padded_scan_cons 6 (aligned G 1 1) 1 0 8 2).symm.trans hScan
    have hRest : paddedScan (aligned G 1 1) 0 0
        (6+exitCarry (aligned G 1 1).reverse 0) 2=(z::C)++[4] := by
      have hp : (6+exitCarry (aligned G 1 1).reverse 0)%10=
          6+exitCarry (aligned G 1 1).reverse 0 := by omega
      simpa only [Nat.reduceAdd,Nat.reduceDiv,List.cons_append,List.tail_cons,hp]
        using congrArg List.tail hCell
    have hStateG : Terminal16State (G++W) 7 :=
      terminal16_normal_step (G++W) 6 13
        (by simpa only [List.cons_append] using hState)
        (by decide) (by decide)
    cases G with
    | nil =>
      have hh := congrArg List.length hRest
      rw [padded_scan_length,
        PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
      simp only [List.length_nil,List.length_append,List.length_cons] at hh
      omega
    | cons g H =>
      have hH : bounded H := fun x hx => hG x (List.mem_cons_of_mem g hx)
      let r := exitCarry H.reverse 1
      let J := aligned H ((g+1)/10) 1
      let v := exitCarry J.reverse 0
      have hrBit : r≤1 := exit_bound H.reverse 1 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
      have hgReverse : (g+r)/10=0 := by
        simpa only [r,List.reverse_cons,exit_append,exitCarry] using hGr
      have hgLo : 6≤g := state_seven_head_lower g H W hStateG
      have hgHi : g≤9 := zero_reverse_head_upper g r hgReverse
      have hJWord : aligned (g::H) 1 1=
          ((g+1)%10+(g+r)%10)::J := by
        simpa only [r,J] using aligned_cons g H 1 1
      have hJ : bounded J := by
        intro x hx
        apply hGI x
        rw [hJWord]
        exact List.mem_cons_of_mem ((g+1)%10+(g+r)%10) hx
      have hv : v≤1 := exit_bound J.reverse 0 (by decide)
        (fun x hx => hJ x (List.mem_reverse.mp hx))
      have hFollowing : ((g+1)%10+(g+r)%10)%10+
          (6+((g+1)%10+(g+r)%10+v)/10)=z := by
        have hh := congrArg (fun V : List Nat => V.headD 0) hRest
        rw [hJWord,padded_scan_cons] at hh
        simpa only [List.cons_append,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,v,Nat.add_zero] using hh
      have hBad := following_head_lower g r v hgLo hgHi hrBit hv hgReverse
      omega

private theorem reverse_cons_carry (x : Nat) (G : List Nat) (i : Nat) :
    exitCarry (x::G).reverse i=(x+exitCarry G.reverse i)/10 := by
  simp only [List.reverse_cons,exit_append,exitCarry]

private theorem prefix_aligned (F : List Nat)
    (hr : exitCarry F.reverse 1≤1) :
    aligned (16::11::8::F) 1 1=
      14::3::(17+exitCarry F.reverse 1)::aligned F 0 1 := by
  have h8r : exitCarry (8::F).reverse 1=0 := by
    have he : (8+exitCarry F.reverse 1)/10=0 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using he
  have h11r : exitCarry (11::8::F).reverse 1=1 := by
    simpa only [h8r,Nat.reduceAdd,Nat.reduceDiv]
      using reverse_cons_carry 11 (8::F) 1
  have hm : (8+1)%10+(8+exitCarry F.reverse 1)%10=
      17+exitCarry F.reverse 1 := by omega
  have h8 : aligned (8::F) 1 1=
      (17+exitCarry F.reverse 1)::aligned F 0 1 := by
    simpa only [hm,Nat.reduceAdd,Nat.reduceDiv]
      using aligned_cons 8 F 1 1
  have h11 : aligned (11::8::F) 1 1=3::aligned (8::F) 1 1 := by
    simpa only [h8r,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 11 (8::F) 1 1
  have h16 : aligned (16::11::8::F) 1 1=
      14::aligned (11::8::F) 1 1 := by
    simpa only [h11r,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using aligned_cons 16 (11::8::F) 1 1
  exact h16.trans (congrArg (List.cons 14)
    (h11.trans (congrArg (List.cons 3) h8)))

private theorem prefix_scan (I C : List Nat) (r z : Nat)
    (hI : bounded I) (hr : r≤1)
    (hMap : paddedScan (14::3::(17+r)::I) 1 0
      (1+exitCarry (14::3::(17+r)::I).reverse 0) 2=
        (7::8::12::15::z::C)++[4]) :
    r=1 ∧ paddedScan I 1 0
      (8+exitCarry I.reverse 0) 2=(15::z::C)++[4] := by
  have hi : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have h17r : exitCarry ((17+r)::I).reverse 0=1 := by
    have he : (17+r+exitCarry I.reverse 0)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using he
  have h3r : exitCarry (3::(17+r)::I).reverse 0=0 := by
    simpa only [h17r,Nat.reduceAdd,Nat.reduceDiv]
      using reverse_cons_carry 3 ((17+r)::I) 0
  have h14r : exitCarry (14::3::(17+r)::I).reverse 0=1 := by
    simpa only [h3r,Nat.reduceAdd,Nat.reduceDiv]
      using reverse_cons_carry 14 (3::(17+r)::I) 0
  have hScan : paddedScan (14::3::(17+r)::I) 1 0 2 2=
      (7::8::12::15::z::C)++[4] := by
    simpa only [h14r,Nat.reduceAdd] using hMap
  have hFirst := (padded_scan_cons 14 (3::(17+r)::I) 1 0 2 2).symm.trans hScan
  have hAfterFirst : paddedScan (3::(17+r)::I) 1 0 4 2=
      (8::12::15::z::C)++[4] := by
    simpa only [h3r,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using congrArg List.tail hFirst
  have hSecond := (padded_scan_cons 3 ((17+r)::I) 1 0 4 2).symm.trans hAfterFirst
  have hAfterSecond : paddedScan ((17+r)::I) 0 0 4 2=
      (12::15::z::C)++[4] := by
    simpa only [h17r,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using congrArg List.tail hSecond
  have hThird := (padded_scan_cons (17+r) I 0 0 4 2).symm.trans hAfterSecond
  have hHead : (17+r)%10+4=12 := by
    simpa only [Nat.add_zero,List.cons_append,List.headD_cons]
      using congrArg (fun V : List Nat => V.headD 0) hThird
  have hrOne : r=1 := by omega
  have hp : (18+exitCarry I.reverse 0)%10=8+exitCarry I.reverse 0 := by omega
  have hAfterThird : paddedScan I 1 0
      (8+exitCarry I.reverse 0) 2=(15::z::C)++[4] := by
    simpa only [hrOne,Nat.reduceAdd,Nat.reduceDiv,List.cons_append,
      List.tail_cons,hp] using congrArg List.tail hThird
  exact ⟨hrOne,hAfterThird⟩

private theorem padding_six_balance (c : Nat) : 6+c+1=7+c := by omega

/-- This original returning-trace endpoint needs only two literal prefixes.
It neither assumes nor derives an original-K3 producer. -/
theorem returning_phase47_eight_phase49_fifteen_small_impossible
    (Q : Nat → List Nat) (F C : List Nat) (z : Nat) (hz : z≤9)
    (hReturn : ReturningLeftCap 0 Q)
    (h47word : Q 47=16::11::8::F)
    (h49word : Q 49=7::8::12::15::z::C) : False := by
  have hHistory : FortySixFiftyTrace Q :=
    (returning_phase46_fifty_complete Q hReturn).2.2.2.2
  obtain ⟨hEdges,L,h45word,hL,hLNe,hLr,h45r,h46word,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := hHistory
  have hMap46 : paddedScan (Q 46) 1 1
      (6+exitCarry (Q 46).reverse 1) 4=Q 47++[10] := h46map
  have hState47 : Terminal16State (Q 47++[10,13]) 7 := by
    have hs := padded_terminal16_state (Q 46) (Q 47++[10])
      1 1 (6+exitCarry (Q 46).reverse 1) 4 7
      h46 (by decide) (by decide) (by decide)
      (padding_six_balance (exitCarry (Q 46).reverse 1)) hMap46.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hState0 : Terminal16State (16::11::8::(F++[10,13])) 7 := by
    simpa only [h47word,List.cons_append] using hState47
  have hState1 : Terminal16State (11::8::(F++[10,13])) 9 :=
    terminal16_normal_step (11::8::(F++[10,13])) 7 16
      hState0 (by decide) (by decide)
  have hState2 : Terminal16State (8::(F++[10,13])) 2 :=
    terminal16_normal_step (8::(F++[10,13])) 9 11
      hState1 (by decide) (by decide)
  have hStateF : Terminal16State (F++[10,13]) 6 :=
    terminal16_normal_step (F++[10,13]) 2 8
      hState2 (by decide) (by decide)
  have hF : bounded F := by
    intro x hx
    apply h47 x
    rw [h47word]
    exact List.mem_cons_of_mem 16 (List.mem_cons_of_mem 11 (List.mem_cons_of_mem 8 hx))
  have hFrBit : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hImage : Q 48=
      14::3::(17+exitCarry F.reverse 1)::aligned F 0 1 := by
    exact h48word.trans
      ((congrArg (fun W : List Nat => aligned W 1 1) h47word).trans
        (prefix_aligned F hFrBit))
  have hFI : bounded (aligned F 0 1) := by
    intro x hx
    apply h48 x
    rw [hImage]
    exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem 3 (List.mem_cons_of_mem (17+exitCarry F.reverse 1) hx))
  have hMap48 : paddedScan
      (14::3::(17+exitCarry F.reverse 1)::aligned F 0 1) 1 0
      (1+exitCarry
        (14::3::(17+exitCarry F.reverse 1)::aligned F 0 1).reverse 0) 2=
        (7::8::12::15::z::C)++[4] := by
    simpa only [hImage,h49word] using h48map
  obtain ⟨hFr,hRest⟩ := prefix_scan (aligned F 0 1) C
    (exitCarry F.reverse 1) z hFI hFrBit hMap48
  exact phase48_fifteen_small_state_six_impossible F C [10,13] z hz
    hF hFI hFr hStateF hRest

theorem phase48_fifteen_eight_state_six_impossible
    (F C W : List Nat)
    (hF : bounded F) (hFI : bounded (aligned F 0 1))
    (hFr : exitCarry F.reverse 1=1)
    (hState : Terminal16State (F++W) 6)
    (hMap : paddedScan (aligned F 0 1) 1 0
      (8+exitCarry (aligned F 0 1).reverse 0) 2=(15::8::C)++[4]) : False := by
  exact phase48_fifteen_small_state_six_impossible F C W 8 (by decide)
    hF hFI hFr hState hMap

theorem returning_phase47_eight_phase49_fifteen_eight_impossible
    (Q : Nat → List Nat) (F C : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (h47word : Q 47=16::11::8::F)
    (h49word : Q 49=7::8::12::15::8::C) : False := by
  exact returning_phase47_eight_phase49_fifteen_small_impossible Q F C 8 (by decide)
    hReturn h47word h49word

#print axioms phase48_fifteen_eight_state_six_impossible
#print axioms returning_phase47_eight_phase49_fifteen_eight_impossible
#print axioms phase48_fifteen_small_state_six_impossible
#print axioms returning_phase47_eight_phase49_fifteen_small_impossible
end PhaseFortyEightOriginalK7FifteenEightExclusion
end UniformCapLeftTailDynamics
