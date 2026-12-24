import P196.V3LateRefill.SuffixSupply

/-! Finite suffix transfer for the original source family ending16,4,7.
The transfer lemmas quantify over the entire earlier finite word and use
its actual normalization carry. Tables are checked in the Lean kernel. -/
namespace V3LateRefill.OriginalSuffix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def oddTail (S : List Nat) (c : Nat) : List Nat :=
  List.zipWith (·+·) (norm 10 S c).1 (norm 10 S.reverse 1).1.reverse

def evenTail (S : List Nat) (w c : Nat) : List Nat :=
  List.zipWith (·+·)
    ((norm 10 S c).1.tail++[(w+(norm 10 S c).2)%10])
    (norm 10 S.reverse (w/10)).1.reverse

private theorem odd_factor (t : Nat) (A S : List Nat) :
    leftOdd t (A++S) 1=
      leftOdd t A (norm 10 S.reverse 1).2++oddTail S (lowCarry t A) := by
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 A (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 A.reverse (norm 10 S.reverse 1).2).1.reverse)
    (l₁':=(norm 10 S (lowCarry t A)).1)
    (l₂':=(norm 10 S.reverse 1).1.reverse) (by simp [norm_length])
  simpa only [leftOdd,oddTail,lowCarry,norm_append,List.reverse_append] using hz

private theorem even_factor (t w : Nat) (A S : List Nat) (hne : S≠[]) :
    ∃ M : List Nat, Recharge.leftPrefix t (A++S) w=M++evenTail S w (lowCarry t A) := by
  cases S with
  | nil => exact False.elim (hne rfl)
  | cons x T =>
    let c := lowCarry t A
    let H := norm 10 (x::T).reverse (w/10)
    let L := norm 10 T ((x+c)/10)
    let M := List.zipWith (·+·)
      ((norm 10 A (mwcU 10 (B t) (U t))).1++[(x+c)%10])
      ((norm 10 (U t).reverse (norm 10 A.reverse H.2).2).1.headD 0::
        (norm 10 A.reverse H.2).1.reverse)
    have hlen :
        ((norm 10 A (mwcU 10 (B t) (U t))).1++[(x+c)%10]).length=
        ((norm 10 (U t).reverse (norm 10 A.reverse H.2).2).1.headD 0::
          (norm 10 A.reverse H.2).1.reverse).length := by
      simp [norm_length,Nat.add_comm]
    have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
      (l₁':=L.1++[(w+L.2)%10]) (l₂':=H.1.reverse) hlen
    refine ⟨M,?_⟩
    simpa [Recharge.leftPrefix,evenTail,M,L,H,c,lowCarry,norm_append,
      norm_cons,List.reverse_append,List.append_assoc] using hz

def table : Nat → List (List Nat)
  | 0 => [[16, 4, 7, 14, 14]]
  | 1 => [[11, 11, 12, 10, 10, 13, 16, 13]]
  | 2 => [[3, 4, 6, 2, 2, 8, 14, 8], [4, 4, 6, 2, 2, 8, 14, 8]]
  | 3 => [[7, 10, 8, 4, 10, 13, 13, 16], [8, 10, 8, 4, 10, 13, 13, 16]]
  | 4 => [[15, 0, 17, 9, 1, 8, 8, 14], [16, 0, 17, 9, 1, 8, 8, 14], [17, 0, 17, 9, 1, 8, 8, 14], [18, 0, 17, 9, 1, 8, 8, 14]]
  | 5 => [[6, 8, 7, 11, 9, 16, 13, 13], [7, 8, 7, 11, 9, 16, 13, 13], [8, 8, 7, 11, 9, 16, 13, 13], [9, 8, 7, 11, 9, 16, 13, 13]]
  | 6 => [[12, 16, 15, 3, 0, 14, 8, 8], [13, 16, 15, 3, 0, 14, 8, 8], [14, 16, 15, 3, 0, 14, 8, 8], [15, 16, 15, 3, 0, 14, 8, 8], [16, 16, 15, 3, 0, 14, 8, 8], [17, 16, 15, 3, 0, 14, 8, 8], [18, 16, 15, 3, 0, 14, 8, 8], [9, 17, 15, 3, 0, 14, 8, 8]]
  | 7 => [[10, 13, 9, 3, 5, 13, 16, 13], [11, 13, 9, 3, 5, 13, 16, 13], [12, 13, 9, 3, 5, 13, 16, 13], [13, 13, 9, 3, 5, 13, 16, 13], [14, 13, 9, 3, 5, 13, 16, 13], [15, 13, 9, 3, 5, 13, 16, 13], [16, 13, 9, 3, 5, 13, 16, 13], [7, 14, 9, 3, 5, 13, 16, 13], [8, 14, 9, 3, 5, 13, 16, 13]]
  | 8 => [[1, 7, 9, 7, 11, 7, 14, 8], [2, 7, 9, 7, 11, 7, 14, 8], [3, 7, 9, 7, 11, 7, 14, 8], [4, 7, 9, 7, 11, 7, 14, 8], [5, 7, 9, 7, 11, 7, 14, 8], [6, 7, 9, 7, 11, 7, 14, 8], [7, 7, 9, 7, 11, 7, 14, 8], [8, 7, 9, 7, 11, 7, 14, 8], [9, 7, 9, 7, 11, 7, 14, 8], [10, 7, 9, 7, 11, 7, 14, 8], [11, 7, 9, 7, 11, 7, 14, 8], [12, 7, 9, 7, 11, 7, 14, 8], [13, 7, 9, 7, 11, 7, 14, 8], [14, 7, 9, 7, 11, 7, 14, 8], [15, 8, 9, 7, 11, 7, 14, 8], [16, 8, 9, 7, 11, 7, 14, 8], [17, 8, 9, 7, 11, 7, 14, 8], [18, 8, 9, 7, 11, 7, 14, 8]]
  | 9 => [[8, 16, 16, 9, 9, 12, 13, 16], [9, 16, 16, 9, 9, 12, 13, 16], [10, 16, 16, 9, 9, 12, 13, 16], [11, 16, 16, 9, 9, 12, 13, 16], [12, 16, 16, 9, 9, 12, 13, 16], [13, 16, 16, 9, 9, 12, 13, 16], [14, 16, 16, 9, 9, 12, 13, 16], [15, 16, 16, 9, 9, 12, 13, 16], [16, 16, 16, 9, 9, 12, 13, 16], [17, 16, 16, 9, 9, 12, 13, 16], [14, 17, 16, 9, 9, 12, 13, 16], [15, 17, 16, 9, 9, 12, 13, 16], [16, 17, 16, 9, 9, 12, 13, 16], [17, 17, 16, 9, 9, 12, 13, 16]]
  | _ => []

def operation (i : Nat) (S : List Nat) (c : Nat) : List Nat :=
  match i with
  | 0 => evenTail S 14 c++[13,16,13]
  | 1 => oddTail S c
  | 2 => evenTail S 8 c
  | 3 => oddTail S c
  | 4 => evenTail S 8 c
  | 5 => oddTail S c
  | 6 => evenTail S 14 c
  | 7 => oddTail S c
  | 8 => evenTail S 8 c
  | _ => []

private theorem transitions_checked :
    (List.range 9).all (fun i => (table i).all (fun S =>
      [0,1].all (fun c => decide (operation i S c ∈ table (i+1)))))=true := by
  decide +kernel

private theorem nonempty_checked :
    (List.range 9).all (fun i => (table i).all (fun S => decide (S≠[])))=true := by
  decide +kernel

theorem step_mem (i c : Nat) (S : List Nat)
    (hi : i<9) (hS : S∈table i) (hc : c≤1) :
    operation i S c∈table (i+1) := by
  have hi' : i∈List.range 9 := List.mem_range.mpr hi
  have h0 := List.all_eq_true.mp transitions_checked i hi'
  have h1 := List.all_eq_true.mp h0 S hS
  have hc' : c∈[0,1] := by simp; omega
  exact of_decide_eq_true (List.all_eq_true.mp h1 c hc')

theorem nonempty (i : Nat) (S : List Nat) (hi : i<9) (hS : S∈table i) : S≠[] := by
  have h0 := List.all_eq_true.mp nonempty_checked i (List.mem_range.mpr hi)
  exact of_decide_eq_true (List.all_eq_true.mp h0 S hS)

def Tracks (i : Nat) (W : List Nat) : Prop :=
  ∃ S : List Nat, S∈table i ∧ ∃ A : List Nat, W=A++S

theorem odd_tracks (i j t : Nat) (W : List Nat)
    (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hstep : ∀ S ∈ table i, ∀ c : Nat, c≤1 → oddTail S c∈table j) :
    Tracks j (leftOdd t W 1) := by
  obtain ⟨S,hS,A,hA⟩ := htrack
  have hAB : ∀ z ∈ A,z≤18 := by
    intro z hz
    apply hW z
    rw [hA]
    exact List.mem_append_left _ hz
  have hc : lowCarry t A≤1 :=
    norm_carry_le_one 10 (by decide) A _ hAB (background_hyp t A hAB).cU_le
  refine ⟨oddTail S (lowCarry t A),hstep S hS _ hc,
    leftOdd t A (norm 10 S.reverse 1).2,?_⟩
  rw [hA,odd_factor]

theorem even_tracks (i j t w : Nat) (W E : List Nat)
    (hi : i<9) (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hstep : ∀ S ∈ table i, ∀ c : Nat, c≤1 → evenTail S w c++E∈table j) :
    Tracks j (Recharge.leftPrefix t W w++E) := by
  obtain ⟨S,hS,A,hA⟩ := htrack
  have hAB : ∀ z ∈ A,z≤18 := by
    intro z hz
    apply hW z
    rw [hA]
    exact List.mem_append_left _ hz
  have hc : lowCarry t A≤1 :=
    norm_carry_le_one 10 (by decide) A _ hAB (background_hyp t A hAB).cU_le
  obtain ⟨M,hM⟩ := even_factor t w A S (nonempty i S hi hS)
  refine ⟨evenTail S w (lowCarry t A)++E,hstep S hS _ hc,M,?_⟩
  rw [hA,hM,List.append_assoc]

private theorem six_checked :
    (table 6).all (fun S => decide (S=S.take 5++[14,8,8]))=true := by
  decide +kernel
private theorem nine_checked :
    (table 9).all (fun S => decide (S=S.take 2++[16,9,9,12,13,16]))=true := by
  decide +kernel

theorem suffix_six (W : List Nat) (h : Tracks 6 W) :
    ∃ A : List Nat,W=A++[14,8,8] := by
  obtain ⟨S,hS,A,hA⟩ := h
  have hs := of_decide_eq_true (List.all_eq_true.mp six_checked S hS)
  refine ⟨A++S.take 5,?_⟩
  calc
    W=A++S := hA
    _=A++(S.take 5++[14,8,8]) := congrArg (fun T : List Nat => A++T) hs
    _=(A++S.take 5)++[14,8,8] := by rw [List.append_assoc]

theorem suffix_nine (W : List Nat) (h : Tracks 9 W) :
    ∃ A : List Nat,W=A++[16,9,9,12,13,16] := by
  obtain ⟨S,hS,A,hA⟩ := h
  have hs := of_decide_eq_true (List.all_eq_true.mp nine_checked S hS)
  refine ⟨A++S.take 2,?_⟩
  calc
    W=A++S := hA
    _=A++(S.take 2++[16,9,9,12,13,16]) := congrArg (fun T : List Nat => A++T) hs
    _=(A++S.take 2)++[16,9,9,12,13,16] := by rw [List.append_assoc]

#print axioms odd_tracks
#print axioms even_tracks
#print axioms suffix_six
#print axioms suffix_nine
end V3LateRefill.OriginalSuffix
