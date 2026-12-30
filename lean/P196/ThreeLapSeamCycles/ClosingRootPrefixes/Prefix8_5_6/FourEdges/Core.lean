import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.FourEdges.Scalars

namespace N228ClosingPrefix856FourEdges
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing72 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[8],[],true,true,[1],[9],[],true,true,[],[5]⟩

theorem table72 : tableFrame 72 = closing72 := rfl
theorem table73 : tableFrame 73 = f1 := rfl

private theorem source_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (x y z : Nat)
    (gf : Geometry f) (h : Accept f P (x::y::z::T)) :
    ∃ a b c A, P=a::b::c::A := by
  have hn := accepted_length f P (x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c A => exact ⟨a,b,c,A,rfl⟩

private theorem prefix_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (a b c x y z : Nat) (A T : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula73 (a b c k : Nat) :
    prefixFrame f1 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem formula72 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing72 [a,b,c] k =
      [(a+1)%10+(8+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;> simp [prefixFrame,closing72,digits,exitCarry,hh]

theorem phase73_prefix10129_preimage (P T : List Nat)
    (h : Accept f1 P (10::12::9::T)) :
    ∃ A, P=14::15::14::A := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three f1 P T 10 12 9 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept1 (a::b::c::A) (10::12::9::T)).mp h).2.1
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three f1 a b c 10 12 9 A T rfl h
  change prefixFrame f1 [a,b,c] (exitCarry A.reverse 0)=[10,12,9] at hp
  rw [formula73] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨rfl,rfl,rfl⟩ := Finite.inverse73_ten129 a b c _ ha hb hc hk
    hg hp.1 hp.2.1 hp.2.2.1
  exact ⟨A,rfl⟩

theorem phase72_no_prefix141514 (P T : List Nat)
    (h : Accept closing72 P (14::15::14::T)) : False := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three closing72 P T 14 15 14 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := prefix_three closing72 a b c 14 15 14 A T rfl h
  change prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1)=[14,15,14] at hp
  rw [formula72 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  exact Finite.impossible72_141514 a b c _ ha hb hc hk hp.1 hp.2.1 hp.2.2.1

/-- The same intermediate word links the two actual earlier closing edges. -/
theorem literal_72_73_no_prefix10129 (U V T : List Nat)
    (h72 : Accept closing72 U V)
    (h73 : Accept f1 V (10::12::9::T)) : False := by
  obtain ⟨A,rfl⟩ := phase73_prefix10129_preimage V T h73
  exact phase72_no_prefix141514 U A h72

private theorem phase75_prefix856_middle (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::5::6::T)) :
    ∃ A, Z=6::4::2::13::A := by
  obtain ⟨A,rfl,b,g,hout⟩ := phase75_exact_cut Z (8::5::6::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at hout
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun v hv => b v (by simp [hv])
    have hA := exit_bound A.reverse 0 (by decide)
      (fun v hv => bA v (List.mem_reverse.mp hv))
    rw [high_cons] at g
    rw [aligned_cons] at hout
    simp only [List.cons_append,List.cons.injEq] at hout
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 5::6::T=aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hout.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun v hv => bA v (by simp [hv])
      have hC := exit_bound C.reverse 0 (by decide)
        (fun v hv => bC v (List.mem_reverse.mp hv))
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=2 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      have wt' : 6::T=aligned C 0 0++[4+exitCarry C 0] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt'
      | cons d D =>
        have bd := bC d (by simp)
        have bD : bounded D := fun v hv => bC v (by simp [hv])
        have hD := exit_bound D.reverse 0 (by decide)
          (fun v hv => bD v (List.mem_reverse.mp hv))
        rw [high_cons] at hgC
        rw [aligned_cons] at wt'
        simp only [List.cons_append,List.cons.injEq] at wt'
        obtain ⟨hd,hgD⟩ := N228ClosingPrefix856.Finite.third_six_checked
          ⟨d,by omega⟩ ⟨exitCarry D.reverse 0,by omega⟩ hgC wt'.1.symm
        change d=13 at hd
        subst d
        exact ⟨D,rfl⟩

private theorem phase74_six_head (a : Nat) (A T : List Nat)
    (h : Accept closingEven (a::A) (6::T)) : a=1 ∨ a=10 := by
  have ha : a≤18 := h.1 a (by simp)
  let k := exitCarry A.reverse 1
  have hk : k≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := take_window_prefix closingEven [a] A
  have hw := h.2.2.1
  change frameWindow closingEven ([a]++A)=[]++(6::T)++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closingEven [a] k=[6] := by
    simpa [closingEven,k] using hp.symm
  have hv := congrArg (fun L : List Nat => L.headD 0) hp'
  have hq : (a+k)/10=0 ∨ (a+k)/10=1 := by omega
  have hh : a%10+(5+(a+k)/10)=6 := by
    rcases hq with hq|hq
    all_goals simpa [prefixFrame,closingEven,digits,exitCarry,hq] using hv
  exact N228ClosingPrefix844.Finite.head_checked
    ⟨a,by omega⟩ ⟨k,by omega⟩ hh

/-- Four actual closing edges force the phase74 source head to1.
Every intermediate word is shared and the remaining root suffix is arbitrary. -/
theorem literal_closing856_source (U V W Z T : List Nat)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::6::T)) :
    ∃ A, W=1::12::9::3::A := by
  obtain ⟨B,rfl⟩ := phase75_prefix856_middle Z T h75
  obtain ⟨a,A,rfl,hl⟩ :=
    N228ClosingPrefix856.phase74_prefix64213_structure W B h74
  have ha := phase74_six_head a (12::9::3::A) (4::2::13::B) h74
  rcases ha with ha|ha
  · subst a
    exact ⟨A,rfl⟩
  · subst a
    exact False.elim (literal_72_73_no_prefix10129 U V (3::A) h72 h73)

#print axioms phase73_prefix10129_preimage
#print axioms phase72_no_prefix141514
#print axioms literal_72_73_no_prefix10129
#print axioms literal_closing856_source
end N228ClosingPrefix856FourEdges
