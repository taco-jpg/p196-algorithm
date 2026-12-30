import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Pair18_14.Scalar

namespace N228ClosingPair1814
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000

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

private theorem formula74 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,c] k =
      [a%10+(5+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;> simp [prefixFrame,closingEven,digits,exitCarry,hh]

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

/-- The true final moving edge forces the complete three-cell predecessor. -/
theorem preimage75 (Z T : List Nat)
    (h : Accept closingOdd Z (18::14::T)) :
    ∃ A, Z=6::9::7::A := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (18::14::T) h
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=9 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 14::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=7 := by omega
      subst c
      exact ⟨C,rfl⟩

/-- Both possible phase74 source heads are retained; the rest is arbitrary. -/
theorem preimage74 (P T : List Nat)
    (h : Accept closingEven P (6::9::7::T)) :
    ∃ x A, P=x::17::9::A ∧ (x=1 ∨ x=10) := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three closingEven P T 6 9 7 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := prefix_three closingEven a b c 6 9 7 A T rfl h
  change prefixFrame closingEven [a,b,c] (exitCarry A.reverse 1)=[6,9,7] at hp
  rw [formula74 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨hx,rfl,rfl⟩ := inverse74 a b c _ ha hb hc hk hp.1 hp.2.1 hp.2.2.1
  exact ⟨a,A,rfl,hx⟩

/-- Phase73 leaves only heads which the preceding even edge rejects. -/
theorem preimage73 (P T : List Nat) (x : Nat) (hx : x=1 ∨ x=10)
    (h : Accept f1 P (x::17::9::T)) :
    ∃ a b c A, P=a::b::c::A ∧
      ((a=10 ∧ b=8 ∧ c=4) ∨ (a=14 ∧ b=18)) := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three f1 P T x 17 9 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept1 (a::b::c::A) (x::17::9::T)).mp h).2.1
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three f1 a b c x 17 9 A T rfl h
  change prefixFrame f1 [a,b,c] (exitCarry A.reverse 0)=[x,17,9] at hp
  rw [formula73] at hp
  simp only [List.cons.injEq] at hp
  have h0 : (a+1)%10+(a+(b+(c+exitCarry A.reverse 0)/10)/10)%10=1 ∨
      (a+1)%10+(a+(b+(c+exitCarry A.reverse 0)/10)/10)%10=10 := by
    rw [hp.1]
    exact hx
  have hi := inverse73 a b c _ ha hb hc hk hg h0 hp.2.1 hp.2.2.1
  refine ⟨a,b,c,A,rfl,?_⟩
  rcases hi with hi|hi
  · exact Or.inl hi
  · exact Or.inr ⟨hi.1,hi.2.1⟩

theorem phase72_forbidden (P T : List Nat) (x y z : Nat)
    (hbad : (x=10 ∧ y=8 ∧ z=4) ∨ (x=14 ∧ y=18))
    (h : Accept closing72 P (x::y::z::T)) : False := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three closing72 P T x y z (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := prefix_three closing72 a b c x y z A T rfl h
  change prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1)=[x,y,z] at hp
  rw [formula72 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  apply impossible72 a b c _ ha hb hc hk
  simpa only [hp.1,hp.2.1,hp.2.2.1] using hbad

/-- Four actual closing edges cannot return a word beginning18,14.
All intermediate words are shared, with arbitrary width and arbitrary tails. -/
theorem literal_no_pair1814 (U V W Z T : List Nat)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (18::14::T)) : False := by
  obtain ⟨A,rfl⟩ := preimage75 Z T h75
  obtain ⟨x,B,rfl,hx⟩ := preimage74 W A h74
  obtain ⟨a,b,c,C,rfl,hbad⟩ := preimage73 V B x hx h73
  exact phase72_forbidden U C a b c hbad h72

#print axioms preimage75
#print axioms preimage74
#print axioms preimage73
#print axioms phase72_forbidden
#print axioms literal_no_pair1814
end N228ClosingPair1814
