import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.FourEdges.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.SixEdges.Scalars

namespace N228ClosingPrefix856SixEdges
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing70 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[4],[5],[],true,true,[5],[6],[],true,true,[],[5]⟩

def closing71 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩

theorem table70 : tableFrame 70=closing70 := rfl
theorem table71 : tableFrame 71=closing71 := rfl

private theorem source_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::T)) : ∃ a b A, P=a::b::A := by
  have hn := accepted_length f P (x::y::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b A => exact ⟨a,b,A,rfl⟩

private theorem prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula73_two (a b k : Nat) :
    prefixFrame f1 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem formula72_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing72 [a,b] k =
      [(a+1)%10+(8+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing72,digits,exitCarry,haq]

private theorem formula71_two (a b k : Nat) :
    prefixFrame closing71 [a,b] k =
      [a%10+(a+(b+k)/10)%10,
       (b+a/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing71,digits,exitCarry]

private theorem formula70_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing70 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing70,digits,exitCarry,haq]

theorem phase73_prefix112_preimage (P T : List Nat)
    (h : Accept f1 P (1::12::T)) : ∃ A, P=10::5::A := by
  obtain ⟨a,b,A,rfl⟩ := source_two f1 P T 1 12 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := ((accept1 (a::b::A) (1::12::T)).mp h).2.1
  rw [high_cons,high_cons] at hg
  have hp := prefix_two f1 a b 1 12 A T rfl h
  change prefixFrame f1 [a,b] (exitCarry A.reverse 0)=[1,12] at hp
  rw [formula73_two] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨rfl,rfl⟩ := Finite.inverse73_one_twelve a b _ ha hb hk hg hp.1 hp.2.1
  exact ⟨A,rfl⟩

theorem phase72_prefix105_preimage (P T : List Nat)
    (h : Accept closing72 P (10::5::T)) :
    ∃ a b A, P=a::b::A ∧ (a=1 ∨ a=10) ∧ (b=4 ∨ b=13) := by
  obtain ⟨a,b,A,rfl⟩ := source_two closing72 P T 10 5 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 1 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_two closing72 a b 10 5 A T rfl h
  change prefixFrame closing72 [a,b] (exitCarry A.reverse 1)=[10,5] at hp
  rw [formula72_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  exact ⟨a,b,A,rfl,Finite.inverse72_ten_five a b _ ha hb hk hp.1 hp.2.1⟩

theorem phase70_no_bad_pair (P T : List Nat) (x y : Nat)
    (hbad : (x=10 ∧ y=16) ∨ (x=15 ∧ y=1) ∨ (x=15 ∧ y=6))
    (h : Accept closing70 P (x::y::T)) : False := by
  obtain ⟨a,b,A,rfl⟩ := source_two closing70 P T x y (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_two closing70 a b x y A T rfl h
  change prefixFrame closing70 [a,b] (exitCarry A.reverse 0)=[x,y] at hp
  rw [formula70_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  exact Finite.impossible70_pair a b _ x y ha hb hk hp.1 hp.2.1 hbad

/-- The actual phase71 high-exit guard and the same phase70 target remove
three scalar alternatives. No independently chosen suffix carry is used. -/
theorem literal_70_71_pair (P R T : List Nat) (x y : Nat)
    (hx : x=1 ∨ x=10) (hy : y=4 ∨ y=13)
    (h70 : Accept closing70 P R)
    (h71 : Accept closing71 R (x::y::T)) : x=1 ∧ y=4 := by
  obtain ⟨a,b,A,rfl⟩ := source_two closing71 R T x y (by decide) h71
  have ha := h71.1 a (by simp)
  have hb := h71.1 b (by simp)
  have bA : bounded A := fun z hz => h71.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hfull := exit_bound (a::b::A).reverse 0 (by decide)
    (fun z hz => h71.1 z (List.mem_reverse.mp hz))
  have hne : exitCarry (a::b::A).reverse 0≠0 := by
    intro hz
    have hg := h71.2.1
    change (if exitCarry (a::b::A).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::A).reverse 0=1 := by omega
  rw [high_cons,high_cons] at hg
  have hp := prefix_two closing71 a b x y A T rfl h71
  change prefixFrame closing71 [a,b] (exitCarry A.reverse 0)=[x,y] at hp
  rw [formula71_two] at hp
  simp only [List.cons.injEq] at hp
  have hc := Finite.inverse71_pair a b _ x y ha hb hk hg hp.1 hp.2.1 hx hy
  rcases hc with hc|hc|hc|hc
  · exact hc
  · exact False.elim (phase70_no_bad_pair P A a b (Or.inl hc) h70)
  · exact False.elim (phase70_no_bad_pair P A a b (Or.inr (Or.inl hc)) h70)
  · exact False.elim (phase70_no_bad_pair P A a b (Or.inr (Or.inr hc)) h70)

/-- Six actual incoming edges refine the phase72 source to the prefix1,4.
This is a necessary predecessor constraint, not a root856 exclusion. -/
theorem literal_six_closing856_source (P R U V W Z T : List Nat)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::6::T)) :
    ∃ A, U=1::4::A := by
  obtain ⟨A,rfl⟩ := N228ClosingPrefix856FourEdges.literal_closing856_source
    U V W Z T h72 h73 h74 h75
  obtain ⟨B,rfl⟩ := phase73_prefix112_preimage V (9::3::A) h73
  obtain ⟨a,b,C,rfl,ha,hb⟩ := phase72_prefix105_preimage U B h72
  obtain ⟨rfl,rfl⟩ := literal_70_71_pair P R C a b ha hb h70 h71
  exact ⟨C,rfl⟩

#print axioms phase73_prefix112_preimage
#print axioms phase72_prefix105_preimage
#print axioms phase70_no_bad_pair
#print axioms literal_70_71_pair
#print axioms literal_six_closing856_source
end N228ClosingPrefix856SixEdges
