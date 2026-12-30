import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.SixEdges.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.EightEdges.Scalars

namespace N228ClosingPrefix856EightEdges
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing68 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,1,[0],[9],[],true,true,[1],[0],[],false,true,[17],[]⟩

theorem table68 : tableFrame 68=closing68 := rfl
theorem table69 : tableFrame 69=f3 := rfl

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

private theorem formula69_two (a b k : Nat) :
    prefixFrame f3 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f3,digits,exitCarry]

private theorem formula68_three (a b c k : Nat)
    (hg : (a+(b+(c+k)/10)/10)/10=0) :
    prefixFrame closing68 [a,b,c] k =
      [(a+1)%10+9,
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  simp [prefixFrame,closing68,digits,exitCarry,hg]

theorem phase71_prefix14_preimage (P T : List Nat)
    (h : Accept closing71 P (1::4::T)) : ∃ A, P=10::11::A := by
  obtain ⟨a,b,A,rfl⟩ := source_two closing71 P T 1 4 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hfull := exit_bound (a::b::A).reverse 0 (by decide)
    (fun z hz => h.1 z (List.mem_reverse.mp hz))
  have hne : exitCarry (a::b::A).reverse 0≠0 := by
    intro hz
    have hg := h.2.1
    change (if exitCarry (a::b::A).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::A).reverse 0=1 := by omega
  rw [high_cons,high_cons] at hg
  have hp := prefix_two closing71 a b 1 4 A T rfl h
  change prefixFrame closing71 [a,b] (exitCarry A.reverse 0)=[1,4] at hp
  rw [formula71_two] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨rfl,rfl⟩ := Finite.inverse71_one_four a b _ ha hb hk hg hp.1 hp.2.1
  exact ⟨A,rfl⟩

theorem phase70_prefix1011_preimage (P T : List Nat)
    (h : Accept closing70 P (10::11::T)) :
    ∃ a b A, P=a::b::A ∧ (a=4 ∨ a=13) ∧ (b=7 ∨ b=16) := by
  obtain ⟨a,b,A,rfl⟩ := source_two closing70 P T 10 11 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_two closing70 a b 10 11 A T rfl h
  change prefixFrame closing70 [a,b] (exitCarry A.reverse 0)=[10,11] at hp
  rw [formula70_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  exact ⟨a,b,A,rfl,Finite.inverse70_ten_eleven a b _ ha hb hk hp.1 hp.2.1⟩

/-- Three physical source cells are explicit; the moving border17 is retained.
The eventual eight-edge adapter derives this length from the same later word. -/
theorem phase68_no_bad_pair (P T : List Nat) (x y : Nat)
    (hw : 3≤P.length)
    (hbad : (x=11 ∧ y=17) ∨ (x=16 ∧ y=3) ∨ (x=16 ∧ y=7))
    (h : Accept closing68 P (x::y::T)) : False := by
  obtain ⟨a,b,c,A,rfl⟩ : ∃ a b c A, P=a::b::c::A := by
    cases P with
    | nil => simp at hw
    | cons a P =>
      cases P with
      | nil => simp at hw
      | cons b P =>
        cases P with
        | nil => simp at hw
        | cons c A => exact ⟨a,b,c,A,rfl⟩
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 1 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg : exitCarry (a::b::c::A).reverse 1=0 := by
    have hh := h.2.1
    change (if exitCarry (a::b::c::A).reverse 1=0 then true else false)=true at hh
    by_cases hz : exitCarry (a::b::c::A).reverse 1=0
    · exact hz
    · rw [if_neg hz] at hh
      cases hh
  rw [high_cons,high_cons,high_cons] at hg
  have hp := take_window_prefix closing68 [a,b,c] A
  have hz := h.2.2.1
  change frameWindow closing68 ([a,b,c]++A)=[17]++(x::y::T)++[] at hz
  rw [hz] at hp
  have hp' : prefixFrame closing68 [a,b,c] (exitCarry A.reverse 1)=[17,x,y] := by
    simpa using hp.symm
  rw [formula68_three a b c _ hg] at hp'
  simp only [List.cons.injEq] at hp'
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha7 := Finite.head68 a _ ha hbq hg hp'.1
  subst a
  have hx : b%10+(7+(b+(c+exitCarry A.reverse 1)/10)/10)%10=x := by
    simpa using hp'.2.1
  have hy : (c+b/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=y := by
    simpa using hp'.2.2.1
  exact Finite.impossible68_pair b c _ x y hb hc hk hx hy hbad

theorem literal_68_69_pair (P R T : List Nat) (x y : Nat)
    (hw : 3≤P.length) (hx : x=4 ∨ x=13) (hy : y=7 ∨ y=16)
    (h68 : Accept closing68 P R) (h69 : Accept f3 R (x::y::T)) :
    x=4 ∧ y=7 := by
  obtain ⟨a,b,A,rfl⟩ := source_two f3 R T x y (by decide) h69
  have ha := h69.1 a (by simp)
  have hb := h69.1 b (by simp)
  have bA : bounded A := fun z hz => h69.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := ((accept3 (a::b::A) (x::y::T)).mp h69).2.1
  rw [high_cons,high_cons] at hg
  have hp := prefix_two f3 a b x y A T rfl h69
  change prefixFrame f3 [a,b] (exitCarry A.reverse 0)=[x,y] at hp
  rw [formula69_two] at hp
  simp only [List.cons.injEq] at hp
  have hc := Finite.inverse69_pair a b _ x y ha hb hk hg hp.1 hp.2.1 hx hy
  rcases hc with hc|hc|hc|hc
  · exact hc
  · exact False.elim (phase68_no_bad_pair P A a b hw (Or.inl hc) h68)
  · exact False.elim (phase68_no_bad_pair P A a b hw (Or.inr (Or.inl hc)) h68)
  · exact False.elim (phase68_no_bad_pair P A a b hw (Or.inr (Or.inr hc)) h68)

/-- Eight actual incoming edges force the same phase70 source to begin4,7.
The physical-length premise of the moving phase68 calculation is derived
from the already proved four-cell phase74 predecessor in this same chain. -/
theorem literal_eight_closing856_source (A B P R U V W Z T : List Nat)
    (h68 : Accept closing68 A B) (h69 : Accept f3 B P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::6::T)) :
    ∃ D, P=4::7::D := by
  obtain ⟨D,hW⟩ := N228ClosingPrefix856FourEdges.literal_closing856_source
    U V W Z T h72 h73 h74 h75
  have hwW : 4≤W.length := by
    rw [hW]
    simp only [List.length_cons]
    omega
  have hn68 := accepted_length closing68 A B (by decide) h68
  have hn69 := accepted_length f3 B P (by decide) h69
  have hn70 := accepted_length closing70 P R (by decide) h70
  have hn71 := accepted_length closing71 R U (by decide) h71
  have hn72 := accepted_length closing72 U V (by decide) h72
  have hn73 := accepted_length f1 V W (by decide) h73
  have hwA : 3≤A.length := by omega
  obtain ⟨C,rfl⟩ := N228ClosingPrefix856SixEdges.literal_six_closing856_source
    P R U V W Z T h70 h71 h72 h73 h74 h75
  obtain ⟨E,rfl⟩ := phase71_prefix14_preimage R C h71
  obtain ⟨a,b,F,rfl,ha,hb⟩ := phase70_prefix1011_preimage P E h70
  obtain ⟨rfl,rfl⟩ := literal_68_69_pair A B F a b hwA ha hb h68 h69
  exact ⟨F,rfl⟩

#print axioms phase71_prefix14_preimage
#print axioms phase70_prefix1011_preimage
#print axioms phase68_no_bad_pair
#print axioms literal_68_69_pair
#print axioms literal_eight_closing856_source
end N228ClosingPrefix856EightEdges
