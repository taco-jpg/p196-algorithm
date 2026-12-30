import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.EightEdges.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TenEdges.Scalars

namespace N228ClosingPrefix856TenEdges
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem table66 : tableFrame 66=f8 := rfl
theorem table67 : tableFrame 67=f1 := rfl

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

private theorem formula67_two (a b k : Nat) :
    prefixFrame f1 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem formula66_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame f8 [a,b] k =
      [(a+1)%10+(7+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,f8,digits,exitCarry,haq]

theorem phase69_prefix47_preimage (P T : List Nat)
    (h : Accept f3 P (4::7::T)) : ∃ A, P=11::13::A := by
  obtain ⟨a,b,A,rfl⟩ := source_two f3 P T 4 7 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := ((accept3 (a::b::A) (4::7::T)).mp h).2.1
  rw [high_cons,high_cons] at hg
  have hp := prefix_two f3 a b 4 7 A T rfl h
  change prefixFrame f3 [a,b] (exitCarry A.reverse 0)=[4,7] at hp
  rw [formula69_two] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨rfl,rfl⟩ := Finite.inverse69_four_seven a b _ ha hb hk hg hp.1 hp.2.1
  exact ⟨A,rfl⟩

/-- The same moving source has three physical cells and its actual high exit
is zero. The actual suffix contributes one shared carry throughout the formula. -/
theorem phase68_prefix1113_preimage (P T : List Nat) (hw : 3≤P.length)
    (h : Accept closing68 P (11::13::T)) :
    (∃ A, P=7::4::A) ∨ (∃ A, P=7::13::18::A) := by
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
  change frameWindow closing68 ([a,b,c]++A)=[17]++(11::13::T)++[] at hz
  rw [hz] at hp
  have hp' : prefixFrame closing68 [a,b,c] (exitCarry A.reverse 1)=[17,11,13] := by
    simpa using hp.symm
  rw [formula68_three a b c _ hg] at hp'
  simp only [List.cons.injEq] at hp'
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha7 := N228ClosingPrefix856EightEdges.Finite.head68 a _ ha hbq hg hp'.1
  subst a
  have hx : b%10+(7+(b+(c+exitCarry A.reverse 1)/10)/10)%10=11 := by
    simpa using hp'.2.1
  have hy : (c+b/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=13 := by
    simpa using hp'.2.2.1
  rcases Finite.inverse68_eleven_thirteen b c _ hb hc hk hx hy with hb4|⟨hb13,hc18⟩
  · subst b
    exact Or.inl ⟨c::A,rfl⟩
  · subst b
    subst c
    exact Or.inr ⟨A,rfl⟩

theorem phase67_prefix74_preimage (P T : List Nat)
    (h : Accept f1 P (7::4::T)) : ∃ A, P=13::1::A := by
  obtain ⟨a,b,A,rfl⟩ := source_two f1 P T 7 4 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := ((accept1 (a::b::A) (7::4::T)).mp h).2.1
  rw [high_cons,high_cons] at hg
  have hp := prefix_two f1 a b 7 4 A T rfl h
  change prefixFrame f1 [a,b] (exitCarry A.reverse 0)=[7,4] at hp
  rw [formula67_two] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨rfl,rfl⟩ := Finite.inverse67_seven_four a b _ ha hb hk hg hp.1 hp.2.1
  exact ⟨A,rfl⟩

theorem phase66_no_prefix131 (P T : List Nat)
    (h : Accept f8 P (13::1::T)) : False := by
  obtain ⟨a,b,A,rfl⟩ := source_two f8 P T 13 1 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_two f8 a b 13 1 A T rfl h
  change prefixFrame f8 [a,b] (exitCarry A.reverse 0)=[13,1] at hp
  rw [formula66_two a b _ ha hb hk] at hp
  simp only [List.cons.injEq] at hp
  exact Finite.impossible66_thirteen_one a b _ ha hb hk hp.1 hp.2.1

theorem literal_66_67_no_prefix74 (P R T : List Nat)
    (h66 : Accept f8 P R) (h67 : Accept f1 R (7::4::T)) : False := by
  obtain ⟨A,hR⟩ := phase67_prefix74_preimage R T h67
  rw [hR] at h66
  exact phase66_no_prefix131 P A h66

/-- Ten actual incoming edges force the same phase68 source to begin7,13,18.
The physical-length premise is derived from the same later phase74 word. -/
theorem literal_ten_closing856_source (A B C D P R U V W Z T : List Nat)
    (h66 : Accept f8 A B) (h67 : Accept f1 B C)
    (h68 : Accept closing68 C D) (h69 : Accept f3 D P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::6::T)) :
    ∃ E, C=7::13::18::E := by
  obtain ⟨F,hW⟩ := N228ClosingPrefix856FourEdges.literal_closing856_source
    U V W Z T h72 h73 h74 h75
  have hwW : 4≤W.length := by
    rw [hW]
    simp only [List.length_cons]
    omega
  have hn68 := accepted_length closing68 C D (by decide) h68
  have hn69 := accepted_length f3 D P (by decide) h69
  have hn70 := accepted_length closing70 P R (by decide) h70
  have hn71 := accepted_length closing71 R U (by decide) h71
  have hn72 := accepted_length closing72 U V (by decide) h72
  have hn73 := accepted_length f1 V W (by decide) h73
  have hwC : 3≤C.length := by omega
  obtain ⟨E,hP⟩ := N228ClosingPrefix856EightEdges.literal_eight_closing856_source
    C D P R U V W Z T h68 h69 h70 h71 h72 h73 h74 h75
  have h69' : Accept f3 D (4::7::E) := by
    rw [←hP]
    exact h69
  obtain ⟨F,hD⟩ := phase69_prefix47_preimage D E h69'
  have h68' : Accept closing68 C (11::13::F) := by
    rw [←hD]
    exact h68
  rcases phase68_prefix1113_preimage C F hwC h68' with ⟨G,hC⟩|⟨G,hC⟩
  · have h67' : Accept f1 B (7::4::G) := by
      rw [←hC]
      exact h67
    exact False.elim (literal_66_67_no_prefix74 A B G h66 h67')
  · exact ⟨G,hC⟩

#print axioms phase69_prefix47_preimage
#print axioms phase68_prefix1113_preimage
#print axioms phase67_prefix74_preimage
#print axioms phase66_no_prefix131
#print axioms literal_66_67_no_prefix74
#print axioms literal_ten_closing856_source
end N228ClosingPrefix856TenEdges
