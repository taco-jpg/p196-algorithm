import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TenEdges.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TwelveEdges.Scalars

namespace N228ClosingPrefix856TwelveEdges
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
set_option Elab.async false
set_option maxHeartbeats 4000000

def closing64 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[2]⟩

def closing65 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩

theorem table64 : tableFrame 64=closing64 := rfl
theorem table65 : tableFrame 65=closing65 := rfl

private theorem source_one
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x : Nat) (gf : Geometry f)
    (h : Accept f P (x::T)) : ∃ a A, P=a::A := by
  have hn := accepted_length f P (x::T) gf h
  cases P with
  | nil => simp at hn
  | cons a A => exact ⟨a,A,rfl⟩

private theorem prefix_one
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a x : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::A) (x::T)) :
    prefixFrame f [a] (exitCarry A.reverse f.highIn)=[x] := by
  have hp := take_window_prefix f [a] A
  have hw := h.2.2.1
  change frameWindow f ([a]++A)=f.targetLeft++(x::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula64_one (a k : Nat) (ha : a≤18) (hk : k≤1) :
    prefixFrame closing64 [a] k = [a%10+(3+(a+k)/10)] := by
  have hq : (a+k)/10=0 ∨ (a+k)/10=1 := by omega
  rcases hq with hq|hq <;> simp [prefixFrame,closing64,digits,exitCarry,hq]

private theorem formula65_one (a k : Nat) :
    prefixFrame closing65 [a] k = [a%10+(a+k)%10] := by
  simp [prefixFrame,closing65,digits,exitCarry]

private theorem formula66_one (a k : Nat) (ha : a≤18) (hk : k≤1) :
    prefixFrame f8 [a] k = [(a+1)%10+(7+(a+k)/10)] := by
  have hq : (a+k)/10=0 ∨ (a+k)/10=1 := by omega
  rcases hq with hq|hq <;> simp [prefixFrame,f8,digits,exitCarry,hq]

private theorem formula67_one (a k : Nat) :
    prefixFrame f1 [a] k = [(a+1)%10+(a+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem phase65_exit_one (P Z : List Nat)
    (h : Accept closing65 P Z) : exitCarry P.reverse 0=1 := by
  have hb := exit_bound P.reverse 0 (by decide)
    (fun z hz => h.1 z (List.mem_reverse.mp hz))
  have hn : exitCarry P.reverse 0≠0 := by
    intro hz
    have hg := h.2.1
    change (if exitCarry P.reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  omega

theorem phase67_head7_preimage (P T : List Nat)
    (h : Accept f1 P (7::T)) : ∃ A, P=13::A := by
  obtain ⟨a,A,rfl⟩ := source_one f1 P T 7 (by decide) h
  have ha := h.1 a (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := ((accept1 (a::A) (7::T)).mp h).2.1
  rw [high_cons] at hg
  have hp := prefix_one f1 a 7 A T rfl h
  change prefixFrame f1 [a] (exitCarry A.reverse 0)=[7] at hp
  rw [formula67_one] at hp
  simp only [List.cons.injEq] at hp
  have ha13 := Finite.head67_seven a _ ha hk hg hp.1
  subst a
  exact ⟨A,rfl⟩

theorem phase66_head13_preimage (P T : List Nat)
    (h : Accept f8 P (13::T)) :
    (∃ A, P=5::A) ∨ ∃ A, P=14::A := by
  obtain ⟨a,A,rfl⟩ := source_one f8 P T 13 (by decide) h
  have ha := h.1 a (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_one f8 a 13 A T rfl h
  change prefixFrame f8 [a] (exitCarry A.reverse 0)=[13] at hp
  rw [formula66_one a _ ha hk] at hp
  simp only [List.cons.injEq] at hp
  rcases Finite.head66_thirteen a _ ha hk hp.1 with ha5|ha14
  · subst a
    exact Or.inl ⟨A,rfl⟩
  · subst a
    exact Or.inr ⟨A,rfl⟩

theorem phase65_head14_preimage (P T : List Nat)
    (h : Accept closing65 P (14::T)) : ∃ A, P=17::A := by
  obtain ⟨a,A,rfl⟩ := source_one closing65 P T 14 (by decide) h
  have ha := h.1 a (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := phase65_exit_one (a::A) (14::T) h
  rw [high_cons] at hg
  have hp := prefix_one closing65 a 14 A T rfl h
  change prefixFrame closing65 [a] (exitCarry A.reverse 0)=[14] at hp
  rw [formula65_one] at hp
  simp only [List.cons.injEq] at hp
  have ha17 := Finite.head65_fourteen a _ ha hk hg hp.1
  subst a
  exact ⟨A,rfl⟩

theorem phase64_head_bound (P T : List Nat) (x : Nat)
    (h : Accept closing64 P (x::T)) : x≤13 := by
  obtain ⟨a,A,rfl⟩ := source_one closing64 P T x (by decide) h
  have ha := h.1 a (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 1 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_one closing64 a x A T rfl h
  change prefixFrame closing64 [a] (exitCarry A.reverse 1)=[x] at hp
  rw [formula64_one a _ ha hk] at hp
  simp only [List.cons.injEq] at hp
  have hr : a%10<10 := Nat.mod_lt _ (by decide)
  have hq : (a+exitCarry A.reverse 1)/10≤1 := by omega
  omega

theorem phase65_head5_preimage (P T : List Nat)
    (h : Accept closing65 P (5::T)) :
    ∃ A, P=12::A ∧ exitCarry A.reverse 0=1 := by
  obtain ⟨a,A,rfl⟩ := source_one closing65 P T 5 (by decide) h
  have ha := h.1 a (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := phase65_exit_one (a::A) (5::T) h
  rw [high_cons] at hg
  have hp := prefix_one closing65 a 5 A T rfl h
  change prefixFrame closing65 [a] (exitCarry A.reverse 0)=[5] at hp
  rw [formula65_one] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨ha12,hk1⟩ := Finite.head65_five a _ ha hk hg hp.1
  subst a
  exact ⟨A,rfl,hk1⟩

theorem phase64_head12_preimage (P T : List Nat)
    (h : Accept closing64 P (12::T)) :
    (∃ A, P=9::A ∧ exitCarry A.reverse 1=0) ∨ ∃ A, P=18::A := by
  obtain ⟨a,A,rfl⟩ := source_one closing64 P T 12 (by decide) h
  have ha := h.1 a (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 1 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hp := prefix_one closing64 a 12 A T rfl h
  change prefixFrame closing64 [a] (exitCarry A.reverse 1)=[12] at hp
  rw [formula64_one a _ ha hk] at hp
  simp only [List.cons.injEq] at hp
  rcases Finite.head64_twelve a _ ha hk hp.1 with ⟨ha9,hk0⟩|ha18
  · subst a
    exact Or.inl ⟨A,rfl,hk0⟩
  · subst a
    exact Or.inr ⟨A,rfl⟩


/-- Twelve actual incoming edges keep every intermediate word and both
phase64/65 suffix carries. The alternative phase66 head14 is incompatible
with the real phase64 output bound. -/
theorem literal_twelve_closing856_sources
    (X Y A B C D P R U V W Z T : List Nat)
    (h64 : Accept closing64 X Y) (h65 : Accept closing65 Y A)
    (h66 : Accept f8 A B) (h67 : Accept f1 B C)
    (h68 : Accept closing68 C D) (h69 : Accept f3 D P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::6::T)) :
    ∃ A65 A66, Y=12::A65 ∧ exitCarry A65.reverse 0=1 ∧ A=5::A66 ∧
      ((∃ A64, X=9::A64 ∧ exitCarry A64.reverse 1=0) ∨
       ∃ A64, X=18::A64) := by
  obtain ⟨E,hC⟩ := literal_ten_closing856_source
    A B C D P R U V W Z T h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  have h67' : Accept f1 B (7::13::18::E) := by
    rw [←hC]
    exact h67
  obtain ⟨F,hB⟩ := phase67_head7_preimage B (13::18::E) h67'
  have h66' : Accept f8 A (13::F) := by
    rw [←hB]
    exact h66
  have hA5 : ∃ A66, A=5::A66 := by
    rcases phase66_head13_preimage A F h66' with h5|⟨G,h14⟩
    · exact h5
    · have h65' : Accept closing65 Y (14::G) := by
        rw [←h14]
        exact h65
      obtain ⟨H,hY⟩ := phase65_head14_preimage Y G h65'
      have h64' : Accept closing64 X (17::H) := by
        rw [←hY]
        exact h64
      have hb := phase64_head_bound X H 17 h64'
      omega
  obtain ⟨A66,hA⟩ := hA5
  have h65' : Accept closing65 Y (5::A66) := by
    rw [←hA]
    exact h65
  obtain ⟨A65,hY,hk⟩ := phase65_head5_preimage Y A66 h65'
  have h64' : Accept closing64 X (12::A65) := by
    rw [←hY]
    exact h64
  exact ⟨A65,A66,hY,hk,hA,phase64_head12_preimage X A65 h64'⟩

#print axioms phase67_head7_preimage
#print axioms phase66_head13_preimage
#print axioms phase65_head14_preimage
#print axioms phase64_head_bound
#print axioms phase65_head5_preimage
#print axioms phase64_head12_preimage
#print axioms literal_twelve_closing856_sources
end N228ClosingPrefix856TwelveEdges
