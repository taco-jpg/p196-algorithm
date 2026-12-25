> **English reading copy.** The [preserved original document](https://github.com/taco-jpg/p196-algorithm/blob/2e2c3125be9db7d813c7f10d55c2db8d5907b38f/research/checkpoints/d64b-whole5-twelve856-main-20261223/twelve_edges856/original_publication_body.md) remains byte-for-byte unchanged for its recorded source and verification bindings. This copy restores English prose only; its mathematical statements and historical verification claims are unchanged.

## Checked necessary predecessors after twelve actual closing edges

For every original `First228` root, independently at `k : Fin 3`, the completed theorem is:

```text
Q (76*k.val) = 8::5::6::T
  ⇒ ∃ A65 A66,
       Q ((76*k.val+217)%228) = 12::A65
       ∧ exitCarry A65.reverse 0 = 1
       ∧ Q ((76*k.val+218)%228) = 5::A66
       ∧ ((∃ A64, Q ((76*k.val+216)%228) = 9::A64
                    ∧ exitCarry A64.reverse 1 = 0)
          ∨ ∃ A64, Q ((76*k.val+216)%228) = 18::A64)
```

All twelve incoming edges at phases64..75 use the same actual intermediate words and their actual suffix carries. The root tail is arbitrary. The proof derives the physical length it uses; it adds no width, mass, or equal-root premise. This is a necessary predecessor result. It does not exclude root856 or resolve P196.

| Original root index | Phase64 predecessor | Phase65 predecessor | Phase66 predecessor |
|---|---:|---:|---:|
| 0 | 216 | 217 | 218 |
| 76 | 64 | 65 | 66 |
| 152 | 140 | 141 | 142 |

### Completed evidence

- Exact source commit: `785ab108262541363e58e4515df9746785225fbf`.
- Canonical run [51663947210](https://github.com/taco-jpg/p196-algorithm/actions/runs/51663947210), job159699692994: 3 selected builds, 3 fresh official replays, 0 accepted unchanged, and 13 endpoint audits.
- Original artifact17800126605: 9,052,357 bytes, SHA256 `906ca0caf13ae986ac718ec26eb868b04c8296a7866700792c5368c48673ff06`.
- One local Python intake completed with exit0. Independent direct review checked all45 ZIP members,34 receipted hashes,89 source identities,3 fresh keys/traces, and 13 audits. The original ZIP contains3 selected source bodies;86 baseline bodies were checked against the exact local payload and canonical source identities. Remote object-byte identities remain receipt-bound.
- Final gate SHA256: `c11519c0e8496626affe9314d7ec88e87899ab6a6b6c49b22f4e78754961b1d6`.
- Actual execution SHA256: `aad80e257627e965744b36064ddd32d93f9febf37717cb485f7bc738cb311972`.
- Independent actual review SHA256: `85fef3c7ca2b6f4b5585135d277e257e6ed6ed37e22d3919b0c74e4bdde15765`.
- Frozen manifest SHA256: `1657d4fe97aee6c107d119ba31cb7b53244defb76f7ab329d589ff1e8532d615`.
- Compilation and official replay were remote. The artifact intake and separate direct review were local; no additional remote validation workflow or local Lean run is claimed. Delivery metadata was retained before the shared GitHub rate limit; no later refresh is inferred.
- Original construction queries:0. Existing finite discovery/probe reruns:0. Runtime integration remains a separate review.

The two earlier failed attempts remain preserved. The final successful source uses a private kernel check of the same39 index facts and the corrected `let` separator. All public words, guards, carries, and transports are unchanged. Failed compiler recovery output is not proof evidence.

### Complete exact sources

#### `lean/P196/N228ClosingPrefix856TwelveEdges/Scalars.lean`

SHA256 `540b4d7d9e295f68615678393ff9878c77853635e2e6ae694a5efd3a9aeeda3c`.

```lean
import Lean.Elab.Tactic.Omega

namespace N228ClosingPrefix856TwelveEdges.Finite
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem head67_seven_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=1 →
    (a.val+1)%10+(a.val+k.val)%10=7 → a.val=13 := by
  decide +kernel

theorem head67_seven (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hg : (a+k)/10=1)
    (hx : (a+1)%10+(a+k)%10=7) : a=13 :=
  head67_seven_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx

private theorem head66_thirteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+1)%10+(7+(a.val+k.val)/10)=13 → a.val=5 ∨ a.val=14 := by
  decide +kernel

theorem head66_thirteen (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hx : (a+1)%10+(7+(a+k)/10)=13) : a=5 ∨ a=14 :=
  head66_thirteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx

private theorem head65_fourteen_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=1 →
    a.val%10+(a.val+k.val)%10=14 → a.val=17 := by
  decide +kernel

theorem head65_fourteen (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hg : (a+k)/10=1)
    (hx : a%10+(a+k)%10=14) : a=17 :=
  head65_fourteen_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx

private theorem head65_five_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    (a.val+k.val)/10=1 →
    a.val%10+(a.val+k.val)%10=5 → a.val=12 ∧ k.val=1 := by
  decide +kernel

theorem head65_five (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hg : (a+k)/10=1)
    (hx : a%10+(a+k)%10=5) : a=12 ∧ k=1 :=
  head65_five_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hg hx

private theorem head64_twelve_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    a.val%10+(3+(a.val+k.val)/10)=12 →
    (a.val=9 ∧ k.val=0) ∨ a.val=18 := by
  decide +kernel

theorem head64_twelve (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hx : a%10+(3+(a+k)/10)=12) :
    (a=9 ∧ k=0) ∨ a=18 :=
  head64_twelve_checked ⟨a,by omega⟩ ⟨k,by omega⟩ hx

#print axioms head67_seven
#print axioms head66_thirteen
#print axioms head65_fourteen
#print axioms head65_five
#print axioms head64_twelve
end N228ClosingPrefix856TwelveEdges.Finite
```

#### `lean/P196/N228ClosingPrefix856TwelveEdges/Core.lean`

SHA256 `6b5aa9b6fa95cf24fa370e663a58387a11e7cc7781454847ec9bd641f0c93cea`.

```lean
import P196.N228ClosingPrefix856TenEdges.Core
import P196.N228ClosingPrefix856TwelveEdges.Scalars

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
```

#### `lean/P196/N228ClosingPrefix856TwelveEdges/First228.lean`

SHA256 `3687f17f615fc6e223dec6ae5e190a0aa955edbe702978b324a9dd82781536ed`.

```lean
import P196.N228ClosingPrefix856TwelveEdges.Core

namespace N228ClosingPrefix856TwelveEdges
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
set_option Elab.async false
set_option maxHeartbeats 2000000

private def incoming64IndexFacts (k : Fin 3) : Prop :=
  let s : Nat := (76*k.val+216)%228;
    (s<228) ∧
    (s+1<228) ∧
    (s+2<228) ∧
    (s+3<228) ∧
    (s+4<228) ∧
    (s+5<228) ∧
    (s+6<228) ∧
    (s+7<228) ∧
    (s+8<228) ∧
    (s+9<228) ∧
    (s+10<228) ∧
    (s+11<228) ∧
    (s%76=64) ∧
    ((s+1)%76=65) ∧
    ((s+2)%76=66) ∧
    ((s+3)%76=67) ∧
    ((s+4)%76=68) ∧
    ((s+5)%76=69) ∧
    ((s+6)%76=70) ∧
    ((s+7)%76=71) ∧
    ((s+8)%76=72) ∧
    ((s+9)%76=73) ∧
    ((s+10)%76=74) ∧
    ((s+11)%76=75) ∧
    (s+1+1=s+2) ∧
    (s+2+1=s+3) ∧
    (s+3+1=s+4) ∧
    (s+4+1=s+5) ∧
    (s+5+1=s+6) ∧
    (s+6+1=s+7) ∧
    (s+7+1=s+8) ∧
    (s+8+1=s+9) ∧
    (s+9+1=s+10) ∧
    (s+10+1=s+11) ∧
    (s+11+1=s+12) ∧
    ((s+12)%228=76*k.val) ∧
    ((76*k.val+216)%228=s) ∧
    ((76*k.val+217)%228=s+1) ∧
    ((76*k.val+218)%228=s+2)

private theorem incoming64IndexFacts_checked :
    ∀ k : Fin 3, incoming64IndexFacts k := by
  unfold incoming64IndexFacts
  decide +kernel

/-- Actual incoming phases64..75 at each independent lap root. The source
suffix carries remain those of the same physical words. -/
theorem first228_prefix856_phase64_65_66_sources (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::6::T) :
    ∃ A65 A66,
      Q ((76*k.val+217)%228)=12::A65 ∧ exitCarry A65.reverse 0=1 ∧
      Q ((76*k.val+218)%228)=5::A66 ∧
      ((∃ A64, Q ((76*k.val+216)%228)=9::A64 ∧ exitCarry A64.reverse 1=0) ∨
       ∃ A64, Q ((76*k.val+216)%228)=18::A64) := by
  let s : Nat := (76*k.val+216)%228
  have hindices : incoming64IndexFacts k := incoming64IndexFacts_checked k
  change
    (s<228) ∧
    (s+1<228) ∧
    (s+2<228) ∧
    (s+3<228) ∧
    (s+4<228) ∧
    (s+5<228) ∧
    (s+6<228) ∧
    (s+7<228) ∧
    (s+8<228) ∧
    (s+9<228) ∧
    (s+10<228) ∧
    (s+11<228) ∧
    (s%76=64) ∧
    ((s+1)%76=65) ∧
    ((s+2)%76=66) ∧
    ((s+3)%76=67) ∧
    ((s+4)%76=68) ∧
    ((s+5)%76=69) ∧
    ((s+6)%76=70) ∧
    ((s+7)%76=71) ∧
    ((s+8)%76=72) ∧
    ((s+9)%76=73) ∧
    ((s+10)%76=74) ∧
    ((s+11)%76=75) ∧
    (s+1+1=s+2) ∧
    (s+2+1=s+3) ∧
    (s+3+1=s+4) ∧
    (s+4+1=s+5) ∧
    (s+5+1=s+6) ∧
    (s+6+1=s+7) ∧
    (s+7+1=s+8) ∧
    (s+8+1=s+9) ∧
    (s+9+1=s+10) ∧
    (s+10+1=s+11) ∧
    (s+11+1=s+12) ∧
    ((s+12)%228=76*k.val) ∧
    ((76*k.val+216)%228=s) ∧
    ((76*k.val+217)%228=s+1) ∧
    ((76*k.val+218)%228=s+2)
    at hindices
  rcases hindices with ⟨hs,hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9,hs10,hs11,hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,hm9,hm10,hm11,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10,ha11,hz,hr0,hr1,hr2⟩
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have he4 := hl (s+4) hs4
  have he5 := hl (s+5) hs5
  have he6 := hl (s+6) hs6
  have he7 := hl (s+7) hs7
  have he8 := hl (s+8) hs8
  have he9 := hl (s+9) hs9
  have he10 := hl (s+10) hs10
  have he11 := hl (s+11) hs11
  have h64 : Accept closing64 (Q s) (Q (s+1)) := by
    simpa only [hm0,table64,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h65 : Accept closing65 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table65,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h66 : Accept f8 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table66,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h67 : Accept f1 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table67,Nat.mod_eq_of_lt hs3,ha3,Nat.mod_eq_of_lt hs4] using he3
  have h68 : Accept closing68 (Q (s+4)) (Q (s+5)) := by
    simpa only [hm4,table68,Nat.mod_eq_of_lt hs4,ha4,Nat.mod_eq_of_lt hs5] using he4
  have h69 : Accept f3 (Q (s+5)) (Q (s+6)) := by
    simpa only [hm5,table69,Nat.mod_eq_of_lt hs5,ha5,Nat.mod_eq_of_lt hs6] using he5
  have h70 : Accept closing70 (Q (s+6)) (Q (s+7)) := by
    simpa only [hm6,table70,Nat.mod_eq_of_lt hs6,ha6,Nat.mod_eq_of_lt hs7] using he6
  have h71 : Accept closing71 (Q (s+7)) (Q (s+8)) := by
    simpa only [hm7,table71,Nat.mod_eq_of_lt hs7,ha7,Nat.mod_eq_of_lt hs8] using he7
  have h72 : Accept closing72 (Q (s+8)) (Q (s+9)) := by
    simpa only [hm8,table72,Nat.mod_eq_of_lt hs8,ha8,Nat.mod_eq_of_lt hs9] using he8
  have h73 : Accept f1 (Q (s+9)) (Q (s+10)) := by
    simpa only [hm9,table73,Nat.mod_eq_of_lt hs9,ha9,Nat.mod_eq_of_lt hs10] using he9
  have h74 : Accept closingEven (Q (s+10)) (Q (s+11)) := by
    simpa only [hm10,table74,Nat.mod_eq_of_lt hs10,ha10,Nat.mod_eq_of_lt hs11] using he10
  have h75 : Accept closingOdd (Q (s+11)) (8::5::6::T) := by
    simpa only [hm11,table75,Nat.mod_eq_of_lt hs11,ha11,hz,hroot] using he11
  obtain ⟨A65,A66,hY,hk,hA,hX⟩ := literal_twelve_closing856_sources
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) (Q (s+5))
    (Q (s+6)) (Q (s+7)) (Q (s+8)) (Q (s+9)) (Q (s+10)) (Q (s+11)) T
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  refine ⟨A65,A66,?_,hk,?_,?_⟩
  · simpa only [hr1] using hY
  · simpa only [hr2] using hA
  · rcases hX with ⟨A64,hX,hcarry⟩|⟨A64,hX⟩
    · exact Or.inl ⟨A64,by simpa only [hr0] using hX,hcarry⟩
    · exact Or.inr ⟨A64,by simpa only [hr0] using hX⟩

#print axioms first228_prefix856_phase64_65_66_sources
end N228ClosingPrefix856TwelveEdges
```

#### `lean/registry.d/N228ClosingPrefix856TwelveEdges.json`

SHA256 `3f3ebe15e993afdbd8dfa96578518fdb74ab1f65f0b1c46c31aaf72d06a59686`.

```json
{
  "N228ClosingPrefix856TwelveEdges": {
    "id": "N228ClosingPrefix856TwelveEdges",
    "title": "Actual twelve-edge closing856 predecessor constraints",
    "scope": "For each actual First228 root856, the same twelve incoming edges64..75 force phase66 head5, phase65 head12 with its actual tail reverse carry0=1, and phase64 head9 with actual tail reverse carry1=0 or head18. Original roots independently0/76/152. Necessary predecessor condition only.",
    "roots": [
      "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "P196.N228ClosingPrefix856TwelveEdges.Core",
      "P196.N228ClosingPrefix856TwelveEdges.First228"
    ],
    "modules": [
      "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "P196.N228ClosingPrefix856TwelveEdges.Core",
      "P196.N228ClosingPrefix856TwelveEdges.First228"
    ],
    "endpoints": [
      "N228ClosingPrefix856TwelveEdges.Finite.head67_seven",
      "N228ClosingPrefix856TwelveEdges.Finite.head66_thirteen",
      "N228ClosingPrefix856TwelveEdges.Finite.head65_fourteen",
      "N228ClosingPrefix856TwelveEdges.Finite.head65_five",
      "N228ClosingPrefix856TwelveEdges.Finite.head64_twelve",
      "N228ClosingPrefix856TwelveEdges.phase67_head7_preimage",
      "N228ClosingPrefix856TwelveEdges.phase66_head13_preimage",
      "N228ClosingPrefix856TwelveEdges.phase65_head14_preimage",
      "N228ClosingPrefix856TwelveEdges.phase64_head_bound",
      "N228ClosingPrefix856TwelveEdges.phase65_head5_preimage",
      "N228ClosingPrefix856TwelveEdges.phase64_head12_preimage",
      "N228ClosingPrefix856TwelveEdges.literal_twelve_closing856_sources",
      "N228ClosingPrefix856TwelveEdges.first228_prefix856_phase64_65_66_sources"
    ],
    "endpoint_modules": {
      "N228ClosingPrefix856TwelveEdges.Finite.head67_seven": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head66_thirteen": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head65_fourteen": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head65_five": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head64_twelve": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.phase67_head7_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase66_head13_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase65_head14_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase64_head_bound": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase65_head5_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase64_head12_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.literal_twelve_closing856_sources": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.first228_prefix856_phase64_65_66_sources": "P196.N228ClosingPrefix856TwelveEdges.First228"
    }
  }
}
```

### Frozen evidence manifest

```json
{
  "schema": "p196-frozen-necessary-predecessor-publication-v1",
  "status": "PASS_CHECKED_SOURCES_REMOTE_CANONICAL_AND_INDEPENDENT_ACTUAL_ARTIFACT_REVIEW",
  "project": "N228ClosingPrefix856TwelveEdges",
  "sources": [
    {
      "module": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "path": "lean/P196/N228ClosingPrefix856TwelveEdges/Scalars.lean",
      "git_blob": "6851b005884934ffde01ee5fe33cd9c1d48c751e",
      "sha256": "540b4d7d9e295f68615678393ff9878c77853635e2e6ae694a5efd3a9aeeda3c",
      "bytes": 2115,
      "imports": [
        "Lean.Elab.Tactic.Omega"
      ],
      "present_in_pinned_base": false,
      "origin": {
        "kind": "reviewed_new_source",
        "preparation": "eb835290280e3cf410a187872469f8b3245aa23c",
        "semantic_review": "85bd06367c4e64759a5b7a2064e6167f67ef3db9"
      }
    },
    {
      "module": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "path": "lean/P196/N228ClosingPrefix856TwelveEdges/Core.lean",
      "git_blob": "9488badfab00edb656b300aadcec6ed4b74aaac6",
      "sha256": "6b5aa9b6fa95cf24fa370e663a58387a11e7cc7781454847ec9bd641f0c93cea",
      "bytes": 9315,
      "imports": [
        "P196.N228ClosingPrefix856TenEdges.Core",
        "P196.N228ClosingPrefix856TwelveEdges.Scalars"
      ],
      "present_in_pinned_base": false,
      "origin": {
        "kind": "reviewed_new_source",
        "preparation": "eb835290280e3cf410a187872469f8b3245aa23c",
        "semantic_review": "85bd06367c4e64759a5b7a2064e6167f67ef3db9"
      }
    },
    {
      "module": "P196.N228ClosingPrefix856TwelveEdges.First228",
      "path": "lean/P196/N228ClosingPrefix856TwelveEdges/First228.lean",
      "git_blob": "3af90cfe4cb8a64c66411ac5433bcca522bd70c7",
      "sha256": "3687f17f615fc6e223dec6ae5e190a0aa955edbe702978b324a9dd82781536ed",
      "bytes": 5898,
      "imports": [
        "P196.N228ClosingPrefix856TwelveEdges.Core"
      ],
      "present_in_pinned_base": false,
      "origin": {
        "kind": "reviewed_one_byte_let_separator_repair",
        "previous_source_sha256": "118ab05cc603a7a6005a50fad105bb85d39f8325ed5bb3fc1fc4c00c5e3fdab8",
        "previous_origin": {
          "kind": "reviewed_proof_only_index_arithmetic_repair",
          "original_source_sha256": "e7aeeed334d53cdc77fd84efbc70a7ab6bfd669e3f16ec1aad75ee037fe9fc92",
          "preparation": "c6f90416851e9f50d5cafd8f660a68e127feb5a7",
          "explicit_unfold_delta": "24d0b79cd5bb2e285c0cf95f80b84647052567bb",
          "semantic_review": "86a02cb752b84c98cb1fe98ee6d26963e22f6d0e"
        },
        "preparation_git_blob": "e89018031959312907a926801846dd36f5211c25",
        "semantic_review_git_blob": "8cd98fc1e5d4f39dbecf827f09fb4bbac8492598"
      }
    }
  ],
  "registry": {
    "path": "lean/registry.d/N228ClosingPrefix856TwelveEdges.json",
    "project": "N228ClosingPrefix856TwelveEdges",
    "entry": {
      "id": "N228ClosingPrefix856TwelveEdges",
      "title": "Actual twelve-edge closing856 predecessor constraints",
      "scope": "For each actual First228 root856, the same twelve incoming edges64..75 force phase66 head5, phase65 head12 with its actual tail reverse carry0=1, and phase64 head9 with actual tail reverse carry1=0 or head18. Original roots independently0/76/152. Necessary predecessor condition only.",
      "roots": [
        "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "P196.N228ClosingPrefix856TwelveEdges.Core",
        "P196.N228ClosingPrefix856TwelveEdges.First228"
      ],
      "modules": [
        "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "P196.N228ClosingPrefix856TwelveEdges.Core",
        "P196.N228ClosingPrefix856TwelveEdges.First228"
      ],
      "endpoints": [
        "N228ClosingPrefix856TwelveEdges.Finite.head67_seven",
        "N228ClosingPrefix856TwelveEdges.Finite.head66_thirteen",
        "N228ClosingPrefix856TwelveEdges.Finite.head65_fourteen",
        "N228ClosingPrefix856TwelveEdges.Finite.head65_five",
        "N228ClosingPrefix856TwelveEdges.Finite.head64_twelve",
        "N228ClosingPrefix856TwelveEdges.phase67_head7_preimage",
        "N228ClosingPrefix856TwelveEdges.phase66_head13_preimage",
        "N228ClosingPrefix856TwelveEdges.phase65_head14_preimage",
        "N228ClosingPrefix856TwelveEdges.phase64_head_bound",
        "N228ClosingPrefix856TwelveEdges.phase65_head5_preimage",
        "N228ClosingPrefix856TwelveEdges.phase64_head12_preimage",
        "N228ClosingPrefix856TwelveEdges.literal_twelve_closing856_sources",
        "N228ClosingPrefix856TwelveEdges.first228_prefix856_phase64_65_66_sources"
      ],
      "endpoint_modules": {
        "N228ClosingPrefix856TwelveEdges.Finite.head67_seven": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "N228ClosingPrefix856TwelveEdges.Finite.head66_thirteen": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "N228ClosingPrefix856TwelveEdges.Finite.head65_fourteen": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "N228ClosingPrefix856TwelveEdges.Finite.head65_five": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "N228ClosingPrefix856TwelveEdges.Finite.head64_twelve": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
        "N228ClosingPrefix856TwelveEdges.phase67_head7_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.phase66_head13_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.phase65_head14_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.phase64_head_bound": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.phase65_head5_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.phase64_head12_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.literal_twelve_closing856_sources": "P196.N228ClosingPrefix856TwelveEdges.Core",
        "N228ClosingPrefix856TwelveEdges.first228_prefix856_phase64_65_66_sources": "P196.N228ClosingPrefix856TwelveEdges.First228"
      }
    },
    "sha256": "3f3ebe15e993afdbd8dfa96578518fdb74ab1f65f0b1c46c31aaf72d06a59686",
    "git_blob": "e67fcae958f0274cef67da22529d5c6e9a0b2f69",
    "bytes": 3189
  },
  "canonical": {
    "repository": "taco-jpg/p196-algorithm",
    "source_commit": "785ab108262541363e58e4515df9746785225fbf",
    "source_tree": "478d400e87267fff8e06da5fd65a7f095cfe8942",
    "direct_parent": "76793b83b0f440944067f12e04e84c9034cf64a6",
    "canonical_changed_base": "5dccf59e0faadf20e564013535f1786101a14eb6",
    "branch": "research/d64b-closing856-twelve-edges",
    "run_id": 51663947210,
    "job_id": 159699692994,
    "run_url": "https://github.com/taco-jpg/p196-algorithm/actions/runs/51663947210",
    "original_artifact": {
      "id": 17800126605,
      "bytes": 9052357,
      "sha256": "906ca0caf13ae986ac718ec26eb868b04c8296a7866700792c5368c48673ff06",
      "members": 45,
      "physical_copy_retained": true
    },
    "source_closure_manifest": {
      "git_blob": "66f6c67c4433f0079db97c870979f52a9ed7f728",
      "sha256": "ac672c12df2f84f78c54912e71c596babac070589bc2a03dd37b9948c3f2cc80",
      "closure_sources": 89,
      "baseline_sources": 86
    },
    "source_bound_receipt": {
      "git_blob": "52ad6421461fd2a119a41a0a4b8d1cec69041c9a",
      "sha256": "708e09998954a52b6a833d6c11ae86bda492072ac11f9842ead061ec54908028"
    },
    "canonical_report": {
      "git_blob": "78dbffc2678861c84b6e53f5a4df97da2ff778fa",
      "sha256": "92143e17d97e98b432556ddc3c6364f133c989293d162af67d417b2275f5221d"
    },
    "build_selected": 3,
    "fresh_official_replays": 3,
    "accepted_unchanged": 0,
    "endpoint_audits": 13,
    "toolchain": "leanprover/lean4:v4.19.0",
    "allowed_axioms": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ],
    "endpoint_modules": {
      "N228ClosingPrefix856TwelveEdges.Finite.head64_twelve": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head65_five": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head65_fourteen": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head66_thirteen": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.Finite.head67_seven": "P196.N228ClosingPrefix856TwelveEdges.Scalars",
      "N228ClosingPrefix856TwelveEdges.first228_prefix856_phase64_65_66_sources": "P196.N228ClosingPrefix856TwelveEdges.First228",
      "N228ClosingPrefix856TwelveEdges.literal_twelve_closing856_sources": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase64_head12_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase64_head_bound": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase65_head14_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase65_head5_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase66_head13_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core",
      "N228ClosingPrefix856TwelveEdges.phase67_head7_preimage": "P196.N228ClosingPrefix856TwelveEdges.Core"
    }
  },
  "artifact_intake": {
    "execution_kind": "local_python_artifact_validation",
    "actual_execution_count": 1,
    "gate": {
      "path": "/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/entry_closing856_twelve_edges_completed/canonical_gate.json",
      "sha256": "c11519c0e8496626affe9314d7ec88e87899ab6a6b6c49b22f4e78754961b1d6"
    },
    "execution": {
      "path": "/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/entry_closing856_twelve_edges_completed/validation_execution.json",
      "sha256": "aad80e257627e965744b36064ddd32d93f9febf37717cb485f7bc738cb311972"
    },
    "validator": {
      "bytes": 11967,
      "path": "/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/entry_closing856_twelve_edges_completed/payload/research/checkpoints/d64b-closing856-twelve-edges-artifact-validation/validate_artifact.py",
      "sha256": "725ad24ee6312f6b1b884dbe36554884bee12184c15296b07e6d6080af47484e"
    },
    "launcher": {
      "bytes": 3900,
      "path": "/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/entry_closing856_twelve_edges_completed/run_local_validation_once.py",
      "sha256": "d5e94ed4f077d33c7c8c7b7a6c12e7c14b29a975de57f5b84cd959cf597ec0a0"
    },
    "actual_returncode": 0,
    "elapsed_seconds": 1.1790994699999828,
    "no_separate_remote_validation_run": true
  },
  "reviews": {
    "source": {
      "git_blob": "85bd06367c4e64759a5b7a2064e6167f67ef3db9",
      "sha256": "a8f4e0e1ed142916ba5da8c1f85688d5fa6dfefd53072546d425369ec6662352"
    },
    "source_repairs": [
      {
        "path": "attempt02/source_review.json",
        "git_blob": "86a02cb752b84c98cb1fe98ee6d26963e22f6d0e",
        "sha256": "b3421e2a62c15401f9a4bc5ddefebe9b62a6333268872a18ebee22775ca63a42",
        "scope": "The same39 finite root-index facts use a private kernel lemma. Public words, guards and transport remain unchanged."
      },
      {
        "git_blob": "8cd98fc1e5d4f39dbecf827f09fb4bbac8492598",
        "sha256": "d434294b315b102561d5af90339f9e2949c444d2e3a8057ec5a30e91489a4c9a",
        "scope": "One let-separator semicolon. All propositions and public transports unchanged."
      }
    ],
    "canonical_controls": {
      "git_blob": "5312bb20c8204140dce46c1ff7c71d61826826ef",
      "sha256": "791c37a3d7677894a859b454e5dfb224994720c8c00a6c8b936ff0aef3221757"
    },
    "intake_controls": {
      "path": "/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/entry_closing856_twelve_edges_completed/independent_intake_controls_review.json",
      "sha256": "3484168f66df9de15a2bbf10b1bbbbddd585e550950e52a192c78b0f1087d215",
      "git_upload_status": "PENDING_SHARED_GITHUB_RATE_LIMIT"
    },
    "actual_artifact": {
      "path": "/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/entry_closing856_twelve_edges_completed/independent_actual_review.json",
      "sha256": "85fef3c7ca2b6f4b5585135d277e257e6ed6ed37e22d3919b0c74e4bdde15765",
      "direct_original_zip_inspected": true,
      "git_upload_status": "PENDING_SHARED_GITHUB_RATE_LIMIT"
    }
  },
  "prepared_sources": {
    "git_blob": "eb835290280e3cf410a187872469f8b3245aa23c",
    "sha256": "7a30bad5184ee0add29f4173dc7c06b55358786d7de676df066ca7623ed00d6b"
  },
  "scope": "For each actual First228 root856, the same twelve incoming edges64..75 force phase66 head5, phase65 head12 with its actual tail reverse carry0=1, and phase64 head9 with actual tail reverse carry1=0 or head18. Original roots independently0/76/152. Necessary predecessor condition only.",
  "qualification": [
    "This is a necessary predecessor constraint. It does not exclude root856, establish a First228 witness, or resolve P196.",
    "The same twelve actual incoming edges64..75 and all intermediate words are retained independently at roots0,76,152. No width, mass or equal-root premise is added.",
    "The original artifact contains three raw selected source bodies;86 baseline source bodies were independently checked against the exact local payload and canonical source identities.",
    "Canonical Lean4.19 compilation and three fresh official checker replays are remote. One local Python ZIP validation and an independent direct ZIP review were completed; no local Lean replay or additional remote validation workflow is claimed.",
    "Remote object identities are bound by receipts, trace hashes and replay keys. Object bytes are not present in this artifact.",
    "The canonical collector permits fresh-plus-accepted accounting. This completed run and intake verify exactly3 fresh and0 accepted unchanged.",
    "Failed attempts remain historical evidence only. Compiler recovery output from those attempts is not accepted proof evidence.",
    "GitHub delivery metadata was fetched and hash-bound before the shared API rate limit. Independent review inspected the actual physical ZIP and retained delivery; no post-limit metadata refresh is claimed.",
    "At freeze, the final gate and independent local reviews are complete. New Git uploads and issue publication are pending API availability; a later publication receipt is required separately."
  ],
  "original_queries": 0,
  "old_finite_probe_reruns": 0,
  "local_Lean_launches": 0,
  "main_branch_integration_claimed": false,
  "P196_status": "UNRESOLVED",
  "publication_receipt_required_separately": true
}
```
