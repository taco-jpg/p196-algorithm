## Lean-checked original-Q phase45 prefix exclusion

The full five-edge theorem now compiles in Lean4.19.0:

```lean
theorem N228ClosingPrefix85.first228_phase45_no_prefix843910
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+197)%228)=8::4::3::9::10::T) : False
```

This is an original-Q theorem with arbitrary finite tails. It uses the actual phases40–44 of the same Q, actual boundary equations and each remaining tail's own carry. It does not assume equal laps, a finite width bound, or the later conditional c14 prefixes. The five-edge chain forces the already checked phase42 prefix10,9,1 and then applies its contradiction.

The full source also contains the original-Q phase42 exclusion. These two proofs are in one module; the diagnostic standalone Phase42No1091 module must not also be imported into this environment. The copied scalar namespace was renamed to C14EarlierShifted40To44 so the new module has no six-name collision with frozen Source72. That edit changed exactly three identifier sites and no equations, theorem types or proof bodies.

### Observed verification

- Module: `P196.N228ClosingPrefix85.Phase45No843910`.
- Source: Git blob `fec0685d50d96568c3bc6ea6478145d76c7463a6`, SHA256 `f7cd6e8bad4ba59a8d33b9e2eb8cacdeac4e69601ef5bbeb3dcb6402c801c1aa`, 57214 bytes.
- Sole fresh compiler invocation: exit0,17.633556636 seconds; no timeout or compiler error.
- Seventy-three accepted dependency objects were copied by exact hash into the same build root. No dependency was rebuilt.
- All22 endpoint audits passed and use only propext, Classical.choice and Quot.sound. No sorry, admit, custom axiom or native_decide is used.
- Independent full source/API review: `13c442bfbd14b68ce887e2edc733bf3e260cfd08` (698 checks). Exact namespace continuation: `b8d18d3379a85fc68e2b4491f97de1abeb8d44ec` (107 additional checks).
- Plan: `8599a53f6a852c05fd53f262f968ee109487c7f7`; driver: `384c4ae5b4193cca54ff4f04c197c1a36a7515b3`; one-attempt intent: `8500906679ed04eaa0c3c1eaa6dd634b5d5388ad`.
- Complete result and all cache/source identities: `9dbfc5a6efaca4e57643118e5ea64d7795a3f478`.
- Raw leaf result: `db3041b01f3b7996abe3a556d2d140494ca6cdc4`.
- Audit record: `46b339b01daa602087e24067b2611a408bd6d88b`.
- Exact compiler log: `0aeb4ac862e242d8ba32670a1bd9e53fde26c397`.

This is a successful local whole-module check, not a claim that a canonical artifact intake has completed. P196 and unrestricted First228 remain unresolved. This theorem rules out one prefix in every accepted First228 cycle; it does not rule out every cycle.

### Exact complete checked source

```lean
import P196.N76LiteralBridge.PeriodicAdapter
import P196.N152CarrySeparation.RenewalPrefixBarrier
import Std

namespace N228ClosingPrefix85.C14Earlier40And41
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem carry_bound (a k : Nat) (ha : a≤18) (hk : k≤1) :
    (a+k)/10≤1 := by omega

private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by omega

private theorem positive_second_impossible (x y : Nat)
    (hy : 0<y) (h : x+y=0) : False := by omega

private theorem aligned_head10 (a k : Nat) (ha : a≤18) (hk : k≤1)
    (h0 : (a+k)/10=1)
    (h1 : (a+1)%10+(a+k)%10=10) :
    a=14 ∧ k=1 := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (a.val+k.val)/10=1 →
      (a.val+1)%10+(a.val+k.val)%10=10 →
      a.val=14 ∧ k.val=1 := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem aligned_head9 (a k : Nat) (ha : a≤18) (hk : k≤1)
    (h0 : (a+k)/10=1)
    (h1 : (a+1)%10+(a+k)%10=9) :
    a=14 ∧ k=0 := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (a.val+k.val)/10=1 →
      (a.val+1)%10+(a.val+k.val)%10=9 →
      a.val=14 ∧ k.val=0 := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem aligned_tail1 (a k : Nat) (ha : a≤18) (hk : k≤1)
    (h0 : (a+k)/10=0)
    (h1 : (a+1)%10+(a+k)%10=1) :
    a=0 ∧ k=0 := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (a.val+k.val)/10=0 →
      (a.val+1)%10+(a.val+k.val)%10=1 →
      a.val=0 ∧ k.val=0 := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem shifted_head14 (a k : Nat) (ha : a≤18) (hk : k≤1)
    (h0 : (a+1)%10+7+(a+k)/10=14) :
    a=6 ∨ a=15 := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+7+(a.val+k.val)/10=14 →
      a.val=6 ∨ a.val=15 := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩ h0

private theorem shifted_second14 (a k : Nat) (ha : a≤18) (hk : k≤1)
 :
    (a%10+(6+(a+k)/10)%10=14 → a=8 ∨ a=17) ∧
      ((a+1)%10+(15+(a+k)/10)%10=14 → a=8 ∨ a=17) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (a.val%10+(6+(a.val+k.val)/10)%10=14 → a.val=8 ∨ a.val=17) ∧
      ((a.val+1)%10+(15+(a.val+k.val)/10)%10=14 → a.val=8 ∨ a.val=17) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

/-- Phase41 aligned prefix10,9,1 forces source14,14,0 and the actual suffix carry0. -/
theorem phase41_prefix1091_source
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=10)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=9)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=1) :
    a=14 ∧ b=14 ∧ c=0 ∧ k=0 := by
  have kc : (c+k)/10≤1 := carry_bound c k hc hk
  have kb : (b+(c+k)/10)/10≤1 := carry_bound b ((c+k)/10) hb kc
  obtain ⟨rfl,qb1⟩ := aligned_head10 a ((b+(c+k)/10)/10) ha kb hq h0
  have h1' : (b+1)%10+(b+(c+k)/10)%10=9 := by simpa using h1
  obtain ⟨rfl,qc0⟩ := aligned_head9 b ((c+k)/10) hb kc qb1 h1'
  have h2' : (c+1)%10+(c+k)%10=1 := by simpa using h2
  obtain ⟨rfl,rfl⟩ := aligned_tail1 c k hc hk qc0 h2'
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Phase40 shifted output14,14,0 is impossible. -/
theorem phase40_no_prefix14140
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+7+(a+(b+(c+k)/10)/10)/10=14)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=14)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=0) : False := by
  have kc : (c+k)/10≤1 := carry_bound c k hc hk
  have kb : (b+(c+k)/10)/10≤1 := carry_bound b ((c+k)/10) hb kc
  have aa := shifted_head14 a ((b+(c+k)/10)/10) ha kb h0
  have bb : b=8 ∨ b=17 := by
    rcases aa with rfl|rfl
    · apply (shifted_second14 b ((c+k)/10) hb kc).1
      simpa using h1
    · apply (shifted_second14 b ((c+k)/10) hb kc).2
      simpa using h1
  have qcases := carry_cases ((c+k)/10) kc
  have pos : 0<(b+(c+k)/10)%10 := by
    rcases bb with rfl|rfl <;> rcases qcases with q|q
    all_goals simp [q]
  exact positive_second_impossible _ _ pos h2

/-- Two consecutive scalar prefix equations cannot end with10,9,1.
Each suffix carry belongs to its own full source word. -/
theorem phases40_41_no_target1091_scalar
    (A B C K a b c k : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hK : K≤1)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (s0 : (A+1)%10+7+(A+(B+(C+K)/10)/10)/10=a)
    (s1 : (B+(A+1)/10)%10+(A+(B+(C+K)/10)/10)%10=b)
    (s2 : (C+(B+(A+1)/10)/10)%10+(B+(C+K)/10)%10=c)
    (hq : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=10)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=9)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=1) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ :=
    phase41_prefix1091_source a b c k ha hb hc hk hq h0 h1 h2
  exact phase40_no_prefix14140 A B C K hA hB hC hK s0 s1 s2

#print axioms phase41_prefix1091_source
#print axioms phase40_no_prefix14140
#print axioms phases40_41_no_target1091_scalar
#check "D64B_C14_EARLIER40_41_SCALAR01_COMPLETE"
end N228ClosingPrefix85.C14Earlier40And41

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing40For1091 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[2]⟩
def closing41For1091 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩

private theorem table40For1091 : tableFrame 40=closing40For1091 := rfl
private theorem table41For1091 : tableFrame 41=closing41For1091 := rfl

private theorem prefix40_three_cells_1091 (A T : List Nat) (x y : Nat)
    (h40 : Accept closing40For1091 A (14::x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(7+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10)=14 ∧
      (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10=x ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=y := by
  have hn := accepted_length closing40For1091 A (14::x::y::T) (by decide) h40
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h40.1 a (by simp)
  have hb : b≤18 := h40.1 b (by simp)
  have hc : c≤18 := h40.1 c (by simp)
  have bF : bounded F := fun z hz => h40.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing40For1091 [a,b,c] F
  have hw := h40.2.2.1
  change frameWindow closing40For1091 ([a,b,c]++F)=[]++(14::x::y::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing40For1091 [a,b,c] (exitCarry F.reverse 1)=[14,x,y] := by
    simpa [closing40For1091] using hp.symm
  have hp1 :
      [(a+1)%10+(7+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10]=[14,x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing40For1091,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩


/-- The complete phase41 acceptance forces its source prefix and the actual
reverse carry of the remaining arbitrary finite word. -/
theorem phase41_prefix1091_full_source
    (U T : List Nat) (h41 : Accept closing41For1091 U (10::9::1::T)) :
    ∃ F, bounded F ∧ U=14::14::0::F ∧ exitCarry F.reverse 0=0 := by
  have hn := accepted_length closing41For1091 U (10::9::1::T) (by decide) h41
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, U=a::b::c::F := by
    cases U with
    | nil => simp at hn
    | cons a U =>
      cases U with
      | nil => simp at hn
      | cons b U =>
        cases U with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h41.1 a (by simp)
  have hb : b≤18 := h41.1 b (by simp)
  have hc : c≤18 := h41.1 c (by simp)
  have bF : bounded F := fun z hz => h41.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have he : exitCarry (a::b::c::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => h41.1 z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := by
    have hg := h41.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing41For1091 [a,b,c] F
  have hw := h41.2.2.1
  change frameWindow closing41For1091 ([a,b,c]++F)=[]++(10::9::1::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing41For1091 [a,b,c] (exitCarry F.reverse 0)=[10,9,1] := by
    simpa [closing41For1091] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[10,9,1] := by
    simpa [prefixFrame,closing41For1091,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  obtain ⟨ha14,hb14,hc0,hk0⟩ := C14Earlier40And41.phase41_prefix1091_source
    a b c (exitCarry F.reverse 0) ha hb hc hk hq hp1.1 hp1.2.1 hp1.2.2.1
  refine ⟨F,bF,?_,hk0⟩
  simp only [ha14,hb14,hc0]

/-- Two full adjacent edges exclude this prefix, retaining both actual borders
and independent carries of their arbitrary finite source tails. -/
theorem phases40_41_no_prefix1091
    (A B T : List Nat)
    (h40 : Accept closing40For1091 A B)
    (h41 : Accept closing41For1091 B (10::9::1::T)) : False := by
  obtain ⟨F,bF,hB,hcarry⟩ := phase41_prefix1091_full_source B T h41
  rw [hB] at h40
  obtain ⟨a,b,c,G,hA,bG,ha,hb,hc,hk,h0,h1,h2⟩ :=
    prefix40_three_cells_1091 A F 14 0 h40
  apply C14Earlier40And41.phase40_no_prefix14140
    a b c (exitCarry G.reverse 1) ha hb hc hk
  · simpa only [Nat.add_assoc] using h0
  · exact h1
  · exact h2

/-- The exclusion holds on every independently indexed original lap.
It assumes no fixed width, repeated lap, or later c14 branch hypothesis. -/
theorem first228_phase42_no_prefix1091
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+194)%228)=10::9::1::T) : False := by
  let s : Nat := (76*k.val+192)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=40 := by dsimp [s]; omega
  have hm1 : (s+1)%76=41 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr : (76*k.val+194)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h40 : Accept closing40For1091 (Q s) (Q (s+1)) := by
    simpa only [hm0,table40For1091,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have h41 : Accept closing41For1091 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table41For1091,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht' : Q (s+2)=10::9::1::T := by simpa only [hr] using ht
  rw [ht'] at h41
  exact phases40_41_no_prefix1091 (Q s) (Q (s+1)) T h40 h41

#print axioms phase41_prefix1091_full_source
#print axioms phases40_41_no_prefix1091
#print axioms first228_phase42_no_prefix1091
#check "D64B_FIRST228_PHASE42_NO1091_01_COMPLETE"
end N228ClosingPrefix85

namespace N228ClosingPrefix85.C14EarlierShifted40To44
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem head88 (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+k)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=8) :
    (a=3 ∨ a=12) ∧ (b=5 ∨ b=14) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+4+(a.val+(b.val+k.val)/10)/10=8 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=8 →
      (a.val=3 ∨ a.val=12) ∧ (b.val=5 ∨ b.val=14) := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem third_small (c k : Nat) (hc : c≤18) (hk : k≤1)
    (h : c%10+(5+(c+k)/10)%10=13) : c=8 ∨ c=17 := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      c.val%10+(5+(c.val+k.val)/10)%10=13 →
      c.val=8 ∨ c.val=17 := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩ h

private theorem third_large (c k : Nat) (hc : c≤18) (hk : k≤1)
    (h : (c+1)%10+(14+(c+k)/10)%10=13) : c=8 ∨ c=17 := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      (c.val+1)%10+(14+(c.val+k.val)/10)%10=13 →
      c.val=8 ∨ c.val=17 := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩ h

/-- The first three actual shifted outputs8,8,13 constrain
the same three source cells, leaving the actual suffix carry free. -/
theorem phase44_prefix8813_source_heads
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+k)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=13) :
    (a=3 ∨ a=12) ∧ (b=5 ∨ b=14) ∧ (c=8 ∨ c=17) := by
  have kk : (c+k)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head88 a b ((c+k)/10) ha hb kk h0 h1
  refine ⟨aa,bb,?_⟩
  rcases bb with rfl|rfl
  · apply third_small c k hc hk
    rcases aa with rfl|rfl
    all_goals simpa using h2
  · apply third_large c k hc hk
    rcases aa with rfl|rfl
    all_goals simpa using h2

/-- After shifted outputs8,8,13,18, the next output is at most9.
If that output is9, the following output is also at most9.
Both inequalities use the same intermediate carry exits. -/
theorem phase44_prefix881318_next_bounds
    (a b c d e f k j z : Nat)
    (ha : a=3 ∨ a=12) (hb : b=5 ∨ b=14) (hc : c=8 ∨ c=17)
    (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h3 :
      (d+(c+(b+(a+1)/10)/10)/10)%10+
        (c+(d+(e+(f+k)/10)/10)/10)%10=18)
    (h4 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+(f+k)/10)/10)%10=j)
    (h5 :
      (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+
        (e+(f+k)/10)%10=z) :
    j≤9 ∧ (j=9 → z≤9) := by
  have rf : (f+k)/10≤1 := by omega
  have re : (e+(f+k)/10)/10≤1 := by omega
  have rd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  rcases hc with rfl|rfl
  · have h3' : d%10+(8+(d+(e+(f+k)/10)/10)/10)%10=18 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa using h3
    have rdCases : (d+(e+(f+k)/10)/10)/10=0 ∨
        (d+(e+(f+k)/10)/10)/10=1 := by omega
    have hsum : d%10+8+(d+(e+(f+k)/10)/10)/10=18 := by
      rcases rdCases with hh|hh
      all_goals simpa [hh,Nat.add_assoc] using h3'
    have dm : d%10<10 := Nat.mod_lt _ (by decide)
    have rd1 : (d+(e+(f+k)/10)/10)/10=1 := by omega
    have d9 : d=9 := by
      have dec := Nat.mod_add_div d 10
      have q : d/10=0 ∨ d/10=1 := by omega
      rcases q with q|q
      all_goals rw [q] at dec
      all_goals omega
    subst d
    have re1 : (e+(f+k)/10)/10=1 := by omega
    have h4' : e%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa [re1] using h4
    have em : e%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro hj9
    have e9 : e=9 := by
      have dec := Nat.mod_add_div e 10
      have q : e/10=0 ∨ e/10=1 := by omega
      rcases q with q|q
      all_goals rw [q] at dec
      all_goals omega
    subst e
    have rf1 : (f+k)/10=1 := by omega
    have h5' : f%10=z := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa [rf1] using h5
    have fm : f%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have h3' : (d+1)%10+(17+(d+(e+(f+k)/10)/10)/10)%10=18 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa using h3
    have dm : (d+1)%10<10 := Nat.mod_lt _ (by decide)
    have rdCases : (d+(e+(f+k)/10)/10)/10=0 ∨
        (d+(e+(f+k)/10)/10)/10=1 := by omega
    rcases rdCases with hh|hh
    all_goals simp only [hh] at h3'
    all_goals omega

#print axioms phase44_prefix8813_source_heads
#print axioms phase44_prefix881318_next_bounds
#check "D64B_C14_EARLIER_SHIFTED01_COMPLETE"

private theorem head84 (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+k)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=4) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+4+(a.val+(b.val+k.val)/10)/10=8 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=4 →
      (a.val=3 ∨ a.val=12) ∧ (b.val=1 ∨ b.val=10) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem third84_cases (c k : Nat) (hc : c≤18) (hk : k≤1) :
    let q := (c+k)/10
    (c%10+(1+q)%10=8 → c=7 ∨ c=16) ∧
    ((c+1)%10+(10+q)%10=8 → c=7 ∨ c=16) ∧
    (c%10+(1+q)%10=3 → c=2 ∨ c=11) ∧
    ((c+1)%10+(10+q)%10=3 → c=2 ∨ c=11) := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      let q := (c.val+k.val)/10
      (c.val%10+(1+q)%10=8 → c.val=7 ∨ c.val=16) ∧
      ((c.val+1)%10+(10+q)%10=8 → c.val=7 ∨ c.val=16) ∧
      (c.val%10+(1+q)%10=3 → c.val=2 ∨ c.val=11) ∧
      ((c.val+1)%10+(10+q)%10=3 → c.val=2 ∨ c.val=11) := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩

private theorem follow9_cases (d k : Nat) (hd : d≤18) (hk : k≤1) :
    (d%10+(7+(d+k)/10)%10=9 → d=2 ∨ d=11) ∧
    ((d+1)%10+(16+(d+k)/10)%10=9 → d=2 ∨ d=11) := by
  have hf : ∀ d : Fin 19, ∀ k : Fin 2,
      (d.val%10+(7+(d.val+k.val)/10)%10=9 → d.val=2 ∨ d.val=11) ∧
      ((d.val+1)%10+(16+(d.val+k.val)/10)%10=9 → d.val=2 ∨ d.val=11) := by decide +kernel
  exact hf ⟨d,by omega⟩ ⟨k,by omega⟩

private theorem follow4_cases (e k : Nat) (he : e≤18) (hk : k≤1) :
    (e%10+(2+(e+k)/10)%10=4 → e=2 ∨ e=11) ∧
    ((e+1)%10+(11+(e+k)/10)%10=4 → e=2 ∨ e=11) := by
  have hf : ∀ e : Fin 19, ∀ k : Fin 2,
      (e.val%10+(2+(e.val+k.val)/10)%10=4 → e.val=2 ∨ e.val=11) ∧
      ((e.val+1)%10+(11+(e.val+k.val)/10)%10=4 → e.val=2 ∨ e.val=11) := by decide +kernel
  exact hf ⟨e,by omega⟩ ⟨k,by omega⟩

/-- Exact source heads for the competing shifted prefix8,4,8,9. -/
theorem phase44_prefix8489_source_heads
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+(d+k)/10)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=8)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=9) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧
      (c=7 ∨ c=16) ∧ (d=2 ∨ d=11) := by
  have kd : (d+k)/10≤1 := by omega
  have kc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head84 a b ((c+(d+k)/10)/10) ha hb kc h0 h1
  have cc : c=7 ∨ c=16 := by
    rcases bb with rfl|rfl
    · apply (third84_cases c ((d+k)/10) hc kd).1
      rcases aa with rfl|rfl
      all_goals simpa using h2
    · apply (third84_cases c ((d+k)/10) hc kd).2.1
      rcases aa with rfl|rfl
      all_goals simpa using h2
  refine ⟨aa,bb,cc,?_⟩
  rcases cc with rfl|rfl
  · apply (follow9_cases d k hd hk).1
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
    all_goals simpa using h3
  · apply (follow9_cases d k hd hk).2
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
    all_goals simpa using h3

/-- After shifted prefix8,4,8,9 the next output is positive.
When it is4, the following output is at most12. -/
theorem phase44_prefix8489_next_bounds
    (a b c d e f k j z : Nat)
    (ha : a=3 ∨ a=12) (hb : b=1 ∨ b=10)
    (hc : c=7 ∨ c=16) (hd : d=2 ∨ d=11)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h4 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+(f+k)/10)/10)%10=j)
    (h5 :
      (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+
        (e+(f+k)/10)%10=z) :
    1≤j ∧ (j=4 → z≤12) := by
  have rf : (f+k)/10≤1 := by omega
  have re : (e+(f+k)/10)/10≤1 := by omega
  have rfCases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have reCases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have z_of_e : (e=2 ∨ e=11) → z≤12 := by
    intro ee
    have hm : (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10<10 :=
      Nat.mod_lt _ (by decide)
    have hh : (e+(f+k)/10)%10≤3 := by
      rcases ee with rfl|rfl <;> rcases rfCases with h|h
      all_goals simp [h]
    omega
  rcases hd with rfl|rfl
  · have h4' : e%10+(2+(e+(f+k)/10)/10)%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      all_goals simpa using h4
    have hh : 1≤(2+(e+(f+k)/10)/10)%10 := by
      rcases reCases with h|h
      all_goals simp [h]
    refine ⟨by omega,?_⟩
    intro hj
    apply z_of_e
    apply (follow4_cases e ((f+k)/10) he rf).1
    simpa [hj] using h4'
  · have h4' : (e+1)%10+(11+(e+(f+k)/10)/10)%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      all_goals simpa using h4
    have hh : 1≤(11+(e+(f+k)/10)/10)%10 := by
      rcases reCases with h|h
      all_goals simp [h]
    refine ⟨by omega,?_⟩
    intro hj
    apply z_of_e
    apply (follow4_cases e ((f+k)/10) he rf).2
    simpa [hj] using h4'

/-- The other possible shifted prefix8,4,3 has third source2 or11. -/
theorem phase44_prefix843_source_heads
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+k)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=3) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧ (c=2 ∨ c=11) := by
  have kk : (c+k)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head84 a b ((c+k)/10) ha hb kk h0 h1
  refine ⟨aa,bb,?_⟩
  rcases bb with rfl|rfl
  · apply (third84_cases c k hc hk).2.2.1
    rcases aa with rfl|rfl
    all_goals simpa using h2
  · apply (third84_cases c k hc hk).2.2.2
    rcases aa with rfl|rfl
    all_goals simpa using h2

/-- Such a third source bounds the fourth output by12. -/
theorem phase44_prefix843_fourth_upper
    (a b c d k j : Nat)
    (hc : c=2 ∨ c=11) (hd : d≤18) (hk : k≤1)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=j) :
    j≤12 := by
  have q : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm : (d+(c+(b+(a+1)/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hh : (c+(d+k)/10)%10≤3 := by
    rcases hc with rfl|rfl <;> rcases q with h|h
    all_goals simp [h]
  omega

#print axioms phase44_prefix8489_source_heads
#print axioms phase44_prefix8489_next_bounds
#print axioms phase44_prefix843_source_heads
#print axioms phase44_prefix843_fourth_upper
#check "D64B_C14_EARLIER_SHIFTED02_COMPLETE"

end N228ClosingPrefix85.C14EarlierShifted40To44

namespace N228ClosingPrefix85.C14Earlier42And43
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! Earlier42/43 scalar consequences for the surviving conditional C14 route.
The complete previously checked EarlierShifted02 source is retained above.
Every carry below remains the nested quotient of the same source cells.
These implications remain source-only until this materially revised invocation completes.
The prior attempt has no captured Lean result; broad arithmetic contexts are now
replaced by scoped helpers, and the preceding source10,9,1 is additionally derived. -/

private theorem carry_bound (x k : Nat) (hx : x≤18) (hk : k≤1) :
    (x+k)/10≤1 := by omega

private theorem binary_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by omega

private theorem shifted_head_lower (r q a : Nat) (h : r+5+q=a) :
    5≤a := by omega

private theorem small_successor_output (c q t : Nat)
    (hz : (c+q)/10=0) (h : (c+1)%10+9=t) (ht : 10≤t) :
    c+10=t := by
  have hs : c+q<10 := Nat.lt_of_div_eq_zero (by decide) hz
  have dec := Nat.mod_add_div (c+1) 10
  omega

private theorem sum_digit_bound (x y z b : Nat)
    (hx : x<10) (hy : y≤b) (h : x+y=z) : z≤9+b := by omega

private theorem small_target_contradiction (x y z : Nat)
    (hy : 7≤y) (h : x+y=z) (hz : z=1 ∨ z=5) : False := by omega

private theorem align_head (a k : Nat) (ha : a≤18) (hk : k≤1)
    : (5≤a → (a+k)/10=0 → (a%10+(a+k)%10=3 ∨ a%10+(a+k)%10=12) → a=6 ∧ k=0) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (5≤a.val → (a.val+k.val)/10=0 → (a.val%10+(a.val+k.val)%10=3 ∨ a.val%10+(a.val+k.val)%10=12) → a.val=6 ∧ k.val=0) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align00_1_10 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=0 → (a%10+(a+k)%10=1 ∨ a%10+(a+k)%10=10) → (a=0 ∧ k=1) ∨ (a=5 ∧ k=0)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=0 → (a.val%10+(a.val+k.val)%10=1 ∨ a.val%10+(a.val+k.val)%10=10) → (a.val=0 ∧ k.val=1) ∨ (a.val=5 ∧ k.val=0)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align01_2_11 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=1 → (a%10+(a+k)%10=2 ∨ a%10+(a+k)%10=11) → (a=11 ∧ k=0) ∨ (a=15 ∧ k=1)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=1 → (a.val%10+(a.val+k.val)%10=2 ∨ a.val%10+(a.val+k.val)%10=11) → (a.val=11 ∧ k.val=0) ∨ (a.val=15 ∧ k.val=1)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align00_2_11 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=0 → (a%10+(a+k)%10=2 ∨ a%10+(a+k)%10=11) → (a=1 ∧ k=0) ∨ (a=5 ∧ k=1)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=0 → (a.val%10+(a.val+k.val)%10=2 ∨ a.val%10+(a.val+k.val)%10=11) → (a.val=1 ∧ k.val=0) ∨ (a.val=5 ∧ k.val=1)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align10_7_16 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=0 → ((a+1)%10+(a+k)%10=7 ∨ (a+1)%10+(a+k)%10=16) → (a=3 ∧ k=0) ∨ (a=7 ∧ k=1)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=0 → ((a.val+1)%10+(a.val+k.val)%10=7 ∨ (a.val+1)%10+(a.val+k.val)%10=16) → (a.val=3 ∧ k.val=0) ∨ (a.val=7 ∧ k.val=1)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align11_7_16 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=1 → ((a+1)%10+(a+k)%10=7 ∨ (a+1)%10+(a+k)%10=16) → (a=13 ∧ k=0) ∨ (a=17 ∧ k=1)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=1 → ((a.val+1)%10+(a.val+k.val)%10=7 ∨ (a.val+1)%10+(a.val+k.val)%10=16) → (a.val=13 ∧ k.val=0) ∨ (a.val=17 ∧ k.val=1)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align00_7_16 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=0 → (a%10+(a+k)%10=7 ∨ a%10+(a+k)%10=16) → a=3 ∨ a=8) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=0 → (a.val%10+(a.val+k.val)%10=7 ∨ a.val%10+(a.val+k.val)%10=16) → a.val=3 ∨ a.val=8) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align01_7_16 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=1 → (a%10+(a+k)%10=7 ∨ a%10+(a+k)%10=16) → a=13 ∨ a=18) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=1 → (a.val%10+(a.val+k.val)%10=7 ∨ a.val%10+(a.val+k.val)%10=16) → a.val=13 ∨ a.val=18) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align00_3_12 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=0 → (a%10+(a+k)%10=3 ∨ a%10+(a+k)%10=12) → a=1 ∨ a=6) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=0 → (a.val%10+(a.val+k.val)%10=3 ∨ a.val%10+(a.val+k.val)%10=12) → a.val=1 ∨ a.val=6) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align01_3_12 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=1 → (a%10+(a+k)%10=3 ∨ a%10+(a+k)%10=12) → a=11 ∨ a=16) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=1 → (a.val%10+(a.val+k.val)%10=3 ∨ a.val%10+(a.val+k.val)%10=12) → a.val=11 ∨ a.val=16) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align10_3_12 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=0 → ((a+1)%10+(a+k)%10=3 ∨ (a+1)%10+(a+k)%10=12) → a=1 ∨ a=5) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=0 → ((a.val+1)%10+(a.val+k.val)%10=3 ∨ (a.val+1)%10+(a.val+k.val)%10=12) → a.val=1 ∨ a.val=5) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem align11_3_12 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a+k)/10=1 → ((a+1)%10+(a+k)%10=3 ∨ (a+1)%10+(a+k)%10=12) → a=11 ∨ a=15) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=1 → ((a.val+1)%10+(a.val+k.val)%10=3 ∨ (a.val+1)%10+(a.val+k.val)%10=12) → a.val=11 ∨ a.val=15) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem shift2_9 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a%10+(2+(a+k)/10)%10=9 → a=7 ∨ a=16) ∧ ((a+1)%10+(11+(a+k)/10)%10=9 → a=7 ∨ a=16)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val%10+(2+(a.val+k.val)/10)%10=9 → a.val=7 ∨ a.val=16) ∧ ((a.val+1)%10+(11+(a.val+k.val)/10)%10=9 → a.val=7 ∨ a.val=16)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem shift7_10 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a%10+(7+(a+k)/10)%10=10 → a=3 ∨ a=12) ∧ ((a+1)%10+(16+(a+k)/10)%10=10 → a=3 ∨ a=12)) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val%10+(7+(a.val+k.val)/10)%10=10 → a.val=3 ∨ a.val=12) ∧ ((a.val+1)%10+(16+(a.val+k.val)/10)%10=10 → a.val=3 ∨ a.val=12)) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem shift4_1_5 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : ((a%10+(4+(a+k)/10)%10=1 ∨ a%10+(4+(a+k)/10)%10=5) → a=1 ∨ a=10) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val%10+(4+(a.val+k.val)/10)%10=1 ∨ a.val%10+(4+(a.val+k.val)/10)%10=5) → a.val=1 ∨ a.val=10) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem shift13_1_5 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : (((a+1)%10+(13+(a+k)/10)%10=1 ∨ (a+1)%10+(13+(a+k)/10)%10=5) → a=1 ∨ a=10) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (((a.val+1)%10+(13+(a.val+k.val)/10)%10=1 ∨ (a.val+1)%10+(13+(a.val+k.val)/10)%10=5) → a.val=1 ∨ a.val=10) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

private theorem shift5_13 (a k : Nat) (ha : a≤18) (hk : k≤1)
    : (a%10+(5+(a+k)/10)%10=13 → a=8 ∨ a=17) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      (a.val%10+(5+(a.val+k.val)/10)%10=13 → a.val=8 ∨ a.val=17) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

/-- Actual shifted outputs8,4,3,9,10 force these five source families. -/
theorem phase44_prefix843910_source_families
    (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (he : e≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=3)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+k)/10)/10)%10=9)
    (h4 : (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+k)/10)%10=10) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧ (c=2 ∨ c=11) ∧
      (d=7 ∨ d=16) ∧ (e=3 ∨ e=12) := by
  have ke : (e+k)/10≤1 := carry_bound e k he hk
  have kd : (d+(e+k)/10)/10≤1 := carry_bound d ((e+k)/10) hd ke
  obtain ⟨aa,bb,cc⟩ := C14EarlierShifted40To44.phase44_prefix843_source_heads
    a b c ((d+(e+k)/10)/10) ha hb hc kd h0 h1 h2
  have dd : d=7 ∨ d=16 := by
    rcases cc with rfl|rfl
    · apply (shift2_9 d ((e+k)/10) hd ke).1
      rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
      all_goals simpa using h3
    · apply (shift2_9 d ((e+k)/10) hd ke).2
      rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
      all_goals simpa using h3
  refine ⟨aa,bb,cc,dd,?_⟩
  rcases dd with rfl|rfl
  · apply (shift7_10 e k he hk).1
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> rcases cc with rfl|rfl
    all_goals simpa using h4
  · apply (shift7_10 e k he hk).2
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> rcases cc with rfl|rfl
    all_goals simpa using h4

/-- The preceding aligned edge retains a small correlated family.
Its first source cell is at least5 because it is an output of closing42. -/
theorem phase43_five_source_families
    (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (he : e≤18) (hk : k≤1)
    (lower : 5≤a)
    (hq : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=3 ∨
      a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=12)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=1 ∨
      (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=10)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=2 ∨
      (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=11)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=7 ∨
      (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=16)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=3 ∨
      (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=12) :
    a=6 ∧
      ((b=0 ∧
        ((c=11 ∧ ((d=3 ∧ (e=1 ∨ e=6)) ∨ (d=7 ∧ (e=11 ∨ e=16)))) ∨
         (c=15 ∧ ((d=13 ∧ (e=1 ∨ e=5)) ∨ (d=17 ∧ (e=11 ∨ e=15)))))) ∨
       (b=5 ∧ ((c=1 ∧ (d=3 ∨ d=8)) ∨ (c=5 ∧ (d=13 ∨ d=18))))) := by
  have ke : (e+k)/10≤1 := carry_bound e k he hk
  have kd : (d+(e+k)/10)/10≤1 := carry_bound d ((e+k)/10) hd ke
  have kc : (c+(d+(e+k)/10)/10)/10≤1 := carry_bound c ((d+(e+k)/10)/10) hc kd
  have kb : (b+(c+(d+(e+k)/10)/10)/10)/10≤1 := carry_bound b ((c+(d+(e+k)/10)/10)/10) hb kc
  obtain ⟨rfl,qb0⟩ := align_head a ((b+(c+(d+(e+k)/10)/10)/10)/10)
    ha kb lower hq h0
  have h1' : b%10+(b+(c+(d+(e+k)/10)/10)/10)%10=1 ∨
      b%10+(b+(c+(d+(e+k)/10)/10)/10)%10=10 := by simpa using h1
  refine ⟨rfl,?_⟩
  rcases align00_1_10 b ((c+(d+(e+k)/10)/10)/10) hb kc qb0 h1' with
      ⟨rfl,qc1⟩|⟨rfl,qc0⟩
  · left
    refine ⟨rfl,?_⟩
    have h2' : c%10+(c+(d+(e+k)/10)/10)%10=2 ∨
        c%10+(c+(d+(e+k)/10)/10)%10=11 := by simpa using h2
    rcases align01_2_11 c ((d+(e+k)/10)/10) hc kd qc1 h2' with
        ⟨rfl,qd0⟩|⟨rfl,qd1⟩
    · left
      refine ⟨rfl,?_⟩
      have h3' : (d+1)%10+(d+(e+k)/10)%10=7 ∨
          (d+1)%10+(d+(e+k)/10)%10=16 := by simpa using h3
      rcases align10_7_16 d ((e+k)/10) hd ke qd0 h3' with
          ⟨rfl,qe0⟩|⟨rfl,qe1⟩
      · left
        refine ⟨rfl,?_⟩
        apply align00_3_12 e k he hk qe0
        simpa using h4
      · right
        refine ⟨rfl,?_⟩
        apply align01_3_12 e k he hk qe1
        simpa using h4
    · right
      refine ⟨rfl,?_⟩
      have h3' : (d+1)%10+(d+(e+k)/10)%10=7 ∨
          (d+1)%10+(d+(e+k)/10)%10=16 := by simpa using h3
      rcases align11_7_16 d ((e+k)/10) hd ke qd1 h3' with
          ⟨rfl,qe0⟩|⟨rfl,qe1⟩
      · left
        refine ⟨rfl,?_⟩
        apply align10_3_12 e k he hk qe0
        simpa using h4
      · right
        refine ⟨rfl,?_⟩
        apply align11_3_12 e k he hk qe1
        simpa using h4
  · right
    refine ⟨rfl,?_⟩
    have h2' : c%10+(c+(d+(e+k)/10)/10)%10=2 ∨
        c%10+(c+(d+(e+k)/10)/10)%10=11 := by simpa using h2
    rcases align00_2_11 c ((d+(e+k)/10)/10) hc kd qc0 h2' with
        ⟨rfl,qd0⟩|⟨rfl,qd1⟩
    · left
      refine ⟨rfl,?_⟩
      apply align00_7_16 d ((e+k)/10) hd ke qd0
      simpa using h3
    · right
      refine ⟨rfl,?_⟩
      apply align01_7_16 d ((e+k)/10) hd ke qd1
      simpa using h3

private theorem shifted42_head65 (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : a%10+5+(a+(b+k)/10)/10=6)
    (h1 : (b+a/10)%10+(a+(b+k)/10)%10=5) :
    (a=1 ∨ a=10) ∧ (b=4 ∨ b=13) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      a.val%10+5+(a.val+(b.val+k.val)/10)/10=6 →
      (b.val+a.val/10)%10+(a.val+(b.val+k.val)/10)%10=5 →
      (a.val=1 ∨ a.val=10) ∧ (b.val=4 ∨ b.val=13) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem shifted42_head60 (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : a%10+5+(a+(b+k)/10)/10=6)
    (h1 : (b+a/10)%10+(a+(b+k)/10)%10=0) :
    a=10 ∧ b=9 ∧ k=0 := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      a.val%10+5+(a.val+(b.val+k.val)/10)/10=6 →
      (b.val+a.val/10)%10+(a.val+(b.val+k.val)/10)%10=0 →
      a.val=10 ∧ b.val=9 ∧ k.val=0 := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

/-- After shifted outputs6,5, a third output in{1,5} must be5,
and the following output is at most11. -/
theorem phase42_prefix65_following_bounds
    (a b c d k z w : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hz : z=1 ∨ z=5)
    (h0 : a%10+5+(a+(b+(c+(d+k)/10)/10)/10)/10=6)
    (h1 : (b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=5)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10=z)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10=w) :
    z=5 ∧ w≤11 := by
  have kd : (d+k)/10≤1 := carry_bound d k hd hk
  have kc : (c+(d+k)/10)/10≤1 := carry_bound c ((d+k)/10) hc kd
  obtain ⟨aa,bb⟩ := shifted42_head65 a b ((c+(d+k)/10)/10) ha hb kc h0 h1
  have cc : c=1 ∨ c=10 := by
    rcases bb with rfl|rfl
    · apply shift4_1_5 c ((d+k)/10) hc kd
      have hs : c%10+(4+(c+(d+k)/10)/10)%10=z := by
        rcases aa with rfl|rfl
        all_goals simpa using h2
      rcases hz with hz|hz
      · exact Or.inl (hs.trans hz)
      · exact Or.inr (hs.trans hz)
    · apply shift13_1_5 c ((d+k)/10) hc kd
      have hs : (c+1)%10+(13+(c+(d+k)/10)/10)%10=z := by
        rcases aa with rfl|rfl
        all_goals simpa using h2
      rcases hz with hz|hz
      · exact Or.inl (hs.trans hz)
      · exact Or.inr (hs.trans hz)
  have kc0or1 : (d+k)/10=0 ∨ (d+k)/10=1 := binary_cases _ kd
  have hz5 : z=5 := by
    clear h0 h1 h3
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> rcases cc with rfl|rfl
    all_goals rcases kc0or1 with hh|hh
    all_goals simp only [hh,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
    all_goals omega
  have hm : (d+(c+(b+a/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hcmod : (c+(d+k)/10)%10≤2 := by
    rcases cc with rfl|rfl <;> rcases kc0or1 with hh|hh
    all_goals simp [hh]
  exact ⟨hz5,sum_digit_bound _ _ w 2 hm hcmod h3⟩

/-- The competing6,0,15 branch has neither the fourth output17
nor the fourth/fifth combination13 followed by1 or5. -/
theorem phase42_no_prefix6015_following_family
    (a b c d e k j v : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (he : e≤18) (hk : k≤1)
    (family : j=17 ∨ (j=13 ∧ (v=1 ∨ v=5)))
    (h0 : a%10+5+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=6)
    (h1 : (b+a/10)%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=0)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=15)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(c+(d+(e+k)/10)/10)%10=j)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(d+(e+k)/10)%10=v) : False := by
  have ke : (e+k)/10≤1 := carry_bound e k he hk
  have kd : (d+(e+k)/10)/10≤1 := carry_bound d ((e+k)/10) hd ke
  have kc : (c+(d+(e+k)/10)/10)/10≤1 := carry_bound c ((d+(e+k)/10)/10) hc kd
  obtain ⟨rfl,rfl,qc0⟩ := shifted42_head60 a b
    ((c+(d+(e+k)/10)/10)/10) ha hb kc h0 h1
  have h2' : (c+1)%10+9=15 := by simpa [qc0] using h2
  have c5 : c=5 := by
    have eqn : c+10=5+10 :=
      small_successor_output c ((d+(e+k)/10)/10) 15 qc0 h2' (by decide)
    exact Nat.add_right_cancel eqn
  subst c
  have h3' : d%10+(5+(d+(e+k)/10)/10)%10=j := by simpa using h3
  have rd : (d+(e+k)/10)/10=0 ∨ (d+(e+k)/10)/10=1 := binary_cases _ kd
  have hdm : d%10<10 := Nat.mod_lt _ (by decide)
  have middle : (5+(d+(e+k)/10)/10)%10≤6 := by
    rcases rd with r|r
    all_goals simp [r]
  have jbound : j≤15 := sum_digit_bound _ _ j 6 hdm middle h3'
  rcases family with hj17|⟨hj13,hv⟩
  · exact False.elim ((by decide : ¬(17≤15)) (by simpa [hj17] using jbound))
  · have dd : d=8 ∨ d=17 := shift5_13 d ((e+k)/10) hd ke (h3'.trans hj13)
    have re : (e+k)/10=0 ∨ (e+k)/10=1 := binary_cases _ ke
    have low : 7≤(d+(e+k)/10)%10 := by
      rcases dd with rfl|rfl <;> rcases re with r|r
      all_goals simp [r]
    exact small_target_contradiction _ _ v low h4 hv

/-- Two consecutive scalar equations force the first three
phase43 cells6,0,11. Both complete five-cell equations use their own
actual remaining-tail carry, with the same intermediate five cells. -/
theorem phases42_43_first_three
    (A B C D E K a b c d e k : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hD : D≤18) (hE : E≤18) (hK : K≤1)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (he : e≤18) (hk : k≤1)
    (s0 : A%10+5+(A+(B+(C+(D+(E+K)/10)/10)/10)/10)/10=a)
    (s1 : (B+A/10)%10+(A+(B+(C+(D+(E+K)/10)/10)/10)/10)%10=b)
    (s2 : (C+(B+A/10)/10)%10+(B+(C+(D+(E+K)/10)/10)/10)%10=c)
    (s3 : (D+(C+(B+A/10)/10)/10)%10+(C+(D+(E+K)/10)/10)%10=d)
    (s4 : (E+(D+(C+(B+A/10)/10)/10)/10)%10+(D+(E+K)/10)%10=e)
    (hq : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=3 ∨
      a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=12)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=1 ∨
      (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=10)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=2 ∨
      (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=11)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=7 ∨
      (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=16)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=3 ∨
      (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=12) :
    a=6 ∧ b=0 ∧ c=11 := by
  have lower : 5≤a := shifted_head_lower (A%10)
    ((A+(B+(C+(D+(E+K)/10)/10)/10)/10)/10) a s0
  obtain ⟨ha6,hfamilies⟩ := phase43_five_source_families
    a b c d e k ha hb hc hd he hk lower hq h0 h1 h2 h3 h4
  clear hq h0 h1 h2 h3 h4
  rcases ha6 with rfl
  rcases hfamilies with ⟨hb0,hc11or15⟩|⟨hb5,hc1or5⟩
  · rcases hb0 with rfl
    rcases hc11or15 with ⟨hc11,_⟩|⟨hc15,dfamily⟩
    · exact ⟨rfl,rfl,hc11⟩
    · rcases hc15 with rfl
      have family : d=17 ∨ (d=13 ∧ (e=1 ∨ e=5)) := by
        rcases dfamily with ⟨hd13,hecase⟩|⟨hd17,_⟩
        · exact Or.inr ⟨hd13,hecase⟩
        · exact Or.inl hd17
      exact False.elim (phase42_no_prefix6015_following_family
        A B C D E K d e hA hB hC hD hE hK family s0 s1 s2 s3 s4)
  · rcases hb5 with rfl
    have hc_cases : c=1 ∨ c=5 := by
      rcases hc1or5 with ⟨hc1,_⟩|⟨hc5,_⟩
      · exact Or.inl hc1
      · exact Or.inr hc5
    have hEK : (E+K)/10≤1 := carry_bound E K hE hK
    obtain ⟨hc5,hdsmall⟩ := phase42_prefix65_following_bounds
      A B C D ((E+K)/10) c d hA hB hC hD hEK hc_cases s0 s1 s2 s3
    rcases hc1or5 with ⟨hc1,_⟩|⟨_,hdcases⟩
    · have bad : (1 : Nat)=5 := hc1.symm.trans hc5
      cases bad
    · rcases hdcases with hd13|hd18
      · exact False.elim ((by decide : ¬(13≤11)) (by simpa [hd13] using hdsmall))
      · exact False.elim ((by decide : ¬(18≤11)) (by simpa [hd18] using hdsmall))

/-- The actual preceding shifted prefix6,0,11 forces source10,9,1.
The suffix carry remains the same nested quotient, without a width bound. -/
theorem phase42_prefix6011_sources
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : a%10+5+(a+(b+(c+k)/10)/10)/10=6)
    (h1 : (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=0)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=11) :
    a=10 ∧ b=9 ∧ c=1 ∧ (c+k)/10=0 := by
  have kc : (c+k)/10≤1 := carry_bound c k hc hk
  obtain ⟨rfl,rfl,qc0⟩ := shifted42_head60 a b ((c+k)/10) ha hb kc h0 h1
  have h2' : (c+1)%10+9=11 := by simpa [qc0] using h2
  have c1 : c=1 := by
    have eqn : c+10=1+10 :=
      small_successor_output c k 11 qc0 h2' (by decide)
    exact Nat.add_right_cancel eqn
  exact ⟨rfl,rfl,c1,qc0⟩

#print axioms phase42_prefix6011_sources

#print axioms phase44_prefix843910_source_families
#print axioms phase43_five_source_families
#print axioms phase42_prefix65_following_bounds
#print axioms phase42_no_prefix6015_following_family
#print axioms phases42_43_first_three
#check "D64B_C14_EARLIER42_43_SCALAR02_COMPLETE"
end N228ClosingPrefix85.C14Earlier42And43


namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing42For843910 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[4],[5],[],true,true,[5],[6],[],true,true,[],[5]⟩
def closing43For843910 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩
def closing44For843910 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[4],[],true,true,[1],[5],[],true,true,[],[5]⟩

private theorem table42For843910 : tableFrame 42=closing42For843910 := rfl
private theorem table43For843910 : tableFrame 43=closing43For843910 := rfl
private theorem table44For843910 : tableFrame 44=closing44For843910 := rfl

private theorem prefix_five_actual843910
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A T : List Nat) (x y z v w : Nat)
    (g : Geometry f) (hh : f.highIn≤1) (hl : f.targetLeft=[])
    (h : Accept f A (x::y::z::v::w::T)) :
    ∃ a b c d e F, A=a::b::c::d::e::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧
      exitCarry F.reverse f.highIn≤1 ∧
      prefixFrame f [a,b,c,d,e] (exitCarry F.reverse f.highIn)=[x,y,z,v,w] := by
  have hn := accepted_length f A (x::y::z::v::w::T) g h
  obtain ⟨a,b,c,d,e,F,rfl⟩ : ∃ a b c d e F, A=a::b::c::d::e::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c A =>
          cases A with
          | nil => simp at hn
          | cons d A =>
            cases A with
            | nil => simp at hn
            | cons e F => exact ⟨a,b,c,d,e,F,rfl⟩
  have bF : bounded F := fun n hn => h.1 n (by simp [hn])
  have hk : exitCarry F.reverse f.highIn≤1 :=
    exit_bound _ f.highIn hh (fun n hn => bF n (List.mem_reverse.mp hn))
  have hp := take_window_prefix f [a,b,c,d,e] F
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e]++F)=
    f.targetLeft++(x::y::z::v::w::T)++f.targetRight at hw
  rw [hw] at hp
  have hp0 : prefixFrame f [a,b,c,d,e] (exitCarry F.reverse f.highIn)=[x,y,z,v,w] := by
    simpa [hl] using hp.symm
  exact ⟨a,b,c,d,e,F,rfl,bF,h.1 a (by simp),h.1 b (by simp),
    h.1 c (by simp),h.1 d (by simp),h.1 e (by simp),hk,hp0⟩

/-- A complete phase44 edge to this five-cell prefix determines the preceding
five coordinate families without replacing the arbitrary suffix carry. -/
theorem phase44_prefix843910_full_sources
    (U T : List Nat) (h44 : Accept closing44For843910 U (8::4::3::9::10::T)) :
    ∃ a b c d e F, U=a::b::c::d::e::F ∧ bounded F ∧
      (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧ (c=2 ∨ c=11) ∧
      (d=7 ∨ d=16) ∧ (e=3 ∨ e=12) := by
  obtain ⟨a,b,c,d,e,F,hU,bF,ha,hb,hc,hd,he,hk,hp⟩ :=
    prefix_five_actual843910 closing44For843910 U T 8 4 3 9 10
      (by decide) (by decide) rfl h44
  change exitCarry F.reverse 1≤1 at hk
  have ke : (e+exitCarry F.reverse 1)/10≤1 := by omega
  have kd : (d+(e+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have kc : (c+(d+(e+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+exitCarry F.reverse 1)/10)/10)/10)/10≤1 := by omega
  have qe : (a+(b+(c+(d+(e+exitCarry F.reverse 1)/10)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+(e+exitCarry F.reverse 1)/10)/10)/10)/10)/10=1 := by omega
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+(d+(e+exitCarry F.reverse 1)/10)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+(e+exitCarry F.reverse 1)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+exitCarry F.reverse 1)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+exitCarry F.reverse 1)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+exitCarry F.reverse 1)/10)%10]
       =[8,4,3,9,10] := by
    rcases qe with qe|qe
    all_goals simpa [prefixFrame,closing44For843910,digits,exitCarry,qe] using hp
  simp only [List.cons.injEq] at hp1
  have fam := C14Earlier42And43.phase44_prefix843910_source_families
    a b c d e (exitCarry F.reverse 1) ha hb hc hd he hk
    (by simpa only [Nat.add_assoc] using hp1.1)
    hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1
  exact ⟨a,b,c,d,e,F,hU,bF,fam⟩


/-- Three complete edges force the phase42 source prefix10,9,1.
All three reverse suffix carries are obtained from their own finite words. -/
theorem phases42_43_44_force_prefix1091
    (U V W T : List Nat)
    (h42 : Accept closing42For843910 U V)
    (h43 : Accept closing43For843910 V W)
    (h44 : Accept closing44For843910 W (8::4::3::9::10::T)) :
    ∃ F, bounded F ∧ U=10::9::1::F := by
  obtain ⟨p,q,r,s,t,J,hW,bJ,fp,fq,fr,fs,ft⟩ :=
    phase44_prefix843910_full_sources W T h44
  rw [hW] at h43
  obtain ⟨a,b,c,d,e,F,hV,bF,ha,hb,hc,hd,he,hk,hp43⟩ :=
    prefix_five_actual843910 closing43For843910 V J p q r s t
      (by decide) (by decide) rfl h43
  change exitCarry F.reverse 0≤1 at hk
  have hhi : exitCarry V.reverse 0=0 := by
    by_cases hz : exitCarry V.reverse 0=0
    · exact hz
    · have hg := h43.2.1
      change (if exitCarry V.reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  rw [hV] at hhi
  have hq : (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have eq43 :
      [a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10]
       =[p,q,r,s,t] := by
    simpa [prefixFrame,closing43For843910,digits,exitCarry] using hp43
  simp only [List.cons.injEq] at eq43
  rw [hV] at h42
  obtain ⟨A,B,C,D,E,G,hU,bG,hA,hB,hC,hD,hE,hK,hp42⟩ :=
    prefix_five_actual843910 closing42For843910 U F a b c d e
      (by decide) (by decide) rfl h42
  change exitCarry G.reverse 0≤1 at hK
  have kE : (E+exitCarry G.reverse 0)/10≤1 := by omega
  have kD : (D+(E+exitCarry G.reverse 0)/10)/10≤1 := by omega
  have kC : (C+(D+(E+exitCarry G.reverse 0)/10)/10)/10≤1 := by omega
  have kB : (B+(C+(D+(E+exitCarry G.reverse 0)/10)/10)/10)/10≤1 := by omega
  have qe : (A+(B+(C+(D+(E+exitCarry G.reverse 0)/10)/10)/10)/10)/10=0 ∨
      (A+(B+(C+(D+(E+exitCarry G.reverse 0)/10)/10)/10)/10)/10=1 := by omega
  have eq42 :
      [A%10+(5+(A+(B+(C+(D+(E+exitCarry G.reverse 0)/10)/10)/10)/10)/10),
       (B+A/10)%10+(A+(B+(C+(D+(E+exitCarry G.reverse 0)/10)/10)/10)/10)%10,
       (C+(B+A/10)/10)%10+(B+(C+(D+(E+exitCarry G.reverse 0)/10)/10)/10)%10,
       (D+(C+(B+A/10)/10)/10)%10+(C+(D+(E+exitCarry G.reverse 0)/10)/10)%10,
       (E+(D+(C+(B+A/10)/10)/10)/10)%10+(D+(E+exitCarry G.reverse 0)/10)%10]
       =[a,b,c,d,e] := by
    rcases qe with qe|qe
    all_goals simpa [prefixFrame,closing42For843910,digits,exitCarry,qe] using hp42
  simp only [List.cons.injEq] at eq42
  obtain ⟨ha6,hb0,hc11⟩ := C14Earlier42And43.phases42_43_first_three
    A B C D E (exitCarry G.reverse 0) a b c d e (exitCarry F.reverse 0)
    hA hB hC hD hE hK ha hb hc hd he hk
    (by simpa only [Nat.add_assoc] using eq42.1)
    eq42.2.1 eq42.2.2.1 eq42.2.2.2.1 eq42.2.2.2.2.1 hq
    (by simpa only [eq43.1] using fp)
    (by simpa only [eq43.2.1] using fq)
    (by simpa only [eq43.2.2.1] using fr)
    (by simpa only [eq43.2.2.2.1] using fs)
    (by simpa only [eq43.2.2.2.2.1] using ft)
  obtain ⟨hA10,hB9,hC1,_⟩ := C14Earlier42And43.phase42_prefix6011_sources
    A B C ((D+(E+exitCarry G.reverse 0)/10)/10) hA hB hC kD
    (by simpa only [Nat.add_assoc] using eq42.1.trans ha6)
    (eq42.2.1.trans hb0) (eq42.2.2.1.trans hc11)
  refine ⟨D::E::G,?_,?_⟩
  · intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl|rfl|hn
    · exact hD
    · exact hE
    · exact bG n hn
  · simpa only [hA10,hB9,hC1] using hU

/-- Five actual adjacent edges cannot end with this prefix. -/
theorem phases40_to44_no_prefix843910
    (P U V W X T : List Nat)
    (h40 : Accept closing40For1091 P U)
    (h41 : Accept closing41For1091 U V)
    (h42 : Accept closing42For843910 V W)
    (h43 : Accept closing43For843910 W X)
    (h44 : Accept closing44For843910 X (8::4::3::9::10::T)) : False := by
  obtain ⟨F,bF,hV⟩ := phases42_43_44_force_prefix1091 V W X T h42 h43 h44
  rw [hV] at h41
  exact phases40_41_no_prefix1091 P U F h40 h41


/-- The complete original sequence cannot have this phase45 prefix on any
independent lap. No finite-width upper bound or later-branch hypothesis is used. -/
theorem first228_phase45_no_prefix843910
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+197)%228)=8::4::3::9::10::T) : False := by
  let s : Nat := (76*k.val+192)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hs5 : s+5<228 := by dsimp [s]; omega
  have hm0 : s%76=40 := by dsimp [s]; omega
  have hm1 : (s+1)%76=41 := by dsimp [s]; omega
  have hm2 : (s+2)%76=42 := by dsimp [s]; omega
  have hm3 : (s+3)%76=43 := by dsimp [s]; omega
  have hm4 : (s+4)%76=44 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hn3 : s+3+1=s+4 := by omega
  have hn4 : s+4+1=s+5 := by omega
  have hr : (76*k.val+197)%228=s+5 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h40 : Accept closing40For1091 (Q s) (Q (s+1)) := by
    simpa only [hm0,table40For1091,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have h41 : Accept closing41For1091 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table41For1091,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have h42 : Accept closing42For843910 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table42For843910,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have h43 : Accept closing43For843910 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table43For843910,hn3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4]
      using hl (s+3) hs3
  have h44 : Accept closing44For843910 (Q (s+4)) (Q (s+5)) := by
    simpa only [hm4,table44For843910,hn4,Nat.mod_eq_of_lt hs4,Nat.mod_eq_of_lt hs5]
      using hl (s+4) hs4
  have ht' : Q (s+5)=8::4::3::9::10::T := by simpa only [hr] using ht
  rw [ht'] at h44
  exact phases40_to44_no_prefix843910
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) T h40 h41 h42 h43 h44

#print axioms phase44_prefix843910_full_sources
#print axioms phases42_43_44_force_prefix1091
#print axioms phases40_to44_no_prefix843910
#print axioms first228_phase45_no_prefix843910
#check "D64B_FIRST228_PHASE45_NO843910_01_COMPLETE"
end N228ClosingPrefix85
```

### Exact compiler log

```text
/workspace/scratch/d64b-root-recovery3-20261223/phase45_no843910_local02/sources/P196/N228ClosingPrefix85/Phase45No843910.lean:18:44: warning: unused variable `ha`
note: this linter can be disabled with `set_option linter.unusedVariables false`
/workspace/scratch/d64b-root-recovery3-20261223/phase45_no843910_local02/sources/P196/N228ClosingPrefix85/Phase45No843910.lean:38:43: warning: unused variable `ha`
note: this linter can be disabled with `set_option linter.unusedVariables false`
'N228ClosingPrefix85.C14Earlier40And41.phase41_prefix1091_source' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier40And41.phase40_no_prefix14140' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier40And41.phases40_41_no_target1091_scalar' depends on axioms: [propext, Quot.sound]
"D64B_C14_EARLIER40_41_SCALAR01_COMPLETE" : String
'N228ClosingPrefix85.phase41_prefix1091_full_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases40_41_no_prefix1091' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase42_no_prefix1091' depends on axioms: [propext, Classical.choice, Quot.sound]
"D64B_FIRST228_PHASE42_NO1091_01_COMPLETE" : String
'N228ClosingPrefix85.C14EarlierShifted40To44.phase44_prefix8813_source_heads' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14EarlierShifted40To44.phase44_prefix881318_next_bounds' depends on axioms: [propext, Quot.sound]
"D64B_C14_EARLIER_SHIFTED01_COMPLETE" : String
'N228ClosingPrefix85.C14EarlierShifted40To44.phase44_prefix8489_source_heads' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14EarlierShifted40To44.phase44_prefix8489_next_bounds' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14EarlierShifted40To44.phase44_prefix843_source_heads' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14EarlierShifted40To44.phase44_prefix843_fourth_upper' depends on axioms: [propext, Quot.sound]
"D64B_C14_EARLIER_SHIFTED02_COMPLETE" : String
/workspace/scratch/d64b-root-recovery3-20261223/phase45_no843910_local02/sources/P196/N228ClosingPrefix85/Phase45No843910.lean:909:49: warning: try 'simp at jbound' instead of 'simpa using jbound'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
/workspace/scratch/d64b-root-recovery3-20261223/phase45_no843910_local02/sources/P196/N228ClosingPrefix85/Phase45No843910.lean:970:53: warning: try 'simp at hdsmall' instead of 'simpa using hdsmall'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
/workspace/scratch/d64b-root-recovery3-20261223/phase45_no843910_local02/sources/P196/N228ClosingPrefix85/Phase45No843910.lean:971:53: warning: try 'simp at hdsmall' instead of 'simpa using hdsmall'
note: this linter can be disabled with `set_option linter.unnecessarySimpa false`
'N228ClosingPrefix85.C14Earlier42And43.phase42_prefix6011_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.C14Earlier42And43.phase44_prefix843910_source_families' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier42And43.phase43_five_source_families' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier42And43.phase42_prefix65_following_bounds' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier42And43.phase42_no_prefix6015_following_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.C14Earlier42And43.phases42_43_first_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"D64B_C14_EARLIER42_43_SCALAR02_COMPLETE" : String
'N228ClosingPrefix85.phase44_prefix843910_full_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases42_43_44_force_prefix1091' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases40_to44_no_prefix843910' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase45_no_prefix843910' depends on axioms: [propext, Classical.choice, Quot.sound]
"D64B_FIRST228_PHASE45_NO843910_01_COMPLETE" : String
```
