## P196 — Prefix86 checked necessary incoming constraints

Status: canonical changed-source build, official replay 和 endpoint audits passed; exact remote artifact intake 和 independent actual-output review passed.

Scope: the same actual `Q`, each independent `k : Fin 3`, 和 arbitrary finite `T` with `Q (76*k.val) = [8,6] ++ T`. This result gives necessary incoming words, carries, 和 a physical third coefficient. Whole Prefix86 exclusion remains open; P196 remains unresolved.

Canonical source: `023e97341e59014c00c9f232ef1613b6b30aaa09`; run `51743539127`; job `159959832839`; 1 fresh official replay, 0 reused replays, 3 endpoint audits, 78 source identities.

Accepted gate: `99faf85739607c703afbeb1c1571163687eb8dda`; independent actual review: `9c48699aed7339c6629e6e3c318fd1a4116be528`; frozen manifest: `c7cd90302e7ab5d7afc412b0de1099a0068a422d`.

### lean/P196/N228ClosingPrefix86/Core.lean

```lean
import P196.N228ClosingPrefix87.Core
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
open N228ClosingPrefix844.Finite
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The actual phase75 edge ending in 8,6 fixes the preceding 6,4,3 prefix
and the reverse carry of the same remaining word. The remainder may be empty. -/
theorem phase75_prefix86_structure (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::6::T)) :
    ∃ C, Z=6::4::3::C ∧ bounded C ∧ exitCarry C.reverse 0=0 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::6::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 6::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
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
      have hc : c=3 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      refine ⟨C,rfl,bC,hgC,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2

/-- Both actual incoming edges at each independently indexed root. This gives
necessary words and carries; it does not exclude the root family. -/
theorem first228_prefix86_closing_cut (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [8,6]++T) :
    ∃ C, Q ((76*k.val+227)%228)=6::4::3::C ∧ bounded C ∧
      exitCarry C.reverse 0=0 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] ∧
      ∃ a b d A, Q ((76*k.val+226)%228)=a::b::d::A ∧
        (d=0 ∨ (d=9 ∧ exitCarry A.reverse 1=1)) := by
  change Q (76*k.val)=8::6::T at hroot
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have hindex : s+1=(76*k.val+227)%228 := by dsimp [s]; omega
  have ha : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (8::6::T) := by
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  obtain ⟨C,hZ,hC,hg,hT⟩ := phase75_prefix86_structure (Q (s+1)) T h75
  have hprevious := N228ClosingPrefix87.phase74_prefix643_structure (Q s) C
    (by simpa only [hZ] using h74)
  refine ⟨C,?_,hC,hg,hT,?_⟩
  · simpa only [hindex] using hZ
  · exact hprevious

/-- The same actual 8,6 root has a physical third coefficient, with no width
premise and no periodic-word identification between the three roots. -/
theorem first228_prefix86_has_third (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val) = [8,6]++T) :
    ∃ z U, T=z::U := by
  obtain ⟨C,_,_,_,hT,_⟩ := first228_prefix86_closing_cut Q h k T hroot
  cases T with
  | nil =>
    have hlen := congrArg List.length hT
    simp only [List.length_nil,List.length_append,List.length_cons] at hlen
    omega
  | cons z U => exact ⟨z,U,rfl⟩

#print axioms phase75_prefix86_structure
#print axioms first228_prefix86_closing_cut
#print axioms first228_prefix86_has_third
end N228ClosingPrefix86
```

### lean/registry.d/N228ClosingPrefix86.json

```json
{
  "N228ClosingPrefix86": {
    "id": "N228ClosingPrefix86",
    "title": "Actual incoming words and carries for the leading86 family",
    "scope": "Necessary actual incoming-word and carry constraints for Q(76*k.val)=[8,6]++T, for the same Q and arbitrary finite T at each k:Fin 3. No whole-prefix exclusion or existence result. The phase75 remainder may be empty; this gate claims only the three reviewed necessary endpoints, including a physical third coefficient.",
    "modules": [
      "P196.N228ClosingPrefix86.Core"
    ],
    "roots": [
      "P196.N228ClosingPrefix86.Core"
    ],
    "endpoints": [
      "N228ClosingPrefix86.phase75_prefix86_structure",
      "N228ClosingPrefix86.first228_prefix86_closing_cut",
      "N228ClosingPrefix86.first228_prefix86_has_third"
    ],
    "endpoint_modules": {
      "N228ClosingPrefix86.phase75_prefix86_structure": "P196.N228ClosingPrefix86.Core",
      "N228ClosingPrefix86.first228_prefix86_closing_cut": "P196.N228ClosingPrefix86.Core",
      "N228ClosingPrefix86.first228_prefix86_has_third": "P196.N228ClosingPrefix86.Core"
    }
  }
}
```

Artifact qualification: the reviewed remote runner checked the original 61-member ZIP, 45 receipt entries, 和 all 78 checkout source identities. The thin archive contains the selected source; 77 baseline source bodies were checked from the exact checkout. Independent review used the exact emitted records; no second local extraction or direct remote object-byte inspection is claimed.

Earlier failed attempt `856d4b4d` remains preserved. Its original Git failure cause remains undetermined. No original search, finite discovery, or Lean proof run was repeated during artifact intake.

Marker: `D64B_PREFIX86_CORE_FULL_SOURCE_V1`
