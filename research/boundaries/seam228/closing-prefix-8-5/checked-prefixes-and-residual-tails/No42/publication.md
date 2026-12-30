## Checked original-Q exclusion: phase42 prefix10,9,1

The full original-Q lift now compiles in Lean4.19.0. The exact theorem is:

```lean
theorem first228_phase42_no_prefix1091
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+194)%228)=10::9::1::T) : False
```

The proof uses the two actual adjacent phase40/41 edges of the same Q, with the same independent lap index. It preserves both full edge borders and each source tail's own carry. It assumes neither an upper width bound nor equality between the three laps, and requires no later c14 branch premise.

The complete74-source closure finished successfully: four exact accepted objects were reused,69 accepted dependencies were rebuilt, and the new leaf compiled once with exit0 in2.777990084 seconds. Total observed new compiler time was187.949002651 seconds. All six new audit endpoints contain only the allowed axioms. No sorry/admit/custom axiom/native_decide was introduced. This is a local full-closure verification; canonical artifact acceptance is not claimed by this report.

### Exact records

```json
{
  "source": {
    "bytes": 12476,
    "sha256": "a85f8030dea97f01355425498af47ae5926d797113e33c1a9f6fc47ed8660257",
    "git_blob": "10d61e2acf389b8836e0e4e37c00891ef70e6620"
  },
  "source_peer": {
    "bytes": 18929,
    "sha256": "ee0e1fd14377cf89591ef8c551944f6bf58df9d19cdc93f6927fbd1a3b8a0acf",
    "git_blob": "4fe9f7355e1b0deccb1467fa03411a9414c7f8bf"
  },
  "source_closure74": {
    "bytes": 479962,
    "sha256": "a6432a223196fbee0c11d0f18e1b155e0d2eca4c2ec2369fb2229ebdd0016cd0",
    "git_blob": "c334874de46956cb4dd77062c4c271a2d89f787c"
  },
  "plan": {
    "bytes": 43621,
    "sha256": "ddc999964a6cec879368a824945ff5fd2b5bc7d2cf21813717576392814dfc2d",
    "git_blob": "8e54b13d3cdc52c3e44306f3f83143096a2497dd"
  },
  "driver": {
    "bytes": 5969,
    "sha256": "fefe88a9383a105a92e303bf782959dbfde80ff28dca3a2f73cc8a69230e854b",
    "git_blob": "05234a8b57200b7cccaf33a67930163413579a76"
  },
  "intent": {
    "bytes": 1830,
    "sha256": "41ccd1ba6cd5a0249b21cdf95de0163633ff136a4ec2093574298276a85ab5fe",
    "git_blob": "21993fc339dffc8b638f6c97ee453be53b376991"
  },
  "records": {
    "result.json": {
      "bytes": 57650,
      "sha256": "4015e1652e7595c5a1aca1099ae1bc36fec92fcfef87f6730110041fd5b1dd4d",
      "git_blob": "8aae0793f71f526331dc4b70ee722d922e6a5bdb"
    },
    "invoked.json": {
      "bytes": 672,
      "sha256": "520e0c3bf8ad06dc0eb11fa4b617a0cd3cd5277f2511a4386eea73071469d28d",
      "git_blob": "74580bc5d466549be6f06bca5aaac10b8900eeda"
    },
    "074_P196.N228ClosingPrefix85.Phase42No1091_dispatch.json": {
      "bytes": 807,
      "sha256": "62fce46618d3e3e9a5132736e86af73e9ee3dbe0c40e4870f4a3d7d11775c2c9",
      "git_blob": "cfc1d07f5b195b7ff418c1024ccf88878f1f9473"
    },
    "074_P196.N228ClosingPrefix85.Phase42No1091_raw_result.json": {
      "bytes": 688,
      "sha256": "8a5483324ba09539d810fcab51834405fea5ed4cb8a696b29af0009b872bc500",
      "git_blob": "21981909da0da02dd200b0c4fe1ee33a8215b8c5"
    },
    "074_P196.N228ClosingPrefix85.Phase42No1091_audit.json": {
      "bytes": 1097,
      "sha256": "a9f82e6b094aab1813b564f12037e4e3497a3b376efcdae59c5647ebc49f6143",
      "git_blob": "1e4c0c0fd9d80d619f9a490438529e007014f6c5"
    },
    "074_P196.N228ClosingPrefix85.Phase42No1091.log": {
      "bytes": 1241,
      "sha256": "2b31f92dd15893ce022f17863f7bd391d091076fd25687f1faa96cd263bed488",
      "git_blob": "226104a7e77ee7ba01af6b5fe84a55dc892a5cee"
    }
  },
  "leaf": {
    "module": "P196.N228ClosingPrefix85.Phase42No1091",
    "returncode": 0,
    "wall_timeout": false,
    "error": null,
    "seconds": 2.7779900839996117,
    "source": {
      "bytes": 12476,
      "sha256": "a85f8030dea97f01355425498af47ae5926d797113e33c1a9f6fc47ed8660257",
      "git_blob": "10d61e2acf389b8836e0e4e37c00891ef70e6620"
    },
    "log": {
      "bytes": 1241,
      "sha256": "2b31f92dd15893ce022f17863f7bd391d091076fd25687f1faa96cd263bed488",
      "git_blob": "226104a7e77ee7ba01af6b5fe84a55dc892a5cee"
    },
    "output": {
      "bytes": 788984,
      "sha256": "f59177f947f289b41adad0930b7ab4a8ab3eca538eb6ec8a9d4051d957a2cdbb",
      "git_blob": "dbc4feee4deadad45f62f80af49298c34de15bcd"
    }
  }
}
```

### Exact checked source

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
```

### Exact leaf output

```text
/workspace/scratch/d64b-root-recovery3-20261223/phase42_no1091_local01/sources/P196/N228ClosingPrefix85/Phase42No1091.lean:18:44: warning: unused variable `ha`
note: this linter can be disabled with `set_option linter.unusedVariables false`
/workspace/scratch/d64b-root-recovery3-20261223/phase42_no1091_local01/sources/P196/N228ClosingPrefix85/Phase42No1091.lean:38:43: warning: unused variable `ha`
note: this linter can be disabled with `set_option linter.unusedVariables false`
'N228ClosingPrefix85.C14Earlier40And41.phase41_prefix1091_source' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier40And41.phase40_no_prefix14140' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C14Earlier40And41.phases40_41_no_target1091_scalar' depends on axioms: [propext, Quot.sound]
"D64B_C14_EARLIER40_41_SCALAR01_COMPLETE" : String
'N228ClosingPrefix85.phase41_prefix1091_full_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.phases40_41_no_prefix1091' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase42_no_prefix1091' depends on axioms: [propext, Classical.choice, Quot.sound]
"D64B_FIRST228_PHASE42_NO1091_01_COMPLETE" : String
```

This excludes one specific original-Q prefix. It does not prove global First228 nonexistence, construct an accepted cycle, or decide P196. The phase45 five-edge extension and conditional c14 composition are separate pending proofs.
