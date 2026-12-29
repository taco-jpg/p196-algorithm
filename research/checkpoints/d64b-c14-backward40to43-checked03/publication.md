## Checked phase40–43 scalar continuation

Lean4.19.0 checked two further scalar implications. These are necessary-condition results for actual carry equations, not an accepted First228 construction or a P196 decision.

- Phase41 output prefix10,9,1 forces source14,14,0 with the actual remaining suffix reverse carry0. Phase40 cannot produce14,14,0. The combined two-edge scalar contradiction has three clean audit endpoints.
- The phase42/43 five-cell equations force the intermediate prefix6,0,11. The phase42 three-cell inverse then forces source10,9,1 and the nested quotient0. The remaining suffix carry itself is not claimed to be0.
- Both stages retain each source word's own actual suffix carry. Connecting these scalar implications to the same unrestricted original Q is the current mathematical task.

### Exact outcomes

| Source | Bytes | SHA256 | Lean exit | Seconds | Audits |
|---|---:|---|---:|---:|---:|
| C14Earlier40And41.lean | 5072 | 843fcc38837cccaf696fba0a3df1eaa9d5341a73c4cef52519bf2e17c356e3fb | 0 | 1.168768673 | 3 |
| C14Earlier42And43.lean, repair03 | 33421 | 98df62dcb41a7ff498653a4562c0156a34276383125028f50f183dfb270ea898 | 0 | 10.963153379 | 12 |

All audited axioms lie in propext, Classical.choice, Quot.sound. Both successful runs produced their object files. No sorry, admit, custom axioms or native_decide is present in the checked sources.

The earlier42/43 source02 failed elaboration in one proof because variable-based substitution consumed the wrong named equations. Its exact failure remains preserved. Repair03 changes only four eliminations to select ha6, hb0, hc15 and hb5 explicitly; all44 complete theorem types and the other43 declarations remain unchanged. Independent source continuation31c937d8260bfc7b991b709f466cac0c135ce82a passed206 checks. The earlier observer-crashed source01 remains outcome-unknown and was not replayed.

### Recoverable record identities

```json
{
  "phase40_41": {
    "source": {
      "bytes": 5072,
      "sha256": "843fcc38837cccaf696fba0a3df1eaa9d5341a73c4cef52519bf2e17c356e3fb",
      "git_blob": "bb2358cf2a0200e824cbcd80505370511f1e3a39"
    },
    "records": {
      "plan.json": {
        "bytes": 1119,
        "sha256": "dc61cd84f83709da8563284f8de9308357671877b9ed56fcaac5fb26c8a7d865",
        "git_blob": "b74b18ca7d426008d68fd1e37b2efe01f080417e"
      },
      "invoked.json": {
        "bytes": 595,
        "sha256": "20539e383aefbeeac722556da21f475f8126429544d5bcb6607e9d9859c858dc",
        "git_blob": "caffeb29104d989ac8b4e443ea971c6af5e4520a"
      },
      "raw_result.json": {
        "bytes": 299,
        "sha256": "9d47704ef83b2e299735b453c2759c8150f42d5f47787ca6be495a607c7af039",
        "git_blob": "7a2e8a7025c1f1f69c586b52b6aa3ee8d3c55af2"
      },
      "result.json": {
        "bytes": 825,
        "sha256": "e9af0a329a994f44a45f540e623b22eec87c568ea4451833ffd4d7b5e311bdae",
        "git_blob": "46dc0ac19fbbf040889721124b4a568b9ed308a0"
      },
      "lean.log": {
        "bytes": 778,
        "sha256": "581fb3550d497ded8e208d0d39b4cb7736b86085e5f5f99bc8470b328045bb5f",
        "git_blob": "43e51c3b506fc80e88b3289dcc6877a699128b6a"
      }
    }
  },
  "phase42_43": {
    "source": {
      "bytes": 33421,
      "sha256": "98df62dcb41a7ff498653a4562c0156a34276383125028f50f183dfb270ea898",
      "git_blob": "a3c1752553ebd9519649d5d5ae13143a2e2f1aab"
    },
    "outcome": {
      "bytes": 2828,
      "sha256": "1fbfe2cc3afbce4fb19b90711f95cd7c96d9badb8a4ca0858a0161927499b390",
      "git_blob": "e9f686582212fa8dc0c996d9cd2881b39036222f"
    },
    "records": {
      "plan.json": {
        "bytes": 2820,
        "sha256": "fb98fe82e3558f65f13c481c851a2ae40636e41414f99c4f1fcacbaabd0eb476",
        "git_blob": "6870958931cbbf262d71c8999f7c150cdea65cc1"
      },
      "invoked.json": {
        "bytes": 596,
        "sha256": "b066ada59a3e0596e64bd00d7e84109c26d23dec0ed3991b999935ee66c2175d",
        "git_blob": "ad42c24c23aa3a90de26f56d12526ec77b260b23"
      },
      "raw_result.json": {
        "bytes": 300,
        "sha256": "c5f015b460d12fa7ffaa274a95cc796f61d7b184928cee18c7c5f69f5a0d3b8f",
        "git_blob": "31f4f33e569dccf2d4300f9c6f399926d015c1f0"
      },
      "result.json": {
        "bytes": 2414,
        "sha256": "82939e494bc9e77666c7d4ba04e68a7d4714c94790e657b84b2b6e6de1864be0",
        "git_blob": "ce82366bfc58457b6912d0b3bcaad49c8f5c7eb3"
      },
      "lean.log": {
        "bytes": 2266,
        "sha256": "19e816f863407140e06811772a5687977fdc60a53c958e7d0fa33079d7d38d45",
        "git_blob": "df1de478f4f0171f5380c5f0ca7bb04297da9637"
      }
    },
    "source_peer": {
      "bytes": 4896,
      "sha256": "c577835ce1a93b92f3371d5a0b51be44eb73208ef284c9ad6433df5577c43bd9",
      "git_blob": "31c937d8260bfc7b991b709f466cac0c135ce82a"
    },
    "preserved_failed_source02_outcome": {
      "bytes": 2355,
      "sha256": "1841c930f7f9aa76073c9c170436bb8979b626b60df57ff8cf6bf8dfebd4a262",
      "git_blob": "d8294b23e56cf20190e019f39f67c126b8bae6bd"
    }
  }
}
```

### Exact checked source: phase40/41

```lean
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
```

### Exact checked source: phase42/43 repair03

The already checked EarlierShifted02 prefix is retained byte-for-byte; it is not counted as newly discovered mathematics.

```lean
import Std
namespace N228ClosingPrefix85.C14EarlierShifted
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

end N228ClosingPrefix85.C14EarlierShifted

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
  obtain ⟨aa,bb,cc⟩ := C14EarlierShifted.phase44_prefix843_source_heads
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
```

P196 and unrestricted First228 existence remain unresolved. No global contradiction is asserted here.
