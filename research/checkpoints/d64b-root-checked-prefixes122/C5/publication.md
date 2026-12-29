## Lean-checked original-Q restriction: phase43 prefix 6,6,8 has four correlated earlier cases

This is a new local Lean4.19 kernel-checked result for the actual `First228` word sequence, with arbitrary remaining tails and the actual reverse-tail carry. It does not assume equal lap widths or a later c5 prefix, and it does not construct or exclude a complete cycle.

`first228_phase43_prefix668_earlier_four_cases` starts from the same original `Q`, `h : First228 Q`, `k : Fin 3`, and
`Q ((76*k.val+195)%228) = 6::6::8::T`.
Its earlier words at indices `(76*k.val+193)%228` and `(76*k.val+194)%228` must have one of the following correlated prefixes:

| phase42 prefix | phase41 prefix | actual phase41 remaining-tail carry |
|---|---|---|
| (1,5,3) | (10,2,1) | 1 |
| (1,5,12) | (10,2,6) | 0 |
| (1,14,3) | (10,6,11) | 1 |
| (10,5,12) | (14,12,5) | 1 |

Both remaining tails are bounded as in the original relation. The carry is `exitCarry G.reverse 0`, not a guessed independent value in the full-word theorem.

### Verification and provenance

- Exact source: Git blob `53f7264ec104fec99e91974644a3288bf31fe386`, SHA-256 `3a3c5f05877d26258844fce6bc5505650390f6be614abf92d20c829b0384fd8f`, 15693 bytes.
- Single new leaf invocation: exit0, 45.170440307 seconds, 73 exact accepted dependency objects reused, no dependency rebuild.
- All six expected axiom audits passed. Only `propext`, `Classical.choice`, and `Quot.sound` occur; no `sorry`, `admit`, custom axiom, or `native_decide`.
- Checked object: SHA-256 `2c522c0470b7e4af5b9617b3e964beaeca18d8760d750c482830aced7a016508`, 1438160 bytes.
- Complete result: Git blob `352e3415fbc2d5a4cbd1a799c38e448c53f45493`, SHA-256 `2e770233af7b4df3f6861c73d130d4dee66d35b21a6390e96f5972541bac6007`.
- Independent source/API review: `635a3df802bd749ace8a9b707ba60767e1257001`; 84 new checks with the prior752 checks retained.
- Earlier scalar01 failed Decidable instance synthesis. Its explicit instance-budget repair was checked within the combined leaf. Combined full02 then failed only at two frame projection normalization steps; full03 unfolds the respective `frame40` and `frame42` definitions in those proofs. The previous failures remain preserved, and neither failed source was replayed unchanged.
- This is local source/kernel verification, not a claim of a new canonical CI artifact acceptance.

P196 and unrestricted First228 remain unresolved. In particular, even a proof of NoFirst228 alone would not settle P196.

### Complete checked Lean source

```lean
import P196.N76LiteralBridge.PeriodicAdapter
import P196.N152CarrySeparation.RenewalPrefixBarrier
import Std

namespace N228ClosingPrefix85.C5Backward40To42
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

/-- Literal three-cell prefix formulas. Each k is the carry of that source's
own remaining tail; the three different edges never share an invented carry. -/
def frame40 (a b c k : Nat) : Nat × Nat × Nat :=
  ((a+1)%10+7+(a+(b+(c+k)/10)/10)/10,
   (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
   (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10)

def frame41 (a b c k : Nat) : Nat × Nat × Nat :=
  ((a+1)%10+(a+(b+(c+k)/10)/10)%10,
   (b+(a+1)/10)%10+(b+(c+k)/10)%10,
   (c+(b+(a+1)/10)/10)%10+(c+k)%10)

def frame42 (a b c k : Nat) : Nat × Nat × Nat :=
  (a%10+5+(a+(b+(c+k)/10)/10)/10,
   (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
   (c+(b+a/10)/10)%10+(b+(c+k)/10)%10)

/-- The exact finite domain is19^3 times2: three bounded cells and one carry. -/
theorem phase42_prefix668_sources
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h : frame42 a b c k=(6,6,8)) :
    (a=1 ∨ a=10) ∧ (b=5 ∨ b=14) ∧ (c=3 ∨ c=12) := by
  have hf : ∀ a b c : Fin 19, ∀ k : Fin 2,
      frame42 a.val b.val c.val k.val=(6,6,8) →
      (a.val=1 ∨ a.val=10) ∧ (b.val=5 ∨ b.val=14) ∧
        (c.val=3 ∨ c.val=12) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ h

def inverseCases (a b c x y z k : Nat) : Prop :=
  (a=1 ∧ b=5 ∧ c=3 ∧ x=10 ∧ y=2 ∧ z=1 ∧ k=1) ∨
  (a=1 ∧ b=5 ∧ c=12 ∧ x=10 ∧ y=2 ∧ z=6 ∧ k=0) ∨
  (a=1 ∧ b=14 ∧ c=3 ∧ x=10 ∧ y=6 ∧ z=11 ∧ k=1) ∨
  (a=1 ∧ b=14 ∧ c=12 ∧ x=10 ∧ y=6 ∧ z=16 ∧ k=0) ∨
  (a=10 ∧ b=5 ∧ c=3 ∧ x=14 ∧ y=12 ∧ z=1 ∧ k=0) ∨
  (a=10 ∧ b=5 ∧ c=12 ∧ x=14 ∧ y=12 ∧ z=5 ∧ k=1) ∨
  (a=10 ∧ b=14 ∧ c=3 ∧ x=14 ∧ y=16 ∧ z=11 ∧ k=0) ∨
  (a=10 ∧ b=14 ∧ c=12 ∧ x=14 ∧ y=16 ∧ z=15 ∧ k=1)

instance (a b c x y z k : Nat) : Decidable (inverseCases a b c x y z k) := by
  unfold inverseCases
  infer_instance

/-- The actual phase41 prefix gate is retained as hgate.
Eight possible target triples determine their earlier cells and suffix carry. -/
theorem phase41_eight_predecessors
    (x y z k a b c : Nat)
    (hx : x≤18) (hy : y≤18) (hz : z≤18) (hk : k≤1)
    (hgate : (x+(y+(z+k)/10)/10)/10=1)
    (ha : a=1 ∨ a=10) (hb : b=5 ∨ b=14) (hc : c=3 ∨ c=12)
    (h : frame41 x y z k=(a,b,c)) : inverseCases a b c x y z k := by
  have hf : ∀ x y z : Fin 19, ∀ k : Fin 2,
      (x.val+(y.val+(z.val+k.val)/10)/10)/10=1 →
        (frame41 x.val y.val z.val k.val=(1,5,3) →
          x.val=10 ∧ y.val=2 ∧ z.val=1 ∧ k.val=1) ∧
        (frame41 x.val y.val z.val k.val=(1,5,12) →
          x.val=10 ∧ y.val=2 ∧ z.val=6 ∧ k.val=0) ∧
        (frame41 x.val y.val z.val k.val=(1,14,3) →
          x.val=10 ∧ y.val=6 ∧ z.val=11 ∧ k.val=1) ∧
        (frame41 x.val y.val z.val k.val=(1,14,12) →
          x.val=10 ∧ y.val=6 ∧ z.val=16 ∧ k.val=0) ∧
        (frame41 x.val y.val z.val k.val=(10,5,3) →
          x.val=14 ∧ y.val=12 ∧ z.val=1 ∧ k.val=0) ∧
        (frame41 x.val y.val z.val k.val=(10,5,12) →
          x.val=14 ∧ y.val=12 ∧ z.val=5 ∧ k.val=1) ∧
        (frame41 x.val y.val z.val k.val=(10,14,3) →
          x.val=14 ∧ y.val=16 ∧ z.val=11 ∧ k.val=0) ∧
        (frame41 x.val y.val z.val k.val=(10,14,12) →
          x.val=14 ∧ y.val=16 ∧ z.val=15 ∧ k.val=1) := by decide +kernel
  have t := hf ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ⟨k,by omega⟩ hgate
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.2.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.2.2.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.2.2.2.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.2.2.2.2.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.2.2.2.2.2.1 h
    decide
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := t.2.2.2.2.2.2.2 h
    decide

def badPrefix (p : Nat × Nat × Nat) : Prop :=
  (p.1=10 ∧ p.2.1=6 ∧ p.2.2=16) ∨
  (p.1=14 ∧ p.2.1=12 ∧ p.2.2=1) ∨
  (p.1=14 ∧ p.2.1=16 ∧ (p.2.2=11 ∨ p.2.2=15))

instance (p : Nat × Nat × Nat) : Decidable (badPrefix p) := by
  unfold badPrefix
  infer_instance

/-- All four rejected predecessor prefixes fail already at the actual
phase40 three-cell equations, for every bounded input and suffix carry. -/
theorem phase40_avoids_four_prefixes
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    ¬badPrefix (frame40 a b c k) := by
  have hf : ∀ a b c : Fin 19, ∀ k : Fin 2,
      ¬badPrefix (frame40 a.val b.val c.val k.val) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩

def refinedCases (a b c x y z k : Nat) : Prop :=
  (a=1 ∧ b=5 ∧ c=3 ∧ x=10 ∧ y=2 ∧ z=1 ∧ k=1) ∨
  (a=1 ∧ b=5 ∧ c=12 ∧ x=10 ∧ y=2 ∧ z=6 ∧ k=0) ∨
  (a=1 ∧ b=14 ∧ c=3 ∧ x=10 ∧ y=6 ∧ z=11 ∧ k=1) ∨
  (a=10 ∧ b=5 ∧ c=12 ∧ x=14 ∧ y=12 ∧ z=5 ∧ k=1)

/-- Three consecutive actual-form scalar edges reduce eight phase42
prefix alternatives to four, with their correlated phase41 words and carry.
This is a scalar theorem; its original-Q lift is a separate obligation. -/
theorem phases40_41_42_prefix668_refined
    (A B C K x y z k a b c t : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hK : K≤1)
    (hx : x≤18) (hy : y≤18) (hz : z≤18) (hk : k≤1)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (ht : t≤1)
    (h40 : frame40 A B C K=(x,y,z))
    (hgate : (x+(y+(z+k)/10)/10)/10=1)
    (h41 : frame41 x y z k=(a,b,c))
    (h42 : frame42 a b c t=(6,6,8)) :
    refinedCases a b c x y z k := by
  obtain ⟨aa,bb,cc⟩ := phase42_prefix668_sources a b c t ha hb hc ht h42
  have cases41 := phase41_eight_predecessors x y z k a b c hx hy hz hk hgate aa bb cc h41
  rcases cases41 with h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases h with ⟨_,_,_,ex,ey,ez,_⟩
    exact False.elim ((phase40_avoids_four_prefixes A B C K hA hB hC hK)
      (by simp [badPrefix,h40,ex,ey,ez]))
  · rcases h with ⟨_,_,_,ex,ey,ez,_⟩
    exact False.elim ((phase40_avoids_four_prefixes A B C K hA hB hC hK)
      (by simp [badPrefix,h40,ex,ey,ez]))
  · exact Or.inr (Or.inr (Or.inr h))
  · rcases h with ⟨_,_,_,ex,ey,ez,_⟩
    exact False.elim ((phase40_avoids_four_prefixes A B C K hA hB hC hK)
      (by simp [badPrefix,h40,ex,ey,ez]))
  · rcases h with ⟨_,_,_,ex,ey,ez,_⟩
    exact False.elim ((phase40_avoids_four_prefixes A B C K hA hB hC hK)
      (by simp [badPrefix,h40,ex,ey,ez]))

#print axioms phase42_prefix668_sources
#print axioms phase41_eight_predecessors
#print axioms phase40_avoids_four_prefixes
#print axioms phases40_41_42_prefix668_refined
#check "D64B_C5_BACKWARD40TO42_SCALAR02_COMPLETE"
end N228ClosingPrefix85.C5Backward40To42

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing40For668 : LiteralBridge.Frame := ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[2]⟩
def closing41For668 : LiteralBridge.Frame := ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩
def closing42For668 : LiteralBridge.Frame := ⟨0,0,0,[4],[5],[],true,true,[5],[6],[],true,true,[],[5]⟩
private theorem table40For668 : tableFrame 40=closing40For668 := rfl
private theorem table41For668 : tableFrame 41=closing41For668 := rfl
private theorem table42For668 : tableFrame 42=closing42For668 := rfl

private theorem prefix_three_actual668
    (f : LiteralBridge.Frame) (A T : List Nat) (x y z : Nat)
    (g : Geometry f) (hh : f.highIn≤1) (hl : f.targetLeft=[])
    (h : Accept f A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse f.highIn≤1 ∧
      prefixFrame f [a,b,c] (exitCarry F.reverse f.highIn)=[x,y,z] := by
  have hn := accepted_length f A (x::y::z::T) g h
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
  have bF : bounded F := fun n hn => h.1 n (by simp [hn])
  have hk : exitCarry F.reverse f.highIn≤1 :=
    exit_bound _ f.highIn hh (fun n hn => bF n (List.mem_reverse.mp hn))
  have hp := take_window_prefix f [a,b,c] F
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++F)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  have hp0 : prefixFrame f [a,b,c] (exitCarry F.reverse f.highIn)=[x,y,z] := by
    simpa [hl] using hp.symm
  exact ⟨a,b,c,F,rfl,bF,h.1 a (by simp),h.1 b (by simp),h.1 c (by simp),hk,hp0⟩

private theorem prefix40_tuple668
    (a b c k x y z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hp : prefixFrame closing40For668 [a,b,c] k=[x,y,z]) :
    C5Backward40To42.frame40 a b c k=(x,y,z) := by
  have kc : (c+k)/10≤1 := by omega
  have kb : (b+(c+k)/10)/10≤1 := by omega
  have qe : (a+(b+(c+k)/10)/10)/10=0 ∨ (a+(b+(c+k)/10)/10)/10=1 := by omega
  have he :
      [(a+1)%10+(7+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10]=[x,y,z] := by
    rcases qe with qe|qe
    all_goals simpa [prefixFrame,closing40For668,digits,exitCarry,qe] using hp
  simp only [List.cons.injEq] at he
  exact Prod.ext (by simpa only [C5Backward40To42.frame40,Nat.add_assoc] using he.1)
    (Prod.ext he.2.1 he.2.2.1)

private theorem prefix41_tuple668
    (a b c k x y z : Nat)
    (hp : prefixFrame closing41For668 [a,b,c] k=[x,y,z]) :
    C5Backward40To42.frame41 a b c k=(x,y,z) := by
  have he :
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10]=[x,y,z] := by
    simpa [prefixFrame,closing41For668,digits,exitCarry] using hp
  simp only [List.cons.injEq] at he
  exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2.1)

private theorem prefix42_tuple668
    (a b c k x y z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hp : prefixFrame closing42For668 [a,b,c] k=[x,y,z]) :
    C5Backward40To42.frame42 a b c k=(x,y,z) := by
  have kc : (c+k)/10≤1 := by omega
  have kb : (b+(c+k)/10)/10≤1 := by omega
  have qe : (a+(b+(c+k)/10)/10)/10=0 ∨ (a+(b+(c+k)/10)/10)/10=1 := by omega
  have he :
      [a%10+(5+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10]=[x,y,z] := by
    rcases qe with qe|qe
    all_goals simpa [prefixFrame,closing42For668,digits,exitCarry,qe] using hp
  simp only [List.cons.injEq] at he
  exact Prod.ext (by simpa only [C5Backward40To42.frame42,Nat.add_assoc] using he.1)
    (Prod.ext he.2.1 he.2.2.1)

/-- A full three-edge chain to6,6,8 retains four correlated earlier prefixes,
each with the reverse carry of its own actual remaining phase41 word. -/
theorem phases40_41_42_prefix668_full_sources
    (U V W T : List Nat)
    (h40 : Accept closing40For668 U V)
    (h41 : Accept closing41For668 V W)
    (h42 : Accept closing42For668 W (6::6::8::T)) :
    ∃ a b c x y z F G, bounded F ∧ bounded G ∧
      V=x::y::z::G ∧ W=a::b::c::F ∧
      C5Backward40To42.refinedCases a b c x y z (exitCarry G.reverse 0) := by
  obtain ⟨a,b,c,F,hW,bF,ha,hb,hc,ht,hp42⟩ :=
    prefix_three_actual668 closing42For668 W T 6 6 8 (by decide) (by decide) rfl h42
  change exitCarry F.reverse 0≤1 at ht
  have e42 := prefix42_tuple668 a b c (exitCarry F.reverse 0) 6 6 8 ha hb hc ht hp42
  rw [hW] at h41
  obtain ⟨x,y,z,G,hV,bG,hx,hy,hz,hk,hp41⟩ :=
    prefix_three_actual668 closing41For668 V F a b c (by decide) (by decide) rfl h41
  change exitCarry G.reverse 0≤1 at hk
  have e41 := prefix41_tuple668 x y z (exitCarry G.reverse 0) a b c hp41
  have hvbound : exitCarry V.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => h41.1 n (List.mem_reverse.mp hn))
  have hvne : exitCarry V.reverse 0≠0 := by
    intro he
    have hg := h41.2.1
    change (if exitCarry V.reverse 0=0 then false else true)=true at hg
    simp [he] at hg
  have hvone : exitCarry V.reverse 0=1 := by omega
  rw [hV] at hvone
  have gate : (x+(y+(z+exitCarry G.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hvone
  rw [hV] at h40
  obtain ⟨A,B,C,H,hU,bH,hA,hB,hC,hK,hp40⟩ :=
    prefix_three_actual668 closing40For668 U G x y z (by decide) (by decide) rfl h40
  change exitCarry H.reverse 1≤1 at hK
  have e40 := prefix40_tuple668 A B C (exitCarry H.reverse 1) x y z hA hB hC hK hp40
  have refined := C5Backward40To42.phases40_41_42_prefix668_refined
    A B C (exitCarry H.reverse 1) x y z (exitCarry G.reverse 0)
    a b c (exitCarry F.reverse 0)
    hA hB hC hK hx hy hz hk ha hb hc ht e40 gate e41 e42
  exact ⟨a,b,c,x,y,z,F,G,bF,bG,hV,hW,refined⟩

/-- Original-Q form, for every independently indexed lap and arbitrary tails.
No coefficient5, later-phase prefix, width bound or equal-lap assumption is used. -/
theorem first228_phase43_prefix668_earlier_four_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+195)%228)=6::6::8::T) :
    ∃ a b c x y z F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+193)%228)=x::y::z::G ∧
      Q ((76*k.val+194)%228)=a::b::c::F ∧
      C5Backward40To42.refinedCases a b c x y z (exitCarry G.reverse 0) := by
  let s : Nat := (76*k.val+192)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=40 := by dsimp [s]; omega
  have hm1 : (s+1)%76=41 := by dsimp [s]; omega
  have hm2 : (s+2)%76=42 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hr1 : (76*k.val+193)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+194)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+195)%228=s+3 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h40 : Accept closing40For668 (Q s) (Q (s+1)) := by
    simpa only [hm0,table40For668,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have h41 : Accept closing41For668 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table41For668,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have h42 : Accept closing42For668 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table42For668,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have ht' : Q (s+3)=6::6::8::T := by simpa only [hr3] using ht
  rw [ht'] at h42
  simpa only [hr1,hr2] using
    phases40_41_42_prefix668_full_sources (Q s) (Q (s+1)) (Q (s+2)) T h40 h41 h42

#print axioms phases40_41_42_prefix668_full_sources
#print axioms first228_phase43_prefix668_earlier_four_cases
#check "D64B_C5_BACKWARD40TO42_ORIGINAL_Q01_COMPLETE"
end N228ClosingPrefix85
```

### Complete leaf audit log

```text
'N228ClosingPrefix85.C5Backward40To42.phase42_prefix668_sources' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C5Backward40To42.phase41_eight_predecessors' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C5Backward40To42.phase40_avoids_four_prefixes' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C5Backward40To42.phases40_41_42_prefix668_refined' depends on axioms: [propext, Quot.sound]
"D64B_C5_BACKWARD40TO42_SCALAR02_COMPLETE" : String
'N228ClosingPrefix85.phases40_41_42_prefix668_full_sources' depends on axioms: [propext, Classical.choice, Quot.sound]
'N228ClosingPrefix85.first228_phase43_prefix668_earlier_four_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"D64B_C5_BACKWARD40TO42_ORIGINAL_Q01_COMPLETE" : String
```
