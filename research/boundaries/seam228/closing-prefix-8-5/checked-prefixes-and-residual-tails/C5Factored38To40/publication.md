## Checked C5 backward reduction: eight phase39 sources

Lean4.19.0 checked all three fresh modules below with exit0. The two factored finite proofs took16.314477651s and18.857623184s; the original-Q lift took2.234335644s. All5 printed axiom audits are clean. The73 accepted dependency objects and the previously checked C5 base object were reused exactly, with no dependency rebuild.

For the same `Q`, `h : First228 Q` and independent `k : Fin3`, a phase43 prefix `(6,6,8)` forces the actual phase39 prefix, its remaining-tail reverse carry, and phase41 prefix into the following necessary rows:

| Phase39 prefix | Actual remaining-tail carry | Phase41 prefix |
|---|---:|---|
| (15,9,10) |0| (10,2,1) |
| (15,9,12) |1| (10,2,6) |
| (15,14,7) |0| (10,2,6) |
| (11,6,3) |1| (10,6,11) |
| (11,6,8) |0| (10,6,11) |
| (15,11,13) |0| (10,6,11) |
| (13,7,4) |1| (14,12,5) |
| (17,17,9) |0| (14,12,5) |

The proof retains arbitrary bounded remainders, original-word carries and independent laps. These are necessary cases, not realizability witnesses or an exhaustion of every First228 branch. P196 and unrestricted First228 remain unresolved.

The earlier combined source `c04ea850b0e5d9a7081aadb926352a2210e49dc5` had exit-9 after38.208476320s with an empty log and no object; its cause remains UNKNOWN. It was not replayed. This repair splits and factors the finite arguments while preserving all prior theorem types and the complete original-Q lift.

Durable records: outcome `7ca830150fccb50579050113a349dc5c9f933b66`; aggregate result `9b4ec2095f73ae86bc546508cc387a7026d12c4f`; all88 runtime text records `a793af75d4cca4126bc5a83c9588b0e467928567`; exact compressed checked objects `070315803e72117886402b9fc7f50986af78bc96` (SHA25646654ecae2022e0925bf3d11fe641c0da88babc32f99d692569e68d56f2f0178). SOURCE peer `5f8d68c47b2358cb73e7896933378ad13cfa43f9`; runtime peer `58131b74d0a0c66093c69022d0b8ed77a601d43f`.

### P196.N228ClosingPrefix85.C5Phase38NinePrefixExclusion

```lean
import P196.N228ClosingPrefix85.Phase43Prefix668EarlierSources

namespace N228ClosingPrefix85.C5Earlier38To40
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

/-- Actual phase39 is aligned with low inlet0 and high inlet0.
The separate high-prefix gate is retained in every use below. -/
def frame39 (a b c k : Nat) : Nat × Nat × Nat :=
  (a%10+(a+(b+(c+k)/10)/10)%10,
   (b+a/10)%10+(b+(c+k)/10)%10,
   (c+(b+a/10)/10)%10+(c+k)%10)

def after39_40 (a b c k t : Nat) : Nat × Nat × Nat :=
  let q := frame39 a b c k
  C5Backward40To42.frame40 q.1 q.2.1 q.2.2 t

def fourTargets (p : Nat × Nat × Nat) : Prop :=
  p=(10,2,1) ∨ p=(10,2,6) ∨ p=(10,6,11) ∨ p=(14,12,5)

instance (p : Nat × Nat × Nat) : Decidable (fourTargets p) := by
  unfold fourTargets
  infer_instance

/-- Nine triples that cannot be emitted by the first three cells of phase38.
Its prefix formula agrees with phase40; its different last border is
irrelevant only to this necessary prefix statement. -/
def forbidden39 (p : Nat × Nat × Nat) : Prop :=
  p=(11,1,13) ∨ p=(11,1,18) ∨ p=(15,9,14) ∨ p=(15,9,17) ∨
  p=(15,14,4) ∨ p=(15,11,17) ∨ p=(15,16,3) ∨ p=(15,16,7) ∨
  p=(17,17,4)

instance (p : Nat × Nat × Nat) : Decidable (forbidden39 p) := by
  unfold forbidden39
  infer_instance

/-- Correlated phase39 triples, actual remaining-tail reverse carry,
and phase41 target triple. This does not assert that a row extends
to complete words, let alone to a returned cycle. -/
def eightSources (a b c k : Nat) (p : Nat × Nat × Nat) : Prop :=
  (a=15 ∧ b=9 ∧ c=10 ∧ k=0 ∧ p=(10,2,1)) ∨
  (a=15 ∧ b=9 ∧ c=12 ∧ k=1 ∧ p=(10,2,6)) ∨
  (a=15 ∧ b=14 ∧ c=7 ∧ k=0 ∧ p=(10,2,6)) ∨
  (a=11 ∧ b=6 ∧ c=3 ∧ k=1 ∧ p=(10,6,11)) ∨
  (a=11 ∧ b=6 ∧ c=8 ∧ k=0 ∧ p=(10,6,11)) ∨
  (a=15 ∧ b=11 ∧ c=13 ∧ k=0 ∧ p=(10,6,11)) ∨
  (a=13 ∧ b=7 ∧ c=4 ∧ k=1 ∧ p=(14,12,5)) ∨
  (a=17 ∧ b=17 ∧ c=9 ∧ k=0 ∧ p=(14,12,5))

instance (a b c k : Nat) (p : Nat × Nat × Nat) :
    Decidable (eightSources a b c k p) := by
  unfold eightSources
  infer_instance


private def avoidHead (i : Fin 5) : Nat :=
  if i.val=0 then 3 else if i.val=1 then 7 else if i.val=2 then 12
  else if i.val=3 then 16 else 18

private theorem forbidden39_head (p : Nat × Nat × Nat) (h : forbidden39 p) :
    p.1=11 ∨ p.1=15 ∨ p.1=17 := by
  unfold forbidden39 at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

private theorem forbidden_source_head (a e : Nat) (ha : a≤18) (he : e≤1)
    (hh : (a+1)%10+7+(a+e)/10=11 ∨
          (a+1)%10+7+(a+e)/10=15 ∨
          (a+1)%10+7+(a+e)/10=17) :
    a=3 ∨ a=7 ∨ a=12 ∨ a=16 ∨ a=18 := by
  have hf : ∀ a : Fin 19, ∀ e : Fin 2,
      (a.val+1)%10+7+(a.val+e.val)/10=11 ∨
      (a.val+1)%10+7+(a.val+e.val)/10=15 ∨
      (a.val+1)%10+7+(a.val+e.val)/10=17 →
      a.val=3 ∨ a.val=7 ∨ a.val=12 ∨ a.val=16 ∨ a.val=18 := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨e,by omega⟩ hh

/-- Same universal theorem as the interrupted source; the finite body is
factored into38 head cases and5*19^2*2=3610 remaining tuples. -/
theorem phase38_avoids_nine_prefixes
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    ¬forbidden39 (C5Backward40To42.frame40 a b c k) := by
  intro hbad
  have hk1 : (c+k)/10≤1 := by omega
  have he : (b+(c+k)/10)/10≤1 := by omega
  have hh := forbidden39_head (C5Backward40To42.frame40 a b c k) hbad
  have ah := forbidden_source_head a ((b+(c+k)/10)/10) ha he
    (by simpa only [C5Backward40To42.frame40] using hh)
  have hf : ∀ i : Fin 5, ∀ b c : Fin 19, ∀ k : Fin 2,
      ¬forbidden39 (C5Backward40To42.frame40 (avoidHead i) b.val c.val k.val) := by
    decide +kernel
  rcases ah with rfl|rfl|rfl|rfl|rfl
  · exact hf 0 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hbad
  · exact hf 1 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hbad
  · exact hf 2 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hbad
  · exact hf 3 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hbad
  · exact hf 4 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ hbad

#print axioms phase38_avoids_nine_prefixes

#check "D64B_C5_PHASE38_FACTORED01_COMPLETE"
end N228ClosingPrefix85.C5Earlier38To40
```

### P196.N228ClosingPrefix85.Phase43Prefix668Phase39Scalars

```lean
import P196.N228ClosingPrefix85.C5Phase38NinePrefixExclusion

namespace N228ClosingPrefix85.C5Earlier38To40
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

private def predecessorHead (i : Fin 4) : Nat :=
  if i.val=0 then 11 else if i.val=1 then 13 else if i.val=2 then 15 else 17

private def afterHead (a e q : Nat) : Nat :=
  let A := a%10+(a+e)%10
  (A+1)%10+7+(A+q)/10

private theorem fourTargets_head (p : Nat × Nat × Nat) (h : fourTargets p) :
    p.1=10 ∨ p.1=14 := by
  unfold fourTargets at h
  rcases h with rfl|rfl|rfl|rfl
  all_goals decide

private theorem predecessor_head_gate (a e q : Nat)
    (ha : a≤18) (he : e≤1) (hq : q≤1)
    (hg : (a+e)/10=1) (hh : afterHead a e q=10 ∨ afterHead a e q=14) :
    a=11 ∨ a=13 ∨ a=15 ∨ a=17 := by
  have hf : ∀ a : Fin 19, ∀ e q : Fin 2,
      (a.val+e.val)/10=1 →
      (afterHead a.val e.val q.val=10 ∨ afterHead a.val e.val q.val=14) →
      a.val=11 ∨ a.val=13 ∨ a.val=15 ∨ a.val=17 := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨e,by omega⟩ ⟨q,by omega⟩ hg hh

private theorem predecessor_source_head (a b c k t : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) (ht : t≤1)
    (hgate : (a+(b+(c+k)/10)/10)/10=1)
    (hout : fourTargets (after39_40 a b c k t)) :
    a=11 ∨ a=13 ∨ a=15 ∨ a=17 := by
  let e := (b+(c+k)/10)/10
  let q := ((frame39 a b c k).2.1+((frame39 a b c k).2.2+t)/10)/10
  have hk1 : (c+k)/10≤1 := by omega
  have he : e≤1 := by dsimp [e]; omega
  have hmidb : (frame39 a b c k).2.1≤18 := by dsimp [frame39]; omega
  have hmidc : (frame39 a b c k).2.2≤18 := by dsimp [frame39]; omega
  have hq1 : ((frame39 a b c k).2.2+t)/10≤1 := by omega
  have hq : q≤1 := by dsimp [q]; omega
  have hh := fourTargets_head (after39_40 a b c k t) hout
  have eh : afterHead a e q=(after39_40 a b c k t).1 := by rfl
  rw [←eh] at hh
  exact predecessor_head_gate a e q ha he hq hgate hh

/-- Same universal theorem as the interrupted source. A76-case head gate
reduces the remaining finite body to4*19^2*2^2=5776 tuples. -/
theorem phases39_40_eight_predecessors
    (a b c k t : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) (ht : t≤1)
    (hgate : (a+(b+(c+k)/10)/10)/10=1)
    (havoid : ¬forbidden39 (a,b,c))
    (hout : fourTargets (after39_40 a b c k t)) :
    eightSources a b c k (after39_40 a b c k t) := by
  have ah := predecessor_source_head a b c k t ha hb hc hk ht hgate hout
  have hf : ∀ i : Fin 4, ∀ b c : Fin 19, ∀ k t : Fin 2,
      (predecessorHead i+(b.val+(c.val+k.val)/10)/10)/10=1 →
      ¬forbidden39 (predecessorHead i,b.val,c.val) →
      fourTargets (after39_40 (predecessorHead i) b.val c.val k.val t.val) →
      eightSources (predecessorHead i) b.val c.val k.val
        (after39_40 (predecessorHead i) b.val c.val k.val t.val) := by
    decide +kernel
  rcases ah with rfl|rfl|rfl|rfl
  · exact hf 0 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ ⟨t,by omega⟩ hgate havoid hout
  · exact hf 1 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ ⟨t,by omega⟩ hgate havoid hout
  · exact hf 2 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ ⟨t,by omega⟩ hgate havoid hout
  · exact hf 3 ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ ⟨t,by omega⟩ hgate havoid hout

#print axioms phases39_40_eight_predecessors

/-- Three consecutive prefix equations give the correlated eight-row
necessity. An original-Q lift must still bind every scalar carry to its tail. -/
theorem phases38_39_40_eight_sources
    (A B C K a b c k t : Nat) (p : Nat × Nat × Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hK : K≤1)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) (ht : t≤1)
    (h38 : C5Backward40To42.frame40 A B C K=(a,b,c))
    (hgate : (a+(b+(c+k)/10)/10)/10=1)
    (h3940 : after39_40 a b c k t=p)
    (hout : fourTargets p) : eightSources a b c k p := by
  have havoid := phase38_avoids_nine_prefixes A B C K hA hB hC hK
  rw [h38] at havoid
  have target : fourTargets (after39_40 a b c k t) := by
    rw [h3940]
    exact hout
  have result := phases39_40_eight_predecessors a b c k t
    ha hb hc hk ht hgate havoid target
  simpa only [h3940] using result

#print axioms phases38_39_40_eight_sources
#check "D64B_C5_PHASE39_FACTORED01_COMPLETE"
end N228ClosingPrefix85.C5Earlier38To40
```

### P196.N228ClosingPrefix85.Phase43Prefix668Phase39Sources

```lean
import P196.N228ClosingPrefix85.Phase43Prefix668Phase39Scalars

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing38Earlier668 : LiteralBridge.Frame :=
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[5]⟩
def closing39Earlier668 : LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩
private theorem table38Earlier668 : tableFrame 38=closing38Earlier668 := rfl
private theorem table39Earlier668 : tableFrame 39=closing39Earlier668 := rfl
private theorem table40Earlier668 : tableFrame 40=closing40For668 := rfl

private theorem earlier668_prefix_three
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

private theorem earlier668_prefix40_tuple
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


private theorem earlier668_prefix39_tuple
    (a b c k x y z : Nat)
    (hp : prefixFrame closing39Earlier668 [a,b,c] k=[x,y,z]) :
    C5Earlier38To40.frame39 a b c k=(x,y,z) := by
  have he :
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10]=[x,y,z] := by
    simpa [prefixFrame,closing39Earlier668,digits,exitCarry] using hp
  simp only [List.cons.injEq] at he
  exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2.1)

/-- Full-word necessity for actual38/39/40, keeping each carry attached
to the actual remaining source tail and retaining the phase39 high gate. -/
theorem phases38_39_40_four_targets_full_sources
    (A B C T : List Nat) (x y z : Nat)
    (h38 : Accept closing38Earlier668 A B)
    (h39 : Accept closing39Earlier668 B C)
    (h40 : Accept closing40For668 C (x::y::z::T))
    (hout : C5Earlier38To40.fourTargets (x,y,z)) :
    ∃ a b c F, bounded F ∧ B=a::b::c::F ∧
      C5Earlier38To40.eightSources a b c (exitCarry F.reverse 0) (x,y,z) := by
  obtain ⟨u,v,w,H,hC,bH,hu,hv,hw,ht,hp40⟩ :=
    earlier668_prefix_three closing40For668 C T x y z
      (by decide) (by decide) rfl h40
  change exitCarry H.reverse 1≤1 at ht
  have e40 := earlier668_prefix40_tuple u v w (exitCarry H.reverse 1)
    x y z hu hv hw ht hp40
  rw [hC] at h39
  obtain ⟨a,b,c,F,hB,bF,ha,hb,hc,hk,hp39⟩ :=
    earlier668_prefix_three closing39Earlier668 B H u v w
      (by decide) (by decide) rfl h39
  change exitCarry F.reverse 0≤1 at hk
  have e39 := earlier668_prefix39_tuple a b c (exitCarry F.reverse 0)
    u v w hp39
  have hbound : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun n hn => h39.1 n (List.mem_reverse.mp hn))
  have hnonzero : exitCarry B.reverse 0≠0 := by
    intro he
    have hg := h39.2.1
    change (if exitCarry B.reverse 0=0 then false else true)=true at hg
    simp [he] at hg
  have hone : exitCarry B.reverse 0=1 := by omega
  rw [hB] at hone
  have hgate : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hone
  rw [hB] at h38
  obtain ⟨i,j,l,J,hA,bJ,hi,hj,hl,hK,hp38⟩ :=
    earlier668_prefix_three closing38Earlier668 A F a b c
      (by decide) (by decide) rfl h38
  change exitCarry J.reverse 1≤1 at hK
  change prefixFrame closing40For668 [i,j,l] (exitCarry J.reverse 1)=[a,b,c] at hp38
  have e38 := earlier668_prefix40_tuple i j l (exitCarry J.reverse 1)
    a b c hi hj hl hK hp38
  have h3940 : C5Earlier38To40.after39_40 a b c
      (exitCarry F.reverse 0) (exitCarry H.reverse 1)=(x,y,z) := by
    unfold C5Earlier38To40.after39_40
    rw [e39]
    exact e40
  have rows := C5Earlier38To40.phases38_39_40_eight_sources
    i j l (exitCarry J.reverse 1) a b c (exitCarry F.reverse 0)
    (exitCarry H.reverse 1) (x,y,z)
    hi hj hl hK ha hb hc hk ht e38 hgate h3940 hout
  exact ⟨a,b,c,F,bF,hB,rows⟩

/-- Earlier necessity for the same original-Q phase43prefix668, every
independent lap and arbitrary finite tails. All three earlier edge checks
come from that same First228 hypothesis. This is not a cycle existence claim. -/
theorem first228_phase43_prefix668_phase39_eight_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+195)%228)=6::6::8::T) :
    ∃ a b c x y z F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+191)%228)=a::b::c::F ∧
      Q ((76*k.val+193)%228)=x::y::z::G ∧
      C5Earlier38To40.eightSources a b c (exitCarry F.reverse 0) (x,y,z) := by
  obtain ⟨a42,b42,c42,x,y,z,F42,G,bF42,bG,h41word,h42word,cases41⟩ :=
    first228_phase43_prefix668_earlier_four_cases Q h k T ht
  have targets : C5Earlier38To40.fourTargets (x,y,z) := by
    rcases cases41 with hc|hc|hc|hc
    all_goals
      rcases hc with ⟨_,_,_,hx,hy,hz,_⟩
      simp [C5Earlier38To40.fourTargets,hx,hy,hz]
  let s : Nat := (76*k.val+190)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=38 := by dsimp [s]; omega
  have hm1 : (s+1)%76=39 := by dsimp [s]; omega
  have hm2 : (s+2)%76=40 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hr1 : (76*k.val+191)%228=s+1 := by dsimp [s]; omega
  have hr3 : (76*k.val+193)%228=s+3 := by dsimp [s]; omega
  have literal := (literal_first228_iff_original Q).mpr h
  have h38 : Accept closing38Earlier668 (Q s) (Q (s+1)) := by
    simpa only [hm0,table38Earlier668,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using literal s hs
  have h39 : Accept closing39Earlier668 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table39Earlier668,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using literal (s+1) hs1
  have h40 : Accept closing40For668 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table40Earlier668,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using literal (s+2) hs2
  have h41word' : Q (s+3)=x::y::z::G := by
    simpa only [hr3] using h41word
  rw [h41word'] at h40
  obtain ⟨a,b,c,F,bF,hF,rows⟩ :=
    phases38_39_40_four_targets_full_sources (Q s) (Q (s+1)) (Q (s+2))
      G x y z h38 h39 h40 targets
  refine ⟨a,b,c,x,y,z,F,G,bF,bG,?_,h41word,rows⟩
  simpa only [hr1] using hF

#print axioms phases38_39_40_four_targets_full_sources
#print axioms first228_phase43_prefix668_phase39_eight_sources
#check "D64B_C5_EARLIER38TO40_ORIGINAL_Q01_COMPLETE"
end N228ClosingPrefix85
```

## Complete fresh compiler logs

### 075_P196.N228ClosingPrefix85.C5Phase38NinePrefixExclusion.log

```text
'N228ClosingPrefix85.C5Earlier38To40.phase38_avoids_nine_prefixes' depends on axioms: [propext, Quot.sound]
"D64B_C5_PHASE38_FACTORED01_COMPLETE" : String
```

### 076_P196.N228ClosingPrefix85.Phase43Prefix668Phase39Scalars.log

```text
'N228ClosingPrefix85.C5Earlier38To40.phases39_40_eight_predecessors' depends on axioms: [propext, Quot.sound]
'N228ClosingPrefix85.C5Earlier38To40.phases38_39_40_eight_sources' depends on axioms: [propext, Quot.sound]
"D64B_C5_PHASE39_FACTORED01_COMPLETE" : String
```

### 077_P196.N228ClosingPrefix85.Phase43Prefix668Phase39Sources.log

```text
'N228ClosingPrefix85.phases38_39_40_four_targets_full_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'N228ClosingPrefix85.first228_phase43_prefix668_phase39_eight_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"D64B_C5_EARLIER38TO40_ORIGINAL_Q01_COMPLETE" : String
```
