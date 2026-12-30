import P196.Boundaries.UniformCaps.NeutralNineCap.FrontierZeroCycle
import P196.Boundaries.UniformCaps.UniformCapGluing.First228
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Core

/-! The concrete eight-cell alternating bulk under the original physical
frame clock and target crops. The interface conclusion is conditional on
two complete accepted caps; no such cap is constructed here.
-/
namespace NeutralNineCap.EightBulkRotation

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.FrontierZeroCycle

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def phase (t : Nat) : Nat := t%304
def shift (t : Nat) : Nat := (10*phase t/76)%8
def next (t : Nat) : Nat := (t+1)%304

def word (t : Nat) : List Nat :=
  (if phase t%2=0 then eightEven else eightOdd).rotateLeft (shift t)

def lowIn (t : Nat) : Nat :=
  (if phase t%2=0 then [1,0,1,0,0,0,1,1] else [0,1,0,1,1,1,0,0]).getD (shift t) 0

def highIn (t : Nat) : Nat :=
  (if phase t%2=0 then [0,1,0,0,0,1,1,0] else [1,0,1,1,1,0,0,0]).getD (shift t) 0

def lowWord (t : Nat) : List Nat := digits (word t) (lowIn t)
def highWord (t : Nat) : List Nat := (digits (word t).reverse (highIn t)).reverse
def lowB (t : Nat) : Nat := (lowWord t).headD 0
def highB (t : Nat) : Nat := (highWord t).headD 0
def highA (t : Nat) : Nat := (highWord t).getLast?.getD 0
def vFirst (t : Nat) : Nat := (word (next t)).headD 0
def vPrev (t : Nat) : Nat := (word (next t)).getLast?.getD 0

def interiorOutput (t : Nat) : List Nat :=
  List.zipWith (·+·) (lowWord t)
    (if (tableFrame (t%76)).highLeft0.length=0 then highWord t
     else highA t::(highWord t).dropLast)

/- The finite normalizer tables are indexed only by the16 distinct
parity/rotation pairs. The304 physical clock schedule reuses these facts. -/
private def tile (p r : Nat) : List Nat :=
  (if p=0 then eightEven else eightOdd).rotateLeft r
private def tileLowIn (p r : Nat) : Nat :=
  (if p=0 then [1,0,1,0,0,0,1,1] else [0,1,0,1,1,1,0,0]).getD r 0
private def tileHighIn (p r : Nat) : Nat :=
  (if p=0 then [0,1,0,0,0,1,1,0] else [1,0,1,1,1,0,0,0]).getD r 0
private def tileLowWord (p r : Nat) : List Nat := digits (tile p r) (tileLowIn p r)
private def tileHighWord (p r : Nat) : List Nat :=
  (digits (tile p r).reverse (tileHighIn p r)).reverse
private def tileOutput (p r : Nat) : List Nat :=
  List.zipWith (·+·) (tileLowWord p r)
    (if 1-p=0 then tileHighWord p r
     else (tileHighWord p r).getLast?.getD 0::(tileHighWord p r).dropLast)

private theorem port_table : ∀ p : Fin 2, ∀ r : Fin 8,
    (tile p.val r.val).length=8 ∧ tileLowIn p.val r.val≤1 ∧
    tileHighIn p.val r.val≤1 ∧
    (∀ x ∈ tile p.val r.val, x≤18) ∧
    (∀ c : Fin 2,
      exitCarry (tile p.val r.val) c.val=tileLowIn p.val r.val ∧
      exitCarry (tile p.val r.val).reverse c.val=tileHighIn p.val r.val ∧
      (digits (tile p.val r.val).reverse c.val).reverse=
        (tileHighWord p.val r.val).headD 0::
          ((digits (tile p.val r.val).reverse c.val).reverse).tail) ∧
    tileLowWord p.val r.val=(tileLowWord p.val r.val).headD 0::
      (tileLowWord p.val r.val).tail ∧
    tileHighWord p.val r.val=(tileHighWord p.val r.val).dropLast++
      [(tileHighWord p.val r.val).getLast?.getD 0] ∧
    tile p.val r.val=(tile p.val r.val).headD 0::(tile p.val r.val).tail := by
  decide +kernel

private theorem port_facts (t : Nat) :
    (word t).length=8 ∧ lowIn t≤1 ∧ highIn t≤1 ∧
    (∀ x ∈ word t, x≤18) ∧
    (∀ c : Fin 2,
      exitCarry (word t) c.val=lowIn t ∧
      exitCarry (word t).reverse c.val=highIn t ∧
      (digits (word t).reverse c.val).reverse=
        highB t::((digits (word t).reverse c.val).reverse).tail) ∧
    lowWord t=lowB t::(lowWord t).tail ∧
    highWord t=(highWord t).dropLast++[highA t] ∧
    word t=(word t).headD 0::(word t).tail := by
  let p : Fin 2 := ⟨phase t%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t,Nat.mod_lt _ (by decide)⟩
  simpa only [tile,tileLowIn,tileHighIn,tileLowWord,tileHighWord,
    word,lowIn,highIn,lowWord,highWord,lowB,highB,highA,p,r] using port_table p r

private theorem step_table : ∀ p : Fin 2, ∀ r : Fin 8, ∀ m : Fin 2,
    (tileOutput p.val r.val).rotateLeft m.val=
      tile (1-p.val) ((r.val+m.val)%8) ∧
    (tileLowWord p.val r.val).headD 0+
      (if 1-p.val=0 then (tileHighWord p.val r.val).headD 0
       else (tileHighWord p.val r.val).getLast?.getD 0)=
      (if m.val=0 then (tile (1-p.val) ((r.val+m.val)%8)).headD 0
       else (tile (1-p.val) ((r.val+m.val)%8)).getLast?.getD 0) := by
  decide +kernel

/-- Only natural-number scheduling is checked across the304 physical steps;
normalization facts are shared through the16 port and32 crop cases above. -/
private theorem schedule_table : ∀ t : Fin 304,
    phase (next t.val)%2=1-phase t.val%2 ∧
    shift (next t.val)=(shift t.val+(tableFrame (t.val%76)).targetLeft.length)%8 ∧
    (tableFrame (t.val%76)).highLeft0.length=1-phase t.val%2 ∧
    (tableFrame (t.val%76)).targetLeft.length<2 := by
  decide +kernel

private theorem next_word (t : Fin 304) :
    word (next t.val)=tile (1-phase t.val%2)
      ((shift t.val+(tableFrame (t.val%76)).targetLeft.length)%8) := by
  unfold word
  rw [(schedule_table t).1,(schedule_table t).2.1]
  rfl

private theorem step_facts (t : Fin 304) :
    (interiorOutput t.val).rotateLeft (tableFrame (t.val%76)).targetLeft.length=
      word (next t.val) ∧
    lowB t.val+(if (tableFrame (t.val%76)).highLeft0.length=0 then highB t.val else highA t.val)=
      (if (tableFrame (t.val%76)).targetLeft.length=0 then vFirst t.val else vPrev t.val) := by
  let p : Fin 2 := ⟨phase t.val%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t.val,Nat.mod_lt _ (by decide)⟩
  let m : Fin 2 := ⟨(tableFrame (t.val%76)).targetLeft.length,(schedule_table t).2.2.2⟩
  have h := step_table p r m
  change (tileOutput (phase t.val%2) (shift t.val)).rotateLeft
      (tableFrame (t.val%76)).targetLeft.length=
      tile (1-phase t.val%2) ((shift t.val+(tableFrame (t.val%76)).targetLeft.length)%8) ∧
    (tileLowWord (phase t.val%2) (shift t.val)).headD 0+
      (if 1-phase t.val%2=0 then (tileHighWord (phase t.val%2) (shift t.val)).headD 0
       else (tileHighWord (phase t.val%2) (shift t.val)).getLast?.getD 0)=
      (if (tableFrame (t.val%76)).targetLeft.length=0 then
        (tile (1-phase t.val%2) ((shift t.val+(tableFrame (t.val%76)).targetLeft.length)%8)).headD 0
       else (tile (1-phase t.val%2) ((shift t.val+(tableFrame (t.val%76)).targetLeft.length)%8)).getLast?.getD 0) at h
  rw [← next_word t] at h
  simpa only [interiorOutput,lowB,highB,highA,vFirst,vPrev,lowWord,highWord,
    lowIn,highIn,word,tileOutput,tileLowWord,tileHighWord,tile,tileLowIn,tileHighIn,
    (schedule_table t).2.2.1] using h

/-- The clock and every target crop have been retained, including303→0.
This is a bulk interior statement, not acceptance at a physical exterior. -/
theorem original_bulk_step (t : Fin 304) :
    (interiorOutput t.val).rotateLeft (tableFrame (t.val%76)).targetLeft.length=
      word (next t.val) := (step_facts t).1

theorem original_boundary_coefficient (t : Fin 304) :
    lowB t.val+(if (tableFrame (t.val%76)).highLeft0.length=0 then highB t.val else highA t.val)=
      (if (tableFrame (t.val%76)).targetLeft.length=0 then vFirst t.val else vPrev t.val) :=
  (step_facts t).2

/-- The low bulk port used by the full physical right-cap frame is binary. -/
theorem low_in_le (t : Nat) : lowIn t≤1 := (port_facts t).2.1

/-- The full reverse scan through any bounded physical suffix resets to the
actual bulk port; the incoming exterior bit remains arbitrary and binary. -/
theorem right_collar_high_exit (t : Nat) (R : List Nat) (b : Nat)
    (hR : bounded R) (hb : b≤1) :
    exitCarry (word t++R).reverse b=highIn t := by
  have hRr : bounded R.reverse := by simpa only [bounded,List.mem_reverse] using hR
  have he := exit_bound R.reverse b hb hRr
  rw [List.reverse_append,exit_append]
  exact ((port_facts t).2.2.2.2.1 ⟨exitCarry R.reverse b,by omega⟩).2.1

theorem whole_lap_returns :
    shift 76=2 ∧ shift 152=4 ∧ shift 228=6 ∧ shift 304=0 ∧
    word 76≠word 0 ∧ word 152≠word 0 ∧ word 228≠word 0 ∧ word 304=word 0 := by
  decide +kernel

theorem spatial_eight_primitive : ∀ r : Fin 8, r.val≠0 →
    eightEven.rotateLeft r.val≠eightEven := by decide +kernel

private theorem collar_interfaces (f : CapFrame) (P R : List Nat) (t : Fin 304)
    (hf : Shape f) (hP : bounded P) (hR : bounded R) :
    exitCarry (P++word t.val) f.lowIn=lowIn t.val ∧
    exitCarry (word t.val++R).reverse f.highIn=highIn t.val ∧
    (∃ D, digits (word t.val++R) (lowIn t.val)=lowB t.val::D) ∧
    (∃ D, (digits (word t.val++R).reverse f.highIn).reverse=highB t.val::D) ∧
    (∃ D, (digits (P++word t.val).reverse (highIn t.val)).reverse=D++[highA t.val]) := by
  obtain ⟨_,_,_,_,hports,hlo,hhi,_⟩ := port_facts t.val
  have hbP := exit_bound P f.lowIn hf.lowIn hP
  have hRr : bounded R.reverse := by simpa only [bounded,List.mem_reverse] using hR
  have hbR := exit_bound R.reverse f.highIn hf.highIn hRr
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [exit_append]
    exact (hports ⟨exitCarry P f.lowIn,by omega⟩).1
  · rw [List.reverse_append,exit_append]
    exact (hports ⟨exitCarry R.reverse f.highIn,by omega⟩).2.1
  · rw [digits_append]
    change ∃ D, lowWord t.val++_=lowB t.val::D
    rw [hlo]
    exact ⟨_,rfl⟩
  · simp only [List.reverse_append,digits_append,List.reverse_append]
    have hhead := (hports ⟨exitCarry R.reverse f.highIn,by omega⟩).2.2
    rw [hhead]
    exact ⟨_,rfl⟩
  · simp only [List.reverse_append,digits_append,List.reverse_append]
    change ∃ D, _++highWord t.val=D++[highA t.val]
    rw [hhi]
    exact ⟨_,(List.append_assoc _ _ _).symm⟩

def leftFrameAt (t : Nat) : CapFrame :=
  PeriodicCapGluing.leftFrame (tableFrame (t%76))
    (highIn t) (lowB t) (highB t) (vFirst t)

def rightFrameAt (t : Nat) : CapFrame :=
  PeriodicCapGluing.rightFrame (tableFrame (t%76))
    (lowIn t) (highA t) (vPrev t)

/-- Concrete use of the already proved generic factorization. All ports
come from the actual eight-cell normalizers, and every physical guard in
the original frame remains in one of the two complete cap checks. -/
theorem collar_accept_iff (t : Fin 304) (P R P' R' : List Nat)
    (hP : bounded P) (hR : bounded R) (hlen : P.length=P'.length) :
    Accept (tableFrame (t.val%76))
      ((P++word t.val)++(word t.val++R))
      ((P'++word (next t.val))++(word (next t.val)++R')) ↔
    Accept (leftFrameAt t.val) (P++word t.val) (P'++word (next t.val)) ∧
    Accept (rightFrameAt t.val) (word t.val++R) (word (next t.val)++R') := by
  have hf := table_shape (t.val%76) (Nat.mod_lt _ (by decide))
  obtain ⟨hA,hB,hDR,hHR,hHL⟩ := collar_interfaces _ P R t hf hP hR
  have hW := (port_facts t.val).1
  have hZ := (port_facts (next t.val)).1
  have hnext : word (next t.val)=vFirst t.val::(word (next t.val)).tail :=
    (port_facts (next t.val)).2.2.2.2.2.2.2
  have hZB : ∃ Z, word (next t.val)++R'=vFirst t.val::Z := by
    rw [hnext]
    exact ⟨_,rfl⟩
  exact PeriodicCapGluing.accept_iff (tableFrame (t.val%76))
    (P++word t.val) (word t.val++R) (P'++word (next t.val)) (word (next t.val)++R')
    (lowIn t.val) (highIn t.val) (lowB t.val) (highB t.val) (highA t.val)
    (vFirst t.val) (vPrev t.val) hf.highLeft hf.highRight hf.highSum hf.targetSum
    hA hB hDR hHR hHL hZB
    (by simp only [List.length_append,hW,hZ,hlen]) (original_boundary_coefficient t)

#print axioms original_bulk_step
#print axioms original_boundary_coefficient
#print axioms whole_lap_returns
#print axioms spatial_eight_primitive
#print axioms low_in_le
#print axioms right_collar_high_exit
#print axioms collar_accept_iff
end NeutralNineCap.EightBulkRotation
