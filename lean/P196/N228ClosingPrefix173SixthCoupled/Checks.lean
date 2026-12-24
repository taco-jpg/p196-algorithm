import P196.N228ClosingPrefix173.FifthSix

namespace N228ClosingPrefix173SixthCoupled
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- A finite necessary relation for the three following root coefficients. -/
def allowedRow (w x y : Nat) : Bool :=
  match w,x with
  | 0,0 => decide (y≤17)
  | 0,1 => decide (y=9 ∨ y=18)
  | 0,2 => decide (True)
  | 0,3 => decide (1≤y)
  | 1,4 => decide (y≤17)
  | 1,5 => decide (True)
  | 1,6 => decide (y=0 ∨ y=9)
  | 1,7 => decide (1≤y)
  | 1,8 => decide (y≤2 ∨ y=9)
  | 1,9 => decide (3≤y)
  | 1,10 => decide (y≤4 ∨ y=9)
  | 1,11 => decide (5≤y)
  | 1,12 => decide (y≤6 ∨ y=9)
  | 1,13 => decide (7≤y)
  | 1,14 => decide (y≤9)
  | 1,15 => decide (9≤y)
  | 1,16 => decide (y≤10)
  | 1,17 => decide (11≤y)
  | 1,18 => decide (y≤12)
  | 2,0 => decide (y≤15)
  | 2,1 => decide (y=9 ∨ 16≤y)
  | 2,2 => decide (y≤17)
  | 2,3 => decide (y=9 ∨ y=18)
  | 2,4 => decide (True)
  | 2,5 => decide (1≤y)
  | 10,0 => decide (y≤7)
  | 10,1 => decide (8≤y)
  | 10,2 => decide (y≤9)
  | 10,3 => decide (9≤y)
  | 10,4 => decide (y≤11)
  | 10,5 => decide (y=9 ∨ 12≤y)
  | 10,6 => decide (y≤13)
  | 10,7 => decide (y=9 ∨ 14≤y)
  | 10,8 => decide (y≤15)
  | 10,9 => decide (y=9 ∨ 16≤y)
  | 10,10 => decide (y≤17)
  | 10,11 => decide (y=9 ∨ y=18)
  | 10,12 => decide (True)
  | 10,13 => decide (1≤y)
  | 11,9 => decide (4≤y)
  | 11,14 => decide (y≤17)
  | 11,15 => decide (True)
  | 11,16 => decide (y=0 ∨ y=9)
  | 11,17 => decide (1≤y)
  | 11,18 => decide (y≤2 ∨ y=9)
  | _,_ => false

def Allowed (w x y : Nat) : Prop := y≤18 ∧ allowedRow w x y=true

instance (w x y : Nat) : Decidable (Allowed w x y) :=
  inferInstanceAs (Decidable (y≤18 ∧ allowedRow w x y=true))

def allowedTupleCount : Nat :=
  (([0,1,2,10,11] : List Nat).flatMap fun w =>
    (List.range 19).flatMap fun x =>
      (List.range 19).filterMap fun y =>
        if Allowed w x y then some (w,x,y) else none).length

theorem allowedTupleCount_eq : allowedTupleCount=535 := by
  decide +kernel

/-- Two forbidden port combinations for one shared finite remaining tail. -/
def CoupledPorts (e l f g k hg : Nat) : Prop :=
  ¬ (g=9 ∧ k=0 ∧ hg=0 ∧ (f+(e+l)/10)/10=1) ∧
  ¬ (g=9 ∧ k=1 ∧ hg=1 ∧ (f+(e+l)/10)/10=0)

instance (e l f g k hg : Nat) : Decidable (CoupledPorts e l f g k hg) :=
  inferInstanceAs (Decidable
    (¬ (g=9 ∧ k=0 ∧ hg=0 ∧ (f+(e+l)/10)/10=1) ∧
     ¬ (g=9 ∧ k=1 ∧ hg=1 ∧ (f+(e+l)/10)/10=0)))

def reversePort (w : Nat) : Nat := if w=1 ∨ w=11 then 0 else 1

private def sourceFifth (lo hi : Nat) (i : Fin 2) : Nat :=
  if i.val=0 then lo else hi

private theorem zero_checked :
    ∀ i l : Fin 2, ∀ f g : Fin 19, ∀ k hg : Fin 2,
      let e := sourceFifth 1 10 i
      let s := (f.val+(e+l.val)/10)%10+
        (e+(f.val+(g.val+k.val)/10)/10)%10
      let t := (g.val+(f.val+(e+l.val)/10)/10)%10+
        (f.val+(g.val+k.val)/10)%10
      CoupledPorts e l.val f.val g.val k.val hg.val →
      (s+(t+hg.val)/10)/10=1 →
      Allowed 0 ((s+1)%10+(s+(t+hg.val)/10)%10)
        ((t+(s+1)/10)%10+(t+hg.val)%10) := by
  decide +kernel

private theorem one_checked :
    ∀ i l : Fin 2, ∀ f g : Fin 19, ∀ k hg : Fin 2,
      let e := sourceFifth 2 11 i
      let s := (f.val+(e+l.val)/10)%10+
        (e+(f.val+(g.val+k.val)/10)/10)%10
      let t := (g.val+(f.val+(e+l.val)/10)/10)%10+
        (f.val+(g.val+k.val)/10)%10
      CoupledPorts e l.val f.val g.val k.val hg.val →
      (s+(t+hg.val)/10)/10=0 →
      Allowed 1 ((s+1)%10+(s+(t+hg.val)/10)%10)
        ((t+(s+1)/10)%10+(t+hg.val)%10) := by
  decide +kernel

private theorem two_checked :
    ∀ i l : Fin 2, ∀ f g : Fin 19, ∀ k hg : Fin 2,
      let e := sourceFifth 2 11 i
      let s := (f.val+(e+l.val)/10)%10+
        (e+(f.val+(g.val+k.val)/10)/10)%10
      let t := (g.val+(f.val+(e+l.val)/10)/10)%10+
        (f.val+(g.val+k.val)/10)%10
      CoupledPorts e l.val f.val g.val k.val hg.val →
      (s+(t+hg.val)/10)/10=1 →
      Allowed 2 ((s+1)%10+(s+(t+hg.val)/10)%10)
        ((t+(s+1)/10)%10+(t+hg.val)%10) := by
  decide +kernel

private theorem ten_checked :
    ∀ i l : Fin 2, ∀ f g : Fin 19, ∀ k hg : Fin 2,
      let e := sourceFifth 6 15 i
      let s := (f.val+(e+l.val)/10)%10+
        (e+(f.val+(g.val+k.val)/10)/10)%10
      let t := (g.val+(f.val+(e+l.val)/10)/10)%10+
        (f.val+(g.val+k.val)/10)%10
      CoupledPorts e l.val f.val g.val k.val hg.val →
      (s+(t+hg.val)/10)/10=1 →
      Allowed 10 ((s+1)%10+(s+(t+hg.val)/10)%10)
        ((t+(s+1)/10)%10+(t+hg.val)%10) := by
  decide +kernel

private theorem eleven_checked :
    ∀ i l : Fin 2, ∀ f g : Fin 19, ∀ k hg : Fin 2,
      let e := sourceFifth 7 16 i
      let s := (f.val+(e+l.val)/10)%10+
        (e+(f.val+(g.val+k.val)/10)/10)%10
      let t := (g.val+(f.val+(e+l.val)/10)/10)%10+
        (f.val+(g.val+k.val)/10)%10
      CoupledPorts e l.val f.val g.val k.val hg.val →
      (s+(t+hg.val)/10)/10=0 →
      Allowed 11 ((s+1)%10+(s+(t+hg.val)/10)%10)
        ((t+(s+1)/10)%10+(t+hg.val)%10) := by
  decide +kernel

/-- The shared-tail port constraints strengthen the earlier finite relaxation. -/
theorem sixth_six_relaxation (w e l f g k hg : Nat)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11)
    (he : (w=0 → e=1 ∨ e=10) ∧ (w=1 → e=2 ∨ e=11) ∧
      (w=2 → e=2 ∨ e=11) ∧ (w=10 → e=6 ∨ e=15) ∧
      (w=11 → e=7 ∨ e=16))
    (hl : l≤1) (hf : f≤18) (hgsrc : g≤18) (hk : k≤1) (hh : hg≤1)
    (hports : CoupledPorts e l f g k hg) :
    let s := (f+(e+l)/10)%10+(e+(f+(g+k)/10)/10)%10
    let t := (g+(f+(e+l)/10)/10)%10+(f+(g+k)/10)%10
    (s+(t+hg)/10)/10=reversePort w →
    Allowed w ((s+1)%10+(s+(t+hg)/10)%10)
      ((t+(s+1)/10)%10+(t+hg)%10) := by
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · rcases he.1 rfl with rfl|rfl
    · exact zero_checked ⟨0,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
    · exact zero_checked ⟨1,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
  · rcases he.2.1 rfl with rfl|rfl
    · exact one_checked ⟨0,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
    · exact one_checked ⟨1,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
  · rcases he.2.2.1 rfl with rfl|rfl
    · exact two_checked ⟨0,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
    · exact two_checked ⟨1,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
  · rcases he.2.2.2.1 rfl with rfl|rfl
    · exact ten_checked ⟨0,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
    · exact ten_checked ⟨1,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
  · rcases he.2.2.2.2 rfl with rfl|rfl
    · exact eleven_checked ⟨0,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports
    · exact eleven_checked ⟨1,by decide⟩ ⟨l,by omega⟩
        ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨k,by omega⟩ ⟨hg,by omega⟩ hports

theorem terminal_controls : Allowed 1 7 4 ∧ Allowed 11 17 4 := by
  decide +kernel

#print axioms terminal_controls
#print axioms allowedTupleCount_eq
#print axioms sixth_six_relaxation
end N228ClosingPrefix173SixthCoupled
