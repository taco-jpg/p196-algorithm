import Std
namespace Fusion196.Run22FlatCap

abbrev Port := Bool × Bool
def bit (b : Bool) : Nat := if b then 1 else 0
def p00 : Port := (false,false)
def p01 : Port := (false,true)
def p10 : Port := (true,false)
def p11 : Port := (true,true)
def ports : List Port := [p00,p01,p10,p11]

theorem mem_ports (p : Port) : p ∈ ports := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- The exact same-width paired-column equations. -/
def legal (p : Port) (v : Nat) (s : Port) (r : Nat) : Prop :=
  (r + bit p.1)/10 = bit s.1 ∧
  (r + bit s.2)/10 = bit p.2 ∧
  2*r + bit p.1 + bit s.2 = v + 10*(bit p.2 + bit s.1)

instance (p : Port) (v : Nat) (s : Port) (r : Nat) :
    Decidable (legal p v s r) := by unfold legal; infer_instance

def advance (ps : List Port) (v : Nat) : List Port :=
  ports.filter (fun s => ps.any (fun p =>
    (List.range 19).any (fun r => decide (legal p v s r))))

def run : List Nat → List Port → List Port
  | [], ps => ps
  | v::w, ps => run w (advance ps v)

theorem actual_edge_mem {p s : Port} {v r : Nat} {ps : List Port}
    (hp : p ∈ ps) (hr : r < 19) (he : legal p v s r) :
    s ∈ advance ps v := by
  apply List.mem_filter.mpr
  refine ⟨mem_ports s, List.any_eq_true.mpr ?_⟩
  refine ⟨p,hp,List.any_eq_true.mpr ?_⟩
  exact ⟨r,List.mem_range.mpr hr,decide_eq_true he⟩

inductive ActualPath : List Nat → Port → Port → Prop where
  | nil (p : Port) : ActualPath [] p p
  | cons {w : List Nat} {p s t : Port} {v r : Nat}
      (hr : r < 19) (he : legal p v s r)
      (tail : ActualPath w s t) : ActualPath (v::w) p t

theorem actual_path_mem {w : List Nat} {p t : Port}
    (h : ActualPath w p t) {ps : List Port} (hp : p ∈ ps) :
    t ∈ run w ps := by
  induction h generalizing ps with
  | nil _ => exact hp
  | cons hr he tail ih =>
      exact ih (actual_edge_mem hp hr he)

theorem run_append (a b : List Nat) (ps : List Port) :
    run (a ++ b) ps = run b (run a ps) := by
  induction a generalizing ps with
  | nil => rfl
  | cons _ _ ih => simp [run,ih]

def rep (w : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => w ++ rep w k

theorem repeat_fixed (w : List Nat) (ps : List Port)
    (h : run w ps = ps) (k : Nat) : run (rep w k) ps = ps := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep,run_append,h,ih]

def outer : List Nat := [10,8,12,6,10,10,9,6,10,8,12,6]
def entry : List Nat := [10,12,10,14]
def hi : List Nat := [10,2,10,14,10,14]
def middle : List Nat := [10,3,2]
def lo : List Nat := [1,2,1,2,4,2]
def exit : List Nat := [1,2,3,2]
def cap : List Nat := [0,0,7,2,0,3,5,2,0]

theorem prefix_port : run outer [p00] = [p10] := by decide
theorem entry_port : run entry [p10] = [p10] := by decide
theorem high_pump : run hi [p10] = [p10] := by decide
theorem middle_port : run middle [p10] = [p11] := by decide
theorem low_pump : run lo [p11] = [p11] := by decide
theorem exit_port : run exit [p11] = [p11] := by decide
theorem cap_empty : run cap ports = [] := by decide
theorem cap_from11 : run cap [p11] = [] := by decide

/-- No flat inverse can pass the fixed cap, from any incoming binary carry pair. -/
theorem universal_cap (p t : Port) : ¬ ActualPath cap p t := by
  intro h
  have hm := actual_path_mem h (mem_ports p)
  rw [cap_empty] at hm
  exact List.not_mem_nil hm

def entrance (k : Nat) : List Nat :=
  outer ++ entry ++ rep hi k ++ middle ++ rep lo k ++ exit ++ cap

/-- The actual Run22 high/low stock pumps do not affect flat-cap rejection. -/
theorem all_pumps_empty (k : Nat) : run (entrance k) [p00] = [] := by
  simp only [entrance,run_append,prefix_port,entry_port,
    repeat_fixed hi [p10] high_pump k,middle_port,
    repeat_fixed lo [p11] low_pump k,exit_port,cap_from11]

theorem no_flat_entrance (k : Nat) (t : Port) :
    ¬ ActualPath (entrance k) p00 t := by
  intro h
  have hm := actual_path_mem h (ps := [p00]) (by simp)
  rw [all_pumps_empty] at hm
  exact List.not_mem_nil hm

theorem entrance_length (k : Nat) : (entrance k).length = 31 + 12*k + 1 := by
  have hrep (w : List Nat) (j : Nat) : (rep w j).length = w.length*j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [rep,ih,Nat.mul_succ,Nat.add_comm]
  simp [entrance,hrep,outer,entry,hi,middle,lo,exit,cap]
  omega

/-- Run22 parameter positions: s=38+12k, L=3s-2. The cap ends strictly
    before the real half-width, with no overlap of q=(1+x^(s+1))p. -/
theorem cap_position (k : Nat) :
    let s := 38+12*k
    let L := 3*s-2
    (entrance k).length = s-6 ∧ s-7 < L/2 ∧ s-7 < s+1 := by
  dsimp
  rw [entrance_length]
  omega

#print axioms cap_position
#print axioms actual_edge_mem
#print axioms actual_path_mem
#print axioms run_append
#print axioms repeat_fixed
#print axioms universal_cap
#print axioms all_pumps_empty
#print axioms no_flat_entrance
#print axioms entrance_length

end Fusion196.Run22FlatCap
