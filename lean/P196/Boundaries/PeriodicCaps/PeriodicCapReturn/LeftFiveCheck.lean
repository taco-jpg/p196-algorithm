import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Dynamics
import P196.Boundaries.Seam228.SpatialThreeBulk.Caps

/-! Small kernel certificate interface. Each closed block checks only 19^2
roots; the actual complete physical step and its absolute clock are unchanged. -/
namespace PeriodicCapReturn.LeftFiveCheck
open N228SpatialThreeBulk
open PeriodicCapReturn.Dynamics
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def root (s a b c d : Nat) : List Nat := [a,b,c,d,cell 0 (s+2)]

def rejectNine (s a b c d : Nat) : Bool :=
  decide (walk true (fun t=>leftFrameAt t s) (fun t=>word t s)
    0 (root s a b c d) 9=none)

def block (s a b : Nat) : Bool :=
  (List.range 19).all (fun c=>(List.range 19).all (fun d=>rejectNine s a b c d))

def certificate (s a : Nat) : Bool :=
  (List.range 19).all (fun b=>block s a b)

theorem checked_reject (s a b c d : Nat)
    (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (h : certificate s a=true) :
    walk true (fun t=>leftFrameAt t s) (fun t=>word t s)
      0 [a,b,c,d,cell 0 (s+2)] 9=none := by
  have ha : ∀ b∈List.range 19, ∀ c∈List.range 19, ∀ d∈List.range 19,
      rejectNine s a b c d=true := by
    simpa only [certificate,block,List.all_eq_true] using h
  have hn := ha b (List.mem_range.mpr (by omega))
    c (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega))
  simpa only [rejectNine,root,decide_eq_true_eq] using hn

#print axioms checked_reject
end PeriodicCapReturn.LeftFiveCheck
