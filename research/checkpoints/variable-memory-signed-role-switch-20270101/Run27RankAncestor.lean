import Std
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Run27RankAncestor

structure GS where
  p : Nat
  a : Nat
  b : Nat
  deriving BEq, DecidableEq, Repr

def states : List GS :=
  (List.range 19).flatMap fun p =>
    (List.range 2).flatMap fun a =>
      (List.range 2).flatMap fun b =>
        if (a=0 ∧ p≤9) ∨ (a=1 ∧ 9≤p) then [⟨p,a,b⟩] else []

def edge (s t : GS) (v : Nat) : Bool :=
  (t.p+s.a)/10 == t.a &&
  (s.p+t.b)/10 == s.b &&
  t.p+s.a+s.p+t.b == v+10*(s.b+t.a)

def next (s : GS) (v : Nat) := states.filter (fun t => edge s t v)
def prev (t : GS) (v : Nat) := states.filter (fun s => edge s t v)
def low (s t : GS) : Nat := t.p+s.a-10*t.a
def high (s t : GS) : Nat := s.p+t.b-10*s.b

structure Frame where
  l0 : GS
  l1 : GS
  l2 : GS
  l3 : GS
  l4 : GS
  o : GS
  deriving BEq, DecidableEq, Repr

def frames : List Frame :=
  states.flatMap fun l0 =>
    (next l0 4).flatMap fun l1 =>
      (next l1 4).flatMap fun l2 =>
        (next l2 14).flatMap fun l3 =>
          (next l3 4).flatMap fun l4 =>
            (next l4 4).map fun o => ⟨l0,l1,l2,l3,l4,o⟩

def carries := [1,2,3]

structure RS where
  h : GS
  l : GS
  o : GS
  bh : Nat
  cl : Nat
  cr : Nat
  deriving BEq, DecidableEq, Repr

def init : List RS := (frames.flatMap fun f =>
  let t0 := 9+low f.l4 f.o+high f.l1 f.l2
  let tr := 18-t0
  let ta := low f.l2 f.l3+high f.l3 f.l4
  let tb := low f.l3 f.l4+high f.l2 f.l3
  carries.flatMap fun ca =>
    carries.flatMap fun cb =>
      carries.flatMap fun cc =>
        carries.flatMap fun c0 =>
          carries.flatMap fun r0 =>
            if t0≤18 ∧ ta+ca=10*cb ∧ tb+cb=10*cc ∧
                t0+cc=10*c0 ∧ tr+r0=10*ca then
              [⟨⟨9,0,1⟩,f.l0,f.o,high f.l0 f.l1,c0,r0⟩]
            else []).eraseDups

def localStep (s : RS) (a b A B : Nat) : List RS :=
  (next s.h A).flatMap fun h =>
    (prev s.l B).flatMap fun l =>
      (next s.o (a+B)).flatMap fun o =>
        let t := low s.h h+low s.o o+s.bh
        let Q := A+a+B+b
        carries.flatMap fun cl =>
          carries.flatMap fun cr =>
            if t≤Q ∧ t+s.cl=10*cl ∧ (Q-t)+cr=10*s.cr then
              [⟨h,l,o,high l s.l,cl,cr⟩]
            else []

def layer (ss : List RS) (a b A B : Nat) : List RS :=
  (ss.flatMap (fun s => localStep s a b A B)).eraseDups

def p1 := layer init 10 4 0 4
def p2 := layer p1 0 4 4 10
def p3 := layer p2 4 10 3 1
def p4 := layer p3 3 1 3 11
def p5 := layer p4 3 11 3 10
def p6 := layer p5 3 10 4 10

theorem finite_prefix :
    states.length=40 ∧ frames.length=6 ∧ init.length=2 ∧
    p1.length=4 ∧ p2.length=8 ∧ p3.length=2 ∧ p4.length=4 ∧
    p5=[] ∧ p6=[] := by decide

theorem empty_prefix : p5=[] := by decide

theorem no_accepted_prefix (s : RS) (h : s∈p5) : False := by
  rw [empty_prefix] at h
  simp at h

/-- Positive cyclic carries have bound from at most three decimal
    digits in each folded residue column. -/
theorem carry_bound (t c prev M : Int)
    (ht : t≤27) (he : t+prev=10*c) (hm : c=M) (hp : prev≤M) :
    M≤3 := by omega

theorem ten_column_impossible (c prev : Int) (hp : 1≤prev ∧ prev≤3)
    (he : 10+prev=10*c) : False := by omega

theorem fourteen_column_impossible (c prev : Int) (hp : 1≤prev ∧ prev≤3)
    (he : 14+prev=10*c) : False := by omega

#print axioms fourteen_column_impossible
#print axioms finite_prefix
#print axioms empty_prefix
#print axioms no_accepted_prefix
#print axioms carry_bound
#print axioms ten_column_impossible
end Run27RankAncestor
