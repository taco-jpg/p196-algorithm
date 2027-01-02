import Lean

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Fusion196.CenteredNineLastGrowth

/-- Encode a G cut (l,h,z) by 20*l+10*h+z. F cuts use 2*l+h.
This is the center-out direction, not an inverse-width padding. -/
def gBack (s w : Nat) (head : Bool) : List (Nat × Nat) :=
  let l := s/20
  let h := s/10%2
  let z := s%10
  if decide (w<z) || decide (w-z>9) then [] else
    let b := (w-z+10-h)%10
    (List.range 2).flatMap fun j =>
      let q := b+10*j
      (List.range 2).filterMap fun a =>
        if decide (q ≤ 18) && (!head || decide (q>0)) && (q+a)/10 == l &&
            z+(q+h)%10 == w then
          some (q,20*a+10*((q+h)/10)+(q+a)%10)
        else none

def fBack (s w : Nat) (head : Bool) : List (Nat × Nat) :=
  let l := s/2
  let h := s%2
  let a := (w+h)%2
  (List.range 2).filterMap fun u =>
    let q := (w+10*(l+u)-a-h)/2
    if decide (q ≤ 18) && (!head || decide (q>0)) && (q+a)/10 == l &&
        (q+h)/10 == u && (q+a)%10+(q+h)%10 == w then
      some (q,2*a+u)
    else none

/-- Successive F predecessors, starting with the latest row. -/
def throughF : List Nat → Nat → Bool → List (Nat × List Nat)
  | [], w, _ => [(w,[])]
  | c::cs, w, head =>
    (fBack c w head).flatMap fun (q,d) =>
      (throughF cs q head).map fun (v,ds) => (v,d::ds)

/-- Packed product: latest G cut, t F cuts, earliest G cut. -/
def pack (c : Nat) (fs : List Nat) (g : Nat) : Nat :=
  c+40*(fs.foldr (fun f x => f+4*x) g)

def fsOf (t n : Nat) : List Nat :=
  (List.range t).map fun i => (n/40)/(4^i)%4

def gOf (t n : Nat) : Nat := (n/40)/(4^t)

/-- Canonical finite sets as sorted duplicate-free naturals. -/
def put (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::bs => if a<b then a::b::bs else if a=b then b::bs else b::put a bs

def unique (xs : List Nat) : List Nat :=
  xs.foldl (fun acc a => put a acc) []

/-- mode=0 ordinary stock, mode=1 penultimate ordinary pair (the first
G source's true leading pair), mode=2 last contact pair. The earliest
G has no old pair in mode=2: its physical extra leading 1 is paired
with the pending units digit instead. -/
def edges (t n w mode : Nat) : List Nat :=
  (gBack (n%40) w (mode == 2)).flatMap fun (q,c) =>
    (throughF (fsOf t n) q (mode == 2)).flatMap fun (v,fs) =>
      if mode == 2 then
        if c == 17 && fs.all (· == 0) &&
            (gOf t n)/10 == 1 && v == 1+(gOf t n)%10
        then [pack c fs (gOf t n)] else []
      else
        (gBack (gOf t n) v (mode == 1)).map fun (_,g) => pack c fs g

def advance (t w mode : Nat) (S : List Nat) : List Nat :=
  unique (S.flatMap fun n => edges t n w mode)

/-- Latest G begins at an actual center9: (0,1,8) or (1,1,9).
Each intervening F is center9→center9, so its center-side cut is11.
Earliest G's old even middle pair is raw18: after processing it,
the two possible cuts are again (0,1,8) or (1,1,9). -/
def initial (t : Nat) : List Nat :=
  unique ([18,39].flatMap fun c =>
    [18,39].map fun g => pack c (List.replicate t 3) g)

def iter (t : Nat) : Nat → List Nat
  | 0 => initial t
  | r+1 => advance t 9 0 (iter t r)

def acceptedSet (t r : Nat) : List Nat :=
  advance t 10 2 (advance t 2 1 (iter t r))

def accepted (t r : Nat) : Bool := !(acceptedSet t r).isEmpty


theorem mem_put (x a : Nat) (xs : List Nat) :
    x ∈ put a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons b bs ih =>
    by_cases h : a<b
    · simp [put,h]
    · by_cases e : a=b
      · subst a
        simp [put]
      · simp [put,h,e,ih,or_assoc,or_left_comm,or_comm]

theorem mem_acc (x : Nat) (xs acc : List Nat) :
    x ∈ xs.foldl (fun acc a => put a acc) acc ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl, ih, mem_put, List.mem_cons]
    simp [or_assoc,or_left_comm,or_comm]

theorem mem_unique (x : Nat) (xs : List Nat) : x ∈ unique xs ↔ x ∈ xs := by
  unfold unique
  rw [mem_acc]
  simp

theorem mem_advance {t w mode x : Nat} {S : List Nat} :
    x ∈ advance t w mode S ↔ ∃ n, n ∈ S ∧ x ∈ edges t n w mode := by
  unfold advance
  rw [mem_unique]
  exact List.mem_flatMap


/-- A certificate follows one real edge of the unchanged stock relation
at every listed state. Its length counts physical stock labels, not time. -/
def pathOK (t s : Nat) : List Nat → Bool
  | [] => true
  | x::xs => (edges t s 9 0).contains x && pathOK t x xs

def lastState (s : Nat) : List Nat → Nat
  | [] => s
  | x::xs => lastState x xs

theorem path_lift (t s r : Nat) (xs : List Nat) (h : s ∈ iter t r)
    (g : pathOK t s xs = true) : lastState s xs ∈ iter t (r+xs.length) := by
  induction xs generalizing s r with
  | nil => simpa [lastState] using h
  | cons x xs ih =>
    simp only [pathOK, Bool.and_eq_true] at g
    have hx : x ∈ iter t (r+1) := mem_advance.mpr ⟨s,h,List.contains_iff_mem.mp g.1⟩
    have he := ih x (r+1) hx g.2
    have eq : r+1+xs.length = r+(x::xs).length := by simp; omega
    rw [eq] at he
    exact he

def prePath : List Nat := [870,578]
def loop22 : List Nat := [1181,3618,2941,3138,61,1378,381,1058,701,738,1021,418,1341,3458,3261,2978,221,1218,541,898,861,578]
def loop26 : List Nat := [1181,3618,2941,3138,61,1378,381,1058,680,9,0,729,1021,418,1341,3458,3261,2978,221,1218,541,4279,6390,3039,870,578]
def tail21 : List Nat := [1181,3618,2941,3138,61,1378,381,1058,680,9,0,729,1021,418,1341,3458,3261,2978,221,1239,4630]

theorem prefix_ok : pathOK 1 3039 prePath = true := by decide
theorem loop22_ok : pathOK 1 578 loop22 = true := by decide
theorem loop26_ok : pathOK 1 578 loop26 = true := by decide
theorem tail21_ok : pathOK 1 578 tail21 = true := by decide

theorem initial_member : 3039 ∈ iter 1 0 := by decide

theorem prefix_member : 578 ∈ iter 1 2 := by
  exact path_lift 1 3039 0 prePath initial_member prefix_ok

theorem pump22 (r : Nat) (h : 578 ∈ iter 1 r) : 578 ∈ iter 1 (r+22) :=
  path_lift 1 578 r loop22 h loop22_ok

theorem pump26 (r : Nat) (h : 578 ∈ iter 1 r) : 578 ∈ iter 1 (r+26) :=
  path_lift 1 578 r loop26 h loop26_ok

theorem pumped (k : Nat) : 578 ∈ iter 1 (54+22*k) := by
  induction k with
  | zero =>
    exact pump26 28 (pump26 2 prefix_member)
  | succ k ih =>
    have h := pump22 (54+22*k) ih
    have eq : 54+22*k+22=54+22*(k+1) := by omega
    rwa [eq] at h

theorem terminal_member (k : Nat) : 4630 ∈ iter 1 (75+22*k) := by
  have h := path_lift 1 578 (54+22*k) tail21 (pumped k) tail21_ok
  change 4630 ∈ iter 1 (54+22*k+21) at h
  have eq : 54+22*k+21=75+22*k := by omega
  rwa [eq] at h

theorem tail_edges : 2792 ∈ edges 1 4630 2 1 ∧ 2737 ∈ edges 1 2792 10 2 := by decide

theorem accepted_pump (k : Nat) : accepted 1 (75+22*k) = true := by
  have ht : 2737 ∈ acceptedSet 1 (75+22*k) := mem_advance.mpr
    ⟨2792,mem_advance.mpr ⟨4630,terminal_member k,tail_edges.1⟩,tail_edges.2⟩
  have hn : acceptedSet 1 (75+22*k) ≠ [] := by
    intro e
    rw [e] at ht
    simp at ht
  unfold accepted
  simp [List.isEmpty_eq_false_iff.mpr hn]

theorem selected_accept_positive (v : Nat) (hv : 3 ≤ v) :
    accepted 1 (9+22*v) = true := by
  have e : 9+22*v=75+22*(v-3) := by omega
  rw [e]
  exact accepted_pump (v-3)

end Fusion196.CenteredNineLastGrowth

#print axioms Fusion196.CenteredNineLastGrowth.selected_accept_positive
