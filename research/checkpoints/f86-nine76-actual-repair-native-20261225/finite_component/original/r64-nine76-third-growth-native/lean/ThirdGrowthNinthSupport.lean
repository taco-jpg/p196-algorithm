import ThirdGrowthZeroSupport

/-!
SOURCE_ONLY_UNCOMPILED. Nine-coordinate necessary support for three SAME
growing ancestors followed by NG,NG,NG,G,NG,NG and a small terminal prefix.
The accepted Eight definitions are reused through their original module.
The old finite certificate is neither copied nor recompiled.
The proof separates 50 immediate-predecessor exclusions, nine further
two-growth exclusions, and two further five-prefix third-growth exclusions.
No survivor is asserted to be realized by a word or the orbit of 196.
-/
namespace ThirdGrowthNinthSupport
open ThirdGrowthZeroSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

structure Nine where
  head : Eight
  c8 : Nat

def lowNext (p : Eight) : Nat := (p.c7 + (lowEight p).c7) / 10
def port (p : Nine) (a : Nat) : Nat := (p.c8 + a) / 10

def ngEight (p : Eight) (a : Nat) : Eight :=
  let l := lowEight p
  let h := highEight p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10, (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10, (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10, (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10, (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10, (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10, (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10, (p.c7 + l.c7) % 10 + (p.c7 + a) % 10⟩

def gNine (p : Nine) (a : Nat) : Nine :=
  ⟨gEight p.head (port p a),
   (p.c8 + lowNext p.head) % 10 + (p.head.c7 + port p a) % 10⟩

def ngNine (p : Nine) (a : Nat) : Nine :=
  ⟨ngEight p.head (port p a),
   (p.c8 + lowNext p.head) % 10 + (p.c8 + a) % 10⟩

def triple (p : Nine) : Nat × Nat × Nat := (p.head.c6, p.head.c7, p.c8)
def pairOf (t : Nat × Nat × Nat) : Nat × Nat := (t.1, t.2.1)

def pairs : List (Nat × Nat) :=
  [(0,9), (0,17), (0,18), (1,5), (1,6), (4,4), (4,7), (4,8), (4,9), (8,8), (8,9), (8,14), (8,15), (8,16), (8,17), (9,9)]

def futureSupport : List (Nat × Nat × Nat) :=
  [(0,9,9),
   (0,9,12),
   (0,9,13),
   (0,9,14),
   (0,9,15),
   (0,9,16),
   (0,9,17),
   (0,17,0),
   (0,17,1),
   (0,17,2),
   (0,17,3),
   (0,17,4),
   (0,17,5),
   (0,17,6),
   (0,17,9),
   (0,17,12),
   (0,17,13),
   (0,17,14),
   (0,17,15),
   (0,17,16),
   (0,17,17),
   (0,17,18),
   (0,18,4),
   (0,18,5),
   (0,18,6),
   (0,18,7),
   (0,18,8),
   (0,18,9),
   (0,18,10),
   (0,18,11),
   (0,18,14),
   (0,18,15),
   (0,18,16),
   (0,18,17),
   (0,18,18),
   (1,5,7),
   (1,5,8),
   (1,5,9),
   (1,6,10),
   (1,6,11),
   (4,4,9),
   (4,4,14),
   (4,4,17),
   (4,4,18),
   (4,7,7),
   (4,7,8),
   (4,7,9),
   (4,8,9),
   (4,8,13),
   (4,8,14),
   (4,8,15),
   (4,8,16),
   (4,8,17),
   (4,8,18),
   (4,9,4),
   (4,9,5),
   (4,9,6),
   (4,9,7),
   (4,9,8),
   (4,9,9),
   (8,8,2),
   (8,8,3),
   (8,8,4),
   (8,8,5),
   (8,8,6),
   (8,8,7),
   (8,8,9),
   (8,8,10),
   (8,8,11),
   (8,8,12),
   (8,8,13),
   (8,8,14),
   (8,8,15),
   (8,8,16),
   (8,8,17),
   (8,8,18),
   (8,9,4),
   (8,9,5),
   (8,9,6),
   (8,9,7),
   (8,9,8),
   (8,9,9),
   (8,9,14),
   (8,9,15),
   (8,9,16),
   (8,9,17),
   (8,9,18),
   (8,14,14),
   (8,14,15),
   (8,14,16),
   (8,14,17),
   (8,14,18),
   (8,15,1),
   (8,15,2),
   (8,15,3),
   (8,15,4),
   (8,15,5),
   (8,15,6),
   (8,15,7),
   (8,15,8),
   (8,15,9),
   (8,15,14),
   (8,15,15),
   (8,15,16),
   (8,15,17),
   (8,15,18),
   (8,16,0),
   (8,16,4),
   (8,16,5),
   (8,16,6),
   (8,16,7),
   (8,16,8),
   (8,16,9),
   (8,16,10),
   (8,16,11),
   (8,16,14),
   (8,16,16),
   (8,16,17),
   (8,16,18),
   (8,17,0),
   (8,17,1),
   (8,17,2),
   (8,17,3),
   (8,17,4),
   (8,17,5),
   (8,17,9),
   (8,17,10),
   (8,17,11),
   (8,17,12),
   (8,17,13),
   (8,17,14),
   (8,17,15),
   (8,17,16),
   (9,9,4),
   (9,9,6),
   (9,9,8),
   (9,9,9)]

def oneBad : List (Nat × Nat × Nat) :=
  [(0,17,0),
   (0,17,1),
   (0,17,2),
   (0,17,3),
   (0,17,4),
   (0,17,5),
   (0,17,6),
   (0,17,18),
   (0,18,4),
   (0,18,5),
   (0,18,6),
   (0,18,7),
   (4,4,14),
   (4,4,17),
   (4,4,18),
   (4,8,16),
   (4,8,17),
   (4,8,18),
   (4,9,4),
   (8,8,12),
   (8,8,13),
   (8,8,14),
   (8,8,15),
   (8,8,16),
   (8,8,17),
   (8,8,18),
   (8,9,14),
   (8,9,15),
   (8,9,16),
   (8,9,17),
   (8,9,18),
   (8,14,18),
   (8,15,1),
   (8,15,2),
   (8,15,3),
   (8,15,4),
   (8,15,5),
   (8,15,6),
   (8,16,0),
   (8,16,4),
   (8,16,5),
   (8,16,6),
   (8,16,7),
   (8,17,10),
   (8,17,11),
   (8,17,12),
   (8,17,13),
   (8,17,14),
   (8,17,15),
   (8,17,16)]

def twoBad : List (Nat × Nat × Nat) :=
  [(0,18,8),
   (8,8,10),
   (8,8,11),
   (8,15,7),
   (8,15,8),
   (8,16,8),
   (8,16,9),
   (8,16,10),
   (8,16,11)]

def thirdBad : List (Nat × Nat × Nat) :=
  [(4,9,5),
   (4,9,6)]

def jointSupport : List (Nat × Nat × Nat) :=
  [(0,9,9),
   (0,9,12),
   (0,9,13),
   (0,9,14),
   (0,9,15),
   (0,9,16),
   (0,9,17),
   (0,17,9),
   (0,17,12),
   (0,17,13),
   (0,17,14),
   (0,17,15),
   (0,17,16),
   (0,17,17),
   (0,18,9),
   (0,18,10),
   (0,18,11),
   (0,18,14),
   (0,18,15),
   (0,18,16),
   (0,18,17),
   (0,18,18),
   (1,5,7),
   (1,5,8),
   (1,5,9),
   (1,6,10),
   (1,6,11),
   (4,4,9),
   (4,7,7),
   (4,7,8),
   (4,7,9),
   (4,8,9),
   (4,8,13),
   (4,8,14),
   (4,8,15),
   (4,9,7),
   (4,9,8),
   (4,9,9),
   (8,8,2),
   (8,8,3),
   (8,8,4),
   (8,8,5),
   (8,8,6),
   (8,8,7),
   (8,8,9),
   (8,9,4),
   (8,9,5),
   (8,9,6),
   (8,9,7),
   (8,9,8),
   (8,9,9),
   (8,14,14),
   (8,14,15),
   (8,14,16),
   (8,14,17),
   (8,15,9),
   (8,15,14),
   (8,15,15),
   (8,15,16),
   (8,15,17),
   (8,15,18),
   (8,16,14),
   (8,16,16),
   (8,16,17),
   (8,16,18),
   (8,17,0),
   (8,17,1),
   (8,17,2),
   (8,17,3),
   (8,17,4),
   (8,17,5),
   (8,17,9),
   (9,9,4),
   (9,9,6),
   (9,9,8),
   (9,9,9)]

def immediateSeed (x y z : Nat) : Nine :=
  ⟨⟨10,6,9,1,17,10,x,y⟩, z⟩

def grandSeed (i x y z : Nat) : Nine :=
  ⟨⟨9,16,11,9,7,if i = 0 then 3 else 12,x,y⟩, z⟩

def thirdSeed (i x y z : Nat) : Nine := ⟨predecessor i x y, z⟩

def currentSeed (x y z : Nat) : Nine := ⟨⟨1,7,15,10,9,9,x,y⟩, z⟩

def Prefix (p : Nine) : Prop :=
  p.head.c0 = 1 ∧ p.head.c1 = 7 ∧ p.head.c2 = 15 ∧
  p.head.c3 = 10 ∧ p.head.c4 = 9 ∧ p.head.c5 = 9

def prefixTest (p : Eight) : Bool :=
  decide (p.c0 = 1) && decide (p.c1 = 7) && decide (p.c2 = 15) &&
  decide (p.c3 = 10) && decide (p.c4 = 9) && decide (p.c5 = 9)

def Small (p : Nine) : Prop :=
  p.head.c0 ≤ 9 ∧ p.head.c1 ≤ 9 ∧ p.head.c2 ≤ 9 ∧
  p.head.c3 ≤ 9 ∧ p.head.c4 ≤ 9 ∧ p.head.c5 ≤ 9 ∧
  p.head.c6 ≤ 9 ∧ p.head.c7 ≤ 9 ∧ p.c8 ≤ 9

def smallTest (p : Nine) : Bool :=
  decide (p.head.c0 ≤ 9) && decide (p.head.c1 ≤ 9) &&
  decide (p.head.c2 ≤ 9) && decide (p.head.c3 ≤ 9) &&
  decide (p.head.c4 ≤ 9) && decide (p.head.c5 ≤ 9) &&
  decide (p.head.c6 ≤ 9) && decide (p.head.c7 ≤ 9) && decide (p.c8 ≤ 9)

def futureModel (p : Nine) (a b c d e f : Nat) : Nine :=
  ngNine (ngNine (gNine (ngNine (ngNine (ngNine p a) b) c) d) e) f

private def all19 (f : Nat → Bool) : Bool := (List.range 19).all f
private def all2 (f : Nat → Bool) : Bool := (List.range 2).all f

private theorem all19_get (f : Nat → Bool)
    (h : all19 f = true) (x : Nat) (hx : x < 19) : f x = true := by
  exact (List.all_eq_true.mp h) x (List.mem_range.mpr hx)

private theorem all2_get (f : Nat → Bool)
    (h : all2 f = true) (x : Nat) (hx : x < 2) : f x = true := by
  exact (List.all_eq_true.mp h) x (List.mem_range.mpr hx)

private def badPair (bad : List (Nat × Nat × Nat)) (p : Eight) : Bool :=
  decide ((p.c6, p.c7) ∈ bad.map pairOf)

private theorem badPair_of_mem
    (bad : List (Nat × Nat × Nat)) (p : Nine)
    (h : triple p ∈ bad) : badPair bad p.head = true := by
  have hm : (p.head.c6, p.head.c7) ∈ bad.map pairOf :=
    List.mem_map.mpr ⟨triple p, h, rfl⟩
  simpa only [badPair, decide_eq_true_eq] using hm

private theorem prefixTest_of_prefix (p : Nine) (h : Prefix p) :
    prefixTest p.head = true := by
  simpa only [prefixTest, Bool.and_eq_true, decide_eq_true_eq, Prefix, and_assoc] using h

private theorem smallTest_of_small (p : Nine) (h : Small p) :
    smallTest p = true := by
  simpa only [smallTest, Bool.and_eq_true, decide_eq_true_eq, Small, and_assoc] using h

private theorem port_lt (p : Nine) (a : Nat)
    (hp : p.c8 < 19) (ha : a < 2) : port p a < 2 := by
  unfold port
  omega

private theorem gNine_last_lt (p : Nine) (a : Nat) : (gNine p a).c8 < 19 := by
  have h0 := Nat.mod_lt (p.c8 + lowNext p.head) (by decide : 0 < 10)
  have h1 := Nat.mod_lt (p.head.c7 + port p a) (by decide : 0 < 10)
  change (p.c8 + lowNext p.head) % 10 + (p.head.c7 + port p a) % 10 < 19
  omega

private def oneCheck (x y a : Nat) : Bool :=
  let p8 := gEight (immediateSeed x y 0).head a
  !badPair oneBad p8 ||
    all19 (fun z => all2 (fun aa =>
      !decide (port (immediateSeed x y z) aa = a) ||
        decide (triple (gNine (immediateSeed x y z) aa) ∉ oneBad)))

private def twoCheck (i x y a b : Nat) : Bool :=
  let p8 := gEight (gEight (grandSeed i x y 0).head a) b
  !badPair twoBad p8 ||
    all19 (fun z => all2 (fun aa => all2 (fun bb =>
      let p := grandSeed i x y z
      let q := gNine p aa
      !(decide (port p aa = a) && decide (port q bb = b)) ||
        decide (triple (gNine q bb) ∉ twoBad))))

private def thirdCheck (i x y a b c : Nat) : Bool :=
  let p8 := gEight (gEight (gEight (predecessor i x y) a) b) c
  !(prefixTest p8 && badPair thirdBad p8) ||
    all19 (fun z => all2 (fun aa => all2 (fun bb => all2 (fun cc =>
      let p := thirdSeed i x y z
      let q := gNine p aa
      let r := gNine q bb
      !(decide (port p aa = a) && decide (port q bb = b) &&
        decide (port r cc = c)) ||
        decide (triple (gNine r cc) ∉ thirdBad)))))

private def oneTable : Bool :=
  all19 (fun x => all19 (fun y => all2 (fun a => oneCheck x y a)))

private def twoTable (i : Nat) : Bool :=
  all19 (fun x => all19 (fun y =>
    all2 (fun a => all2 (fun b => twoCheck i x y a b))))

private def thirdTable (i : Nat) : Bool :=
  all19 (fun x => all19 (fun y =>
    all2 (fun a => all2 (fun b => all2 (fun c => thirdCheck i x y a b c)))))

private def futureCheck (x y z a b c d e f : Nat) : Bool :=
  !smallTest (futureModel (currentSeed x y z) a b c d e f) ||
    decide ((x,y,z) ∈ futureSupport)

private def futureTable (x y : Nat) : Bool :=
  all19 (fun z => all2 (fun a => all2 (fun b => all2 (fun c =>
    all2 (fun d => all2 (fun e => all2 (fun f => futureCheck x y z a b c d e f)))))))

private theorem one_certificate : oneTable = true := by
  dbg_trace "P196_NINTH: one_certificate:start"
  decide
  dbg_trace "P196_NINTH: one_certificate:end"

private theorem two_row_0 : twoTable 0 = true := by
  dbg_trace "P196_NINTH: two_row_0:start"
  decide
  dbg_trace "P196_NINTH: two_row_0:end"

private theorem two_row_1 : twoTable 1 = true := by
  dbg_trace "P196_NINTH: two_row_1:start"
  decide
  dbg_trace "P196_NINTH: two_row_1:end"

private theorem two_certificate (i : Fin 2) : twoTable i.val = true := by
  exact (Fin.cases (motive := fun j : Fin 2 => twoTable (j.val + 0) = true) two_row_0 (Fin.cases (motive := fun j : Fin 1 => twoTable (j.val + 1) = true) two_row_1 (fun z : Fin 0 => Fin.elim0 z))) i

private theorem third_row_0 : thirdTable 0 = true := by
  dbg_trace "P196_NINTH: third_row_0:start"
  decide
  dbg_trace "P196_NINTH: third_row_0:end"

private theorem third_row_1 : thirdTable 1 = true := by
  dbg_trace "P196_NINTH: third_row_1:start"
  decide
  dbg_trace "P196_NINTH: third_row_1:end"

private theorem third_row_2 : thirdTable 2 = true := by
  dbg_trace "P196_NINTH: third_row_2:start"
  decide
  dbg_trace "P196_NINTH: third_row_2:end"

private theorem third_row_3 : thirdTable 3 = true := by
  dbg_trace "P196_NINTH: third_row_3:start"
  decide
  dbg_trace "P196_NINTH: third_row_3:end"

private theorem third_row_4 : thirdTable 4 = true := by
  dbg_trace "P196_NINTH: third_row_4:start"
  decide
  dbg_trace "P196_NINTH: third_row_4:end"

private theorem third_certificate (i : Fin 5) : thirdTable i.val = true := by
  exact (Fin.cases (motive := fun j : Fin 5 => thirdTable (j.val + 0) = true) third_row_0 (Fin.cases (motive := fun j : Fin 4 => thirdTable (j.val + 1) = true) third_row_1 (Fin.cases (motive := fun j : Fin 3 => thirdTable (j.val + 2) = true) third_row_2 (Fin.cases (motive := fun j : Fin 2 => thirdTable (j.val + 3) = true) third_row_3 (Fin.cases (motive := fun j : Fin 1 => thirdTable (j.val + 4) = true) third_row_4 (fun z : Fin 0 => Fin.elim0 z)))))) i

private theorem future_row_0_9 : futureTable 0 9 = true := by
  dbg_trace "P196_NINTH: future_row_0_9:start"
  decide
  dbg_trace "P196_NINTH: future_row_0_9:end"

private theorem future_row_0_17 : futureTable 0 17 = true := by
  dbg_trace "P196_NINTH: future_row_0_17:start"
  decide
  dbg_trace "P196_NINTH: future_row_0_17:end"

private theorem future_row_0_18 : futureTable 0 18 = true := by
  dbg_trace "P196_NINTH: future_row_0_18:start"
  decide
  dbg_trace "P196_NINTH: future_row_0_18:end"

private theorem future_row_1_5 : futureTable 1 5 = true := by
  dbg_trace "P196_NINTH: future_row_1_5:start"
  decide
  dbg_trace "P196_NINTH: future_row_1_5:end"

private theorem future_row_1_6 : futureTable 1 6 = true := by
  dbg_trace "P196_NINTH: future_row_1_6:start"
  decide
  dbg_trace "P196_NINTH: future_row_1_6:end"

private theorem future_row_4_4 : futureTable 4 4 = true := by
  dbg_trace "P196_NINTH: future_row_4_4:start"
  decide
  dbg_trace "P196_NINTH: future_row_4_4:end"

private theorem future_row_4_7 : futureTable 4 7 = true := by
  dbg_trace "P196_NINTH: future_row_4_7:start"
  decide
  dbg_trace "P196_NINTH: future_row_4_7:end"

private theorem future_row_4_8 : futureTable 4 8 = true := by
  dbg_trace "P196_NINTH: future_row_4_8:start"
  decide
  dbg_trace "P196_NINTH: future_row_4_8:end"

private theorem future_row_4_9 : futureTable 4 9 = true := by
  dbg_trace "P196_NINTH: future_row_4_9:start"
  decide
  dbg_trace "P196_NINTH: future_row_4_9:end"

private theorem future_row_8_8 : futureTable 8 8 = true := by
  dbg_trace "P196_NINTH: future_row_8_8:start"
  decide
  dbg_trace "P196_NINTH: future_row_8_8:end"

private theorem future_row_8_9 : futureTable 8 9 = true := by
  dbg_trace "P196_NINTH: future_row_8_9:start"
  decide
  dbg_trace "P196_NINTH: future_row_8_9:end"

private theorem future_row_8_14 : futureTable 8 14 = true := by
  dbg_trace "P196_NINTH: future_row_8_14:start"
  decide
  dbg_trace "P196_NINTH: future_row_8_14:end"

private theorem future_row_8_15 : futureTable 8 15 = true := by
  dbg_trace "P196_NINTH: future_row_8_15:start"
  decide
  dbg_trace "P196_NINTH: future_row_8_15:end"

private theorem future_row_8_16 : futureTable 8 16 = true := by
  dbg_trace "P196_NINTH: future_row_8_16:start"
  decide
  dbg_trace "P196_NINTH: future_row_8_16:end"

private theorem future_row_8_17 : futureTable 8 17 = true := by
  dbg_trace "P196_NINTH: future_row_8_17:start"
  decide
  dbg_trace "P196_NINTH: future_row_8_17:end"

private theorem future_row_9_9 : futureTable 9 9 = true := by
  dbg_trace "P196_NINTH: future_row_9_9:start"
  decide
  dbg_trace "P196_NINTH: future_row_9_9:end"

private theorem future_certificate (x y : Nat) (h : (x,y) ∈ pairs) :
    futureTable x y = true := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · rcases h0 with ⟨rfl, rfl⟩
    exact future_row_0_9
  · rcases h1 with ⟨rfl, rfl⟩
    exact future_row_0_17
  · rcases h2 with ⟨rfl, rfl⟩
    exact future_row_0_18
  · rcases h3 with ⟨rfl, rfl⟩
    exact future_row_1_5
  · rcases h4 with ⟨rfl, rfl⟩
    exact future_row_1_6
  · rcases h5 with ⟨rfl, rfl⟩
    exact future_row_4_4
  · rcases h6 with ⟨rfl, rfl⟩
    exact future_row_4_7
  · rcases h7 with ⟨rfl, rfl⟩
    exact future_row_4_8
  · rcases h8 with ⟨rfl, rfl⟩
    exact future_row_4_9
  · rcases h9 with ⟨rfl, rfl⟩
    exact future_row_8_8
  · rcases h10 with ⟨rfl, rfl⟩
    exact future_row_8_9
  · rcases h11 with ⟨rfl, rfl⟩
    exact future_row_8_14
  · rcases h12 with ⟨rfl, rfl⟩
    exact future_row_8_15
  · rcases h13 with ⟨rfl, rfl⟩
    exact future_row_8_16
  · rcases h14 with ⟨rfl, rfl⟩
    exact future_row_8_17
  · rcases h15 with ⟨rfl, rfl⟩
    exact future_row_9_9

private theorem one_not_bad (x y z aa : Nat)
    (hx : x < 19) (hy : y < 19) (hz : z < 19) (ha : aa < 2) :
    triple (gNine (immediateSeed x y z) aa) ∉ oneBad := by
  let a := port (immediateSeed x y z) aa
  have ha8 : a < 2 := port_lt _ aa hz ha
  have hc := one_certificate
  unfold oneTable at hc
  have hc := all19_get _ hc x hx
  have hc := all19_get _ hc y hy
  have hc := all2_get _ hc a ha8
  intro hbad
  have hp := badPair_of_mem oneBad _ hbad
  change badPair oneBad (gEight (immediateSeed x y 0).head a) = true at hp
  have hinner : all19 (fun zz => all2 (fun aaa =>
      !decide (port (immediateSeed x y zz) aaa = a) ||
        decide (triple (gNine (immediateSeed x y zz) aaa) ∉ oneBad))) = true := by
    simpa only [oneCheck, hp, Bool.not_true, Bool.false_or] using hc
  have hleaf := all19_get _ hinner z hz
  have hleaf := all2_get _ hleaf aa ha
  have hport : decide (port (immediateSeed x y z) aa = a) = true := by
    simp only [decide_eq_true_eq]
    rfl
  have hnot : triple (gNine (immediateSeed x y z) aa) ∉ oneBad := by
    simpa only [hport, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hleaf
  exact hnot hbad

private theorem two_not_bad (i : Fin 2) (x y z aa bb : Nat)
    (hx : x < 19) (hy : y < 19) (hz : z < 19)
    (ha : aa < 2) (hb : bb < 2) :
    triple (gNine (gNine (grandSeed i.val x y z) aa) bb) ∉ twoBad := by
  let p := grandSeed i.val x y z
  let q := gNine p aa
  let a := port p aa
  let b := port q bb
  have ha8 : a < 2 := port_lt p aa hz ha
  have hb8 : b < 2 := port_lt q bb (gNine_last_lt p aa) hb
  have hc := two_certificate i
  unfold twoTable at hc
  have hc := all19_get _ hc x hx
  have hc := all19_get _ hc y hy
  have hc := all2_get _ hc a ha8
  have hc := all2_get _ hc b hb8
  intro hbad
  have hp := badPair_of_mem twoBad _ hbad
  change badPair twoBad (gEight (gEight (grandSeed i.val x y 0).head a) b) = true at hp
  have hinner : all19 (fun zz => all2 (fun aaa => all2 (fun bbb =>
      let pp := grandSeed i.val x y zz
      let qq := gNine pp aaa
      !(decide (port pp aaa = a) && decide (port qq bbb = b)) ||
        decide (triple (gNine qq bbb) ∉ twoBad)))) = true := by
    simpa only [twoCheck, hp, Bool.not_true, Bool.false_or] using hc
  have hleaf := all19_get _ hinner z hz
  have hleaf := all2_get _ hleaf aa ha
  have hleaf := all2_get _ hleaf bb hb
  change (!(decide (port p aa = a) && decide (port q bb = b)) ||
    decide (triple (gNine q bb) ∉ twoBad)) = true at hleaf
  have hports : (decide (port p aa = a) && decide (port q bb = b)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, rfl⟩
  have hnot : triple (gNine q bb) ∉ twoBad := by
    simpa only [hports, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hleaf
  exact hnot hbad

private theorem third_not_bad (i : Fin 5) (x y z aa bb cc : Nat)
    (hx : x < 19) (hy : y < 19) (hz : z < 19)
    (ha : aa < 2) (hb : bb < 2) (hc9 : cc < 2)
    (hprefix : Prefix (gNine (gNine (gNine (thirdSeed i.val x y z) aa) bb) cc)) :
    triple (gNine (gNine (gNine (thirdSeed i.val x y z) aa) bb) cc) ∉ thirdBad := by
  let p := thirdSeed i.val x y z
  let q := gNine p aa
  let r := gNine q bb
  let a := port p aa
  let b := port q bb
  let c := port r cc
  have ha8 : a < 2 := port_lt p aa hz ha
  have hb8 : b < 2 := port_lt q bb (gNine_last_lt p aa) hb
  have hc8 : c < 2 := port_lt r cc (gNine_last_lt q bb) hc9
  have hc := third_certificate i
  unfold thirdTable at hc
  have hc := all19_get _ hc x hx
  have hc := all19_get _ hc y hy
  have hc := all2_get _ hc a ha8
  have hc := all2_get _ hc b hb8
  have hc := all2_get _ hc c hc8
  intro hbad
  have hp := badPair_of_mem thirdBad _ hbad
  have hpr := prefixTest_of_prefix _ hprefix
  change badPair thirdBad (gEight (gEight (gEight (predecessor i.val x y) a) b) c) = true at hp
  change prefixTest (gEight (gEight (gEight (predecessor i.val x y) a) b) c) = true at hpr
  have hinner : all19 (fun zz => all2 (fun aaa => all2 (fun bbb => all2 (fun ccc =>
      let pp := thirdSeed i.val x y zz
      let qq := gNine pp aaa
      let rr := gNine qq bbb
      !(decide (port pp aaa = a) && decide (port qq bbb = b) &&
        decide (port rr ccc = c)) ||
        decide (triple (gNine rr ccc) ∉ thirdBad))))) = true := by
    simpa only [thirdCheck, hpr, hp, Bool.true_and, Bool.not_true, Bool.false_or] using hc
  have hleaf := all19_get _ hinner z hz
  have hleaf := all2_get _ hleaf aa ha
  have hleaf := all2_get _ hleaf bb hb
  have hleaf := all2_get _ hleaf cc hc9
  change (!(decide (port p aa = a) && decide (port q bb = b) &&
    decide (port r cc = c)) || decide (triple (gNine r cc) ∉ thirdBad)) = true at hleaf
  have hports :
      (decide (port p aa = a) && decide (port q bb = b) &&
        decide (port r cc = c)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have hnot : triple (gNine r cc) ∉ thirdBad := by
    simpa only [hports, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hleaf
  exact hnot hbad

private theorem currentSeed_eq (p : Nine) (h : Prefix p) :
    p = currentSeed p.head.c6 p.head.c7 p.c8 := by
  rcases p with ⟨⟨p0,p1,p2,p3,p4,p5,p6,p7⟩,z⟩
  rcases h with ⟨h0,h1,h2,h3,h4,h5⟩
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  rfl

private theorem future_mem
    (p : Nine) (a b c d e f : Fin 2)
    (hp : Prefix p) (hz : p.c8 < 19)
    (hpair : (p.head.c6,p.head.c7) ∈ pairs)
    (hsmall : Small (futureModel p a.val b.val c.val d.val e.val f.val)) :
    triple p ∈ futureSupport := by
  have hseed := currentSeed_eq p hp
  have hsmall' : Small (futureModel
      (currentSeed p.head.c6 p.head.c7 p.c8)
      a.val b.val c.val d.val e.val f.val) := by
    rw [← hseed]
    exact hsmall
  have hc := future_certificate p.head.c6 p.head.c7 hpair
  unfold futureTable at hc
  have hc := all19_get _ hc p.c8 hz
  have hc := all2_get _ hc a.val a.isLt
  have hc := all2_get _ hc b.val b.isLt
  have hc := all2_get _ hc c.val c.isLt
  have hc := all2_get _ hc d.val d.isLt
  have hc := all2_get _ hc e.val e.isLt
  have hc := all2_get _ hc f.val f.isLt
  have hs := smallTest_of_small _ hsmall'
  simpa only [futureCheck, hs, Bool.not_true, Bool.false_or, decide_eq_true_eq, triple] using hc

private theorem joint_table :
    futureSupport.filter (fun t =>
      decide (t ∉ oneBad ∧ t ∉ twoBad ∧ t ∉ thirdBad)) = jointSupport := by
  decide

/-- Necessary support only. The caller supplies the SAME three growing
edges and the SAME six future edges; all bounds are explicit here and are
derived from actual canonical rows in the separate actual196 bridge. -/
theorem joint_support
    (F J K U : Nine) (i : Fin 5) (j : Fin 2)
    (a b c fa fb fc fd fe ff : Fin 2)
    (hFseed : F = thirdSeed i.val F.head.c6 F.head.c7 F.c8)
    (hJseed : J = grandSeed j.val J.head.c6 J.head.c7 J.c8)
    (hKseed : K = immediateSeed K.head.c6 K.head.c7 K.c8)
    (hFbounds : F.head.c6 < 19 ∧ F.head.c7 < 19 ∧ F.c8 < 19)
    (hJbounds : J.head.c6 < 19 ∧ J.head.c7 < 19 ∧ J.c8 < 19)
    (hKbounds : K.head.c6 < 19 ∧ K.head.c7 < 19 ∧ K.c8 < 19)
    (hUbound : U.c8 < 19)
    (hJ : J = gNine F a.val)
    (hK : K = gNine J b.val)
    (hU : U = gNine K c.val)
    (hprefix : Prefix U)
    (hpair : (U.head.c6,U.head.c7) ∈ pairs)
    (hsmall : Small (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val)) :
    triple U ∈ jointSupport := by
  dbg_trace "P196_NINTH: joint_support:start"
  have hone : triple U ∉ oneBad := by
    rw [hU, hKseed]
    exact one_not_bad K.head.c6 K.head.c7 K.c8 c.val
      hKbounds.1 hKbounds.2.1 hKbounds.2.2 c.isLt
  have htwo : triple U ∉ twoBad := by
    rw [hU, hK, hJseed]
    exact two_not_bad j J.head.c6 J.head.c7 J.c8 b.val c.val
      hJbounds.1 hJbounds.2.1 hJbounds.2.2 b.isLt c.isLt
  have hthirdPrefix : Prefix
      (gNine (gNine (gNine (thirdSeed i.val F.head.c6 F.head.c7 F.c8)
        a.val) b.val) c.val) := by
    rw [← hFseed, ← hJ, ← hK, ← hU]
    exact hprefix
  have hthird : triple U ∉ thirdBad := by
    rw [hU, hK, hJ, hFseed]
    exact third_not_bad i F.head.c6 F.head.c7 F.c8 a.val b.val c.val
      hFbounds.1 hFbounds.2.1 hFbounds.2.2 a.isLt b.isLt c.isLt hthirdPrefix
  have hfuture := future_mem U fa fb fc fd fe ff hprefix hUbound hpair hsmall
  have hfilter : triple U ∈ futureSupport.filter (fun t =>
      decide (t ∉ oneBad ∧ t ∉ twoBad ∧ t ∉ thirdBad)) := by
    apply List.mem_filter.mpr
    refine ⟨hfuture, ?_⟩
    simpa only [decide_eq_true_eq] using And.intro hone (And.intro htwo hthird)
  rw [joint_table] at hfilter
  exact hfilter
  dbg_trace "P196_NINTH: joint_support:end"

#print axioms joint_support
end ThirdGrowthNinthSupport
