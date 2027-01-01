import Std

namespace P196.PairedSkewRank

structure HeadResult where
  g : Nat
  h1 : Nat
  a : Nat
  b : Nat
  skew0 : Int
  skew1 : Int
  deriving Repr, DecidableEq

def head (a b h : Nat) : HeadResult :=
  let l1 := a / 10
  let h1 := (b+h)/10
  let g := (a+h1)/10
  let x0 := a%10
  let x1 := (b+l1)%10
  let y0 := if g=0 then (a+h1)%10 else 1
  let y1 := if g=0 then (b+h)%10 else (a+h1)%10
  ⟨g,h1,x0+y0,x1+y1,Int.ofNat x0-Int.ofNat y0,Int.ofNat x1-Int.ofNat y1⟩

def headRank (a b : Nat) : Nat :=
  [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,3,3,1,1,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,2,2,0,0,1,1,1,1,1,1,1,2,3,3,3,3,2,2,2,2,3,3,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,2,2,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,3,3,3,3,3,3,2,2,2,2,2,3,2,2,3,3,3,3,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3].getD ((a-1)*19+b) 0

def antiPossible (r : HeadResult) : Bool :=
  r.g == 1 && r.skew0 == 0 && r.skew1 == 0

def weight (r : HeadResult) : Int :=
  if r.g=0 then 0 else if antiPossible r then 3 else -1

def singleCheck (a : Fin 18) (b : Fin 19) (h : Fin 2) : Bool :=
  let r := head (a.val+1) b.val h.val
  decide (Int.ofNat (headRank (a.val+1) b.val) + weight r ≤
    Int.ofNat (headRank r.a r.b))

theorem single_checked : ∀ (a : Fin 18) (b : Fin 19) (h : Fin 2),
    singleCheck a b h = true := by decide

def pairRank (a b c : Nat) : Nat :=
  if [383,401,405,419,423,441,459,477,1127,1147,1163,1171,1183,1191,1199,1207,1219,1227,1243,1263,1279,1299,1315,1335,2615,2635,2655,2675,2687,2707,2727,2747,2759,2779,2799,2819,2847,2867,2887,3068,5735,5755,5775,5776,5796,5816,5836,5956,6016,6036,6056,6076,6096,6116,6497].contains (((a-1)*19+b)*19+c) then 1 else 0

def pairGuard (a b c u v : Nat) : Bool :=
  let p := head a b u
  let q := head a c v
  (b%2 == c%2) && (p.g == q.g) && (p.a == q.a) &&
    (if p.g=0 then
      u == v && p.h1 == q.h1 && p.skew0 == q.skew0 && p.skew1 == q.skew1
    else
      a == 11 && p.skew0 == -q.skew0 && p.skew1 == -q.skew1)

def pairCheck (a : Nat) (b c : Fin 19) (u v : Fin 2) : Bool :=
  let p := head a b.val u.val
  let q := head a c.val v.val
  !pairGuard a b.val c.val u.val v.val ||
    decide (pairRank a b.val c.val + p.g ≤ pairRank p.a p.b q.b)

theorem pair_checked_1 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 1 b c u v = true := by decide

theorem pair_checked_2 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 2 b c u v = true := by decide

theorem pair_checked_3 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 3 b c u v = true := by decide

theorem pair_checked_4 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 4 b c u v = true := by decide

theorem pair_checked_5 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 5 b c u v = true := by decide

theorem pair_checked_6 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 6 b c u v = true := by decide

theorem pair_checked_7 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 7 b c u v = true := by decide

theorem pair_checked_8 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 8 b c u v = true := by decide

theorem pair_checked_9 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 9 b c u v = true := by decide

theorem pair_checked_10 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 10 b c u v = true := by decide

theorem pair_checked_11 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 11 b c u v = true := by decide

theorem pair_checked_12 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 12 b c u v = true := by decide

theorem pair_checked_13 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 13 b c u v = true := by decide

theorem pair_checked_14 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 14 b c u v = true := by decide

theorem pair_checked_15 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 15 b c u v = true := by decide

theorem pair_checked_16 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 16 b c u v = true := by decide

theorem pair_checked_17 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 17 b c u v = true := by decide

theorem pair_checked_18 : ∀ (b c : Fin 19) (u v : Fin 2),
    pairCheck 18 b c u v = true := by decide

theorem pair_checked (a : Fin 18) (b c : Fin 19) (u v : Fin 2) :
    pairCheck (a.val+1) b c u v = true := by
  have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 := by omega
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
  · simpa only [ha] using pair_checked_1 b c u v
  · simpa only [ha] using pair_checked_2 b c u v
  · simpa only [ha] using pair_checked_3 b c u v
  · simpa only [ha] using pair_checked_4 b c u v
  · simpa only [ha] using pair_checked_5 b c u v
  · simpa only [ha] using pair_checked_6 b c u v
  · simpa only [ha] using pair_checked_7 b c u v
  · simpa only [ha] using pair_checked_8 b c u v
  · simpa only [ha] using pair_checked_9 b c u v
  · simpa only [ha] using pair_checked_10 b c u v
  · simpa only [ha] using pair_checked_11 b c u v
  · simpa only [ha] using pair_checked_12 b c u v
  · simpa only [ha] using pair_checked_13 b c u v
  · simpa only [ha] using pair_checked_14 b c u v
  · simpa only [ha] using pair_checked_15 b c u v
  · simpa only [ha] using pair_checked_16 b c u v
  · simpa only [ha] using pair_checked_17 b c u v
  · simpa only [ha] using pair_checked_18 b c u v

#print axioms single_checked
#print axioms pair_checked
end P196.PairedSkewRank
