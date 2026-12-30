import P196.NeutralNineCap.AlternatingOverflowFifthCoefficient
import P196.NeutralNineCap.AlternatingOverflowJointStep

/-! A new finite rank certificate for the actual fifth lift.
This source does not assume a complete row exists for a relaxed state.
The two deeper binary ports induce both fourth ports. No separate
restriction is placed on the growing reverse head inlet. -/
namespace NeutralNineCap.AlternatingOverflowFifthRank
open NeutralNineCap.AlternatingOverflowFourthCoefficient
open NeutralNineCap.AlternatingOverflowFifthCoefficient
open NeutralNineCap.AlternatingOverflowJointStep
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def phaseA (p : Nat) : Nat :=
  if p=0 then 12 else if p=1 then 13 else if p=2 then 14 else 16

def phaseX (p : Nat) : Nat :=
  if p=0 then 9 else if p=1 then 5 else if p=2 then 8 else 16

def nextPhase (p : Nat) : Nat := (p+1)%4

def fourChanges (p y z : Nat) : Bool :=
  (phaseA p != phaseX p) && (phaseX p != y) && (y != z)

def inducedU4 (z u : Nat) : Nat := (z+u)/10

def inducedV4 (p y z u v : Nat) : Nat :=
  (flatFifth (phaseX p) y z u+v)/10

def flatFourth (p y z u : Nat) : Nat :=
  let x := phaseX p
  let c := (x+1)/10
  let d := inducedU4 z u
  2*y+c+d-10*((y+c)/10+(y+d)/10)

def nextFourth (p y z u v : Nat) : Nat :=
  fourthStep (phaseA p) (phaseX p) y
    (inducedU4 z u) (inducedV4 p y z u v)

def nextFifth (p y z u v : Nat) : Nat :=
  fifthStep (phaseA p) (phaseX p) y z u v

def jointCompatible (p y z u v : Nat) : Bool :=
  jointStep (phaseA p) (phaseX p)
    ((y+inducedU4 z u)/10)
    ((flatFourth p y z u+inducedV4 p y z u v)/10) ==
      (phaseA (nextPhase p),phaseX (nextPhase p))

/-- Sparse positive ranks; omitted states have rank zero.
Only transitions whose source and target both lack four prefix changes
must strictly decrease this rank. -/
def badRank (p y z : Nat) : Nat :=
  match p*361+y*19+z with
  | 180 => 1
  | 280 => 4
  | 320 => 1
  | 381 => 3
  | 421 => 3
  | 457 => 3
  | 461 => 3
  | 467 => 3
  | 471 => 3
  | 722 => 1
  | 742 => 1
  | 762 => 1
  | 782 => 2
  | 802 => 2
  | 822 => 1
  | 842 => 2
  | 862 => 1
  | 874 => 1
  | 875 => 1
  | 876 => 2
  | 877 => 1
  | 878 => 2
  | 879 => 1
  | 880 => 1
  | 881 => 2
  | 882 => 1
  | 883 => 2
  | 884 => 2
  | 885 => 1
  | 886 => 2
  | 887 => 1
  | 888 => 2
  | 889 => 2
  | 890 => 2
  | 891 => 1
  | 892 => 2
  | 902 => 1
  | 1266 => 1
  | 1270 => 1
  | 1275 => 1
  | 1279 => 1
  | 1285 => 1
  | 1289 => 1
  | 1294 => 1
  | 1298 => 1
  | 1301 => 1
  | 1302 => 1
  | 1303 => 1
  | 1304 => 2
  | 1305 => 1
  | 1306 => 1
  | 1307 => 1
  | 1308 => 2
  | 1309 => 1
  | 1310 => 1
  | 1313 => 1
  | 1317 => 1
  | 1323 => 1
  | 1327 => 1
  | 1332 => 1
  | 1336 => 1
  | 1342 => 1
  | 1346 => 1
  | 1355 => 1
  | 1361 => 1
  | 1365 => 1
  | 1370 => 1
  | 1374 => 1
  | 1380 => 1
  | 1384 => 1
  | 1387 => 1
  | 1388 => 1
  | 1389 => 2
  | 1390 => 1
  | 1391 => 1
  | 1392 => 1
  | 1393 => 2
  | 1394 => 1
  | 1395 => 1
  | 1396 => 1
  | 1399 => 1
  | 1403 => 1
  | 1408 => 1
  | 1412 => 1
  | 1418 => 1
  | 1422 => 1
  | 1427 => 1
  | 1431 => 1
  | 1437 => 5
  | 1441 => 5
  | _ => 0

/-- New finite certificate, to be checked by Lean's kernel.
It covers all4*19*19*2*2 original-lift parameter choices.
There is no evaluation of an earlier fourth-coordinate graph. -/
theorem finite_fifth_lift_rank :
    ∀ (p : Fin 4) (y z : Fin 19) (u v : Fin 2),
      badRank p.val y.val z.val≤5 ∧
      (jointCompatible p.val y.val z.val u.val v.val=true →
        let yy := nextFourth p.val y.val z.val u.val v.val
        let zz := nextFifth p.val y.val z.val u.val v.val
        yy<19 ∧ zz<19 ∧
        (fourChanges p.val y.val z.val=false →
          fourChanges (nextPhase p.val) yy zz=false →
          badRank (nextPhase p.val) yy zz<badRank p.val y.val z.val)) := by
  decide +kernel

#print axioms finite_fifth_lift_rank
end NeutralNineCap.AlternatingOverflowFifthRank
