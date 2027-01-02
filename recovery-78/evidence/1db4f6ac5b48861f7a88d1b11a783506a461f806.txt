import P196.Obstructions.ScalarSeams.Rank

/-! Finite arithmetic transducer certificate for the particular
one-gain FGFG scalar cycle. The analytic padded-word-to-graph adapter
is described in the companion note; this file certifies the finite
graph and exact two center tests, not the whole-row mask adapter. -/
namespace Fusion196.ScalarSeamFGFG
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Sheet := List Nat
def slot (s : Sheet) (i : Nat) : Nat := s[i]?.getD 0

/-- Triple: next full folded cut, emitted low digit, emitted high digit.
Sign 1 is positive sum minus radix; sign 0 is complement-subtract.
Only the initial low column of sign 0 has target 8, otherwise 9. -/
abbrev Out := Nat × Nat × Nat
def pair (pos ini cut q : Nat) : List Out :=
  let l := cut/3
  let h := cut%3
  let cap := if pos=1 then 1 else 2
  let t := if ini=1 then 8 else 9
  if l>cap ∨ h>cap then [] else
    let lo := if pos=1 then (q+l)%10 else (t+30-q-l)%10
    let ln := if pos=1 then (q+l)/10 else (q+l+lo-t)/10
    if ln>cap then [] else
      (List.range (cap+1)).filterMap fun hn =>
        let hi := if pos=1 then (q+hn)%10 else (39-q-hn)%10
        let hh := if pos=1 then (q+hn)/10 else (q+hi+hn-9)/10
        if hh=h then some (3*ln+hn,lo,hi) else none

def matched (cut : Nat) : Bool := decide (cut/3=cut%3)
def center (pos cut a : Nat) : Option Nat :=
  let l := cut/3
  let h := cut%3
  let q := 2*a
  let o := if pos=1 then (q+l)%10 else (39-q-l)%10
  let c := if pos=1 then (q+l)/10 else (q+l+o-9)/10
  if c=h then some o else none

/-- Common padded width L for first two rows, L-1 for last two.
State is [four cuts, pending high b, pending next low e]. -/
def initials (s1 s3 : Nat) : List Sheet :=
  (pair 0 1 0 4).flatMap fun x0 =>
    if x0.2.1=4 ∧ x0.2.2=5 then
      (pair s1 1 s1 9).flatMap fun x1 =>
        if x1.2.1=9 ∧ x1.2.2=0 then
          (List.range 9).flatMap fun en =>
            (pair 0 1 0 en).flatMap fun x2 =>
              (pair s3 1 s3 (x2.2.1+x2.2.2)).filterMap fun x3 =>
                if x3.2.1=4 ∧ (x3.2.2=4∨x3.2.2=5) then
                  some [x0.1,x1.1,x2.1,x3.1,x3.2.2,en]
                else none
        else []
    else []

def next (s1 s3 : Nat) (s : Sheet) : List Sheet :=
  let p0 := slot s 0
  let p1 := slot s 1
  let p2 := slot s 2
  let p3 := slot s 3
  let b := slot s 4
  let e := slot s 5
  (List.range 10).flatMap fun a =>
    (pair 0 0 p0 (a+b)).flatMap fun x0 =>
      (pair s1 0 p1 (x0.2.1+x0.2.2)).flatMap fun x1 =>
        if x1.2.1=e then
          (List.range 10).flatMap fun en =>
            (pair 0 0 p2 (en+x1.2.2)).flatMap fun x2 =>
              (pair s3 0 p3 (x2.2.1+x2.2.2)).filterMap fun x3 =>
                if x3.2.1=a then some [x0.1,x1.1,x2.1,x3.1,x3.2.2,en]
                else none
        else []

def oddEnd (s1 : Nat) (s : Sheet) : Bool :=
  if matched (slot s 2) && matched (slot s 3) then
    match center 0 (slot s 0) (slot s 4) with
    | none => false
    | some c => decide (center s1 (slot s 1) c = some (slot s 5))
  else false

def evenEnd (s1 s3 : Nat) (s : Sheet) : Bool :=
  (List.range 10).any fun a =>
    (pair 0 0 (slot s 0) (a+slot s 4)).any fun x0 =>
      if matched x0.1 then
        (pair s1 0 (slot s 1) (x0.2.1+x0.2.2)).any fun x1 =>
          if x1.2.1=slot s 5 ∧ matched x1.1=true then
            match center 0 (slot s 2) x1.2.2 with
            | none => false
            | some z => decide (center s3 (slot s 3) z=some a)
          else false
      else false

def cert00 : List Sheet := [
  [0,3,1,0,5,6],
  [0,3,1,1,4,6],
  [2,0,4,0,2,8],
  [2,0,4,1,1,8],
  [2,0,4,2,0,8],
  [2,1,4,0,2,9],
  [2,1,4,1,1,9],
  [2,1,4,2,0,9],
  [0,0,5,0,3,8],
  [0,0,5,1,2,8],
  [0,0,5,2,1,8],
  [0,0,3,0,3,9],
  [0,0,3,1,2,9],
  [0,0,3,2,1,9],
  [0,1,5,0,3,9],
  [0,1,5,1,2,9],
  [0,1,5,2,1,9],
  [2,0,5,3,3,3],
  [2,0,5,4,2,3],
  [2,0,5,5,1,3],
  [2,0,3,3,3,4],
  [2,0,3,4,2,4],
  [2,0,3,5,1,4],
  [2,1,5,3,3,4],
  [2,1,5,4,2,4],
  [2,1,5,5,1,4],
  [2,1,3,3,3,5],
  [2,1,3,4,2,5],
  [2,1,3,5,1,5],
  [2,2,5,3,3,5],
  [2,2,5,4,2,5],
  [2,2,5,5,1,5],
  [2,2,3,3,3,6],
  [2,2,3,4,2,6],
  [2,2,3,5,1,6],
  [0,0,4,3,4,4],
  [0,0,4,4,3,4],
  [0,0,4,5,2,4],
  [0,1,4,3,4,5],
  [0,1,4,4,3,5],
  [0,1,4,5,2,5],
  [0,2,4,3,4,6],
  [0,2,4,4,3,6],
  [0,2,4,5,2,6],
  [0,2,0,0,6,0],
  [0,2,0,1,5,0],
  [0,2,0,2,4,0],
  [2,3,5,0,0,9],
  [1,0,5,3,4,6],
  [1,0,5,4,3,6],
  [1,0,5,5,2,6],
  [1,0,3,3,4,7],
  [1,0,3,4,3,7],
  [1,0,3,5,2,7],
  [1,1,5,3,4,7],
  [1,1,5,4,3,7],
  [1,1,5,5,2,7],
  [1,1,3,3,4,8],
  [1,1,3,4,3,8],
  [1,1,3,5,2,8],
  [1,2,5,3,4,8],
  [1,2,5,4,3,8],
  [1,2,5,5,2,8],
  [1,2,3,3,4,9],
  [1,2,3,4,3,9],
  [1,2,3,5,2,9],
  [0,3,4,5,9,4],
  [0,4,4,5,9,5],
  [0,5,4,5,9,6],
  [4,3,3,3,0,1],
  [4,4,3,3,0,2],
  [4,5,3,3,0,3]
]

def cert01 : List Sheet := [
  [0,3,1,3,4,1],
  [0,3,1,4,5,1],
  [1,0,1,4,0,7],
  [1,1,1,4,0,8],
  [1,2,1,4,0,9]
]

def cert10 : List Sheet := [
  [0,1,1,0,5,6],
  [0,1,1,1,4,6]
]

def cert11 : List Sheet := [
  [0,1,1,3,4,1],
  [0,1,1,4,5,1]
]

theorem cert00_initial : ∀ s∈initials 0 0, s∈cert00 := by decide
theorem cert00_closed : ∀ s∈cert00, ∀ t∈next 0 0 s, t∈cert00 := by decide
theorem cert00_end : ∀ s∈cert00, oddEnd 0 s=false ∧ evenEnd 0 0 s=false := by decide
theorem cert01_initial : ∀ s∈initials 0 1, s∈cert01 := by decide
theorem cert01_closed : ∀ s∈cert01, ∀ t∈next 0 1 s, t∈cert01 := by decide
theorem cert01_end : ∀ s∈cert01, oddEnd 0 s=false ∧ evenEnd 0 1 s=false := by decide
theorem cert10_initial : ∀ s∈initials 1 0, s∈cert10 := by decide
theorem cert10_closed : ∀ s∈cert10, ∀ t∈next 1 0 s, t∈cert10 := by decide
theorem cert10_end : ∀ s∈cert10, oddEnd 1 s=false ∧ evenEnd 1 0 s=false := by decide
theorem cert11_initial : ∀ s∈initials 1 1, s∈cert11 := by decide
theorem cert11_closed : ∀ s∈cert11, ∀ t∈next 1 1 s, t∈cert11 := by decide
theorem cert11_end : ∀ s∈cert11, oddEnd 1 s=false ∧ evenEnd 1 1 s=false := by decide

inductive Reach (s1 s3 : Nat) : Sheet → Prop
  | root {s : Sheet} : s∈initials s1 s3 → Reach s1 s3 s
  | more {s t : Sheet} : Reach s1 s3 s → t∈next s1 s3 s → Reach s1 s3 t

theorem noEnd_cert {s1 s3 : Nat} (cert : List Sheet)
    (hi : ∀ s∈initials s1 s3, s∈cert)
    (hc : ∀ s∈cert, ∀ t∈next s1 s3 s, t∈cert)
    (he : ∀ s∈cert, oddEnd s1 s=false ∧ evenEnd s1 s3 s=false)
    (s : Sheet) (hr : Reach s1 s3 s) :
      oddEnd s1 s=false ∧ evenEnd s1 s3 s=false := by
  have hm : s∈cert := by
    induction hr with
    | root h => exact hi _ h
    | more _ h ih => exact hc _ ih _ h
  exact he _ hm

theorem all_four_empty (s : Sheet) :
    (Reach 0 0 s → oddEnd 0 s=false ∧ evenEnd 0 0 s=false) ∧
    (Reach 0 1 s → oddEnd 0 s=false ∧ evenEnd 0 1 s=false) ∧
    (Reach 1 0 s → oddEnd 1 s=false ∧ evenEnd 1 0 s=false) ∧
    (Reach 1 1 s → oddEnd 1 s=false ∧ evenEnd 1 1 s=false) :=
  ⟨noEnd_cert cert00 cert00_initial cert00_closed cert00_end s,
   noEnd_cert cert01 cert01_initial cert01_closed cert01_end s,
   noEnd_cert cert10 cert10_initial cert10_closed cert10_end s,
   noEnd_cert cert11 cert11_initial cert11_closed cert11_end s⟩

#print axioms all_four_empty
end Fusion196.ScalarSeamFGFG
