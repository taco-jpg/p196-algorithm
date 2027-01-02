import Std
namespace WeightedFlatFirstSource
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Lexicographic reachable-state order; see verify.py for construction from the literal columns.
def ff : Array (List (Nat × Nat)) := #[[(0,15),(1,15)],
  [(1,10),(2,35),(3,35)],
  [(0,15),(1,10),(2,10)],
  [(2,35),(3,40)]]
def fg : Array (List (Nat × Nat)) := #[[(0,1),(1,1)],
  [(4,6),(5,6)],
  [(0,1),(1,1)],
  [(4,6),(5,6)],
  [(6,9),(7,9)],
  [(12,4),(13,4)],
  [],
  [(2,6),(3,6)],
  [],
  [(2,6),(3,6)],
  [(10,10),(11,10)],
  [(8,4),(9,4)],
  [(10,10),(11,10)],
  [(8,4),(9,4)]]
def vf : Array Nat := #[284353681,737675106,264742011,662214301]
def vg : Array Nat := #[1775619,16623073,1775619,16623073,9252163,20790105,1,10653709,1,10653709,51975261,4112073,51975261,4112073]
def ef : Array Nat := #[1,0,0,1]
def of' : Array Nat := #[3,3,2,2]
def eg : Array Nat := #[1,0,0,1,0,0,0,0,0,0,1,0,0,1]
def og : Array Nat := #[1,0,1,0,1,0,0,0,0,0,0,0,0,0]
def row (B : Array (List (Nat × Nat))) (v : Array Nat) (i : Nat) : Nat :=
  (B[i]?.getD []).foldl (fun a (j,w) => a+w*(v[j]?.getD 0)) 0
def check (B : Array (List (Nat × Nat))) (v e o : Array Nat) (rate ce co : Nat) : Bool :=
  (List.range v.size).all fun i => decide
    (row B v i ≤ rate*(v[i]?.getD 0) ∧
    ce*(e[i]?.getD 0) ≤ v[i]?.getD 0 ∧
    co*(o[i]?.getD 0) ≤ v[i]?.getD 0)
theorem ff_certificate : check ff vf ef of' 54 284353681 94784560 = true := by decide
theorem fg_certificate : check fg vg eg og 11 1775619 1775619 = true := by decide
theorem constants : 284353681 ≤ 4*94784560 ∧ 16623073 ≤ 10*1775619 := by decide
theorem flat_mirror_carry (a b c d : Int)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (h : a-b=10*(c-d)) : a=b ∧ c=d := by omega
#print axioms ff_certificate
#print axioms fg_certificate
#print axioms flat_mirror_carry
end WeightedFlatFirstSource
