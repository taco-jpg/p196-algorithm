import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_2.Data
import P196.ThreeLapSeamCycles.IndexedPrefixCertificate.Basic
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228RootPrefix174132
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

def indices0 : List (Nat × Nat) := [(0,0)]

theorem indexed0 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 prefixes0 indices0 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    prefixes0 prefixes1 indices0 Q Z
    (by decide) (by decide) (by decide) indexed0 hp hE

def indices1 : List (Nat × Nat) := [(0,1)]

theorem indexed1 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 prefixes1 indices1 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 1)
    prefixes1 prefixes2 indices1 Q Z
    (by decide) (by decide) (by decide) indexed1 hp hE

def indices2 : List (Nat × Nat) := [(0,0),(1,1)]

theorem indexed2 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 prefixes2 indices2 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 2)
    prefixes2 prefixes3 indices2 Q Z
    (by decide) (by decide) (by decide) indexed2 hp hE

def indices3 : List (Nat × Nat) := [(0,1),(2,3)]

theorem indexed3 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 prefixes3 indices3 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 3)
    prefixes3 prefixes4 indices3 Q Z
    (by decide) (by decide) (by decide) indexed3 hp hE

def indices4 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3)]

theorem indexed4 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 prefixes4 indices4 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 4)
    prefixes4 prefixes5 indices4 Q Z
    (by decide) (by decide) (by decide) indexed4 hp hE

def indices5 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7)]

theorem indexed5 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 prefixes5 indices5 = true := by
  decide +kernel

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 5)
    prefixes5 prefixes6 indices5 Q Z
    (by decide) (by decide) (by decide) indexed5 hp hE

def indices6 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,8),(0,0)]

theorem indexed6 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 prefixes6 indices6 = true := by
  decide +kernel

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 6)
    prefixes6 prefixes7 indices6 Q Z
    (by decide) (by decide) (by decide) indexed6 hp hE

def indices7 : List (Nat × Nat) := [(1,2),(3,4),(0,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17)]

theorem indexed7 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 prefixes7 indices7 = true := by
  decide +kernel

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 7)
    prefixes7 prefixes8 indices7 Q Z
    (by decide) (by decide) (by decide) indexed7 hp hE

def indices8 : List (Nat × Nat) := [(0,5),(1,1),(2,2),(3,3),(4,4),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,16),(7,7),(8,8),(9,9)]

theorem indexed8 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 prefixes8 indices8 = true := by
  decide +kernel

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 8)
    prefixes8 prefixes9 indices8 Q Z
    (by decide) (by decide) (by decide) indexed8 hp hE

def indices9 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(4,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,32),(30,31)]

theorem indexed9 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 prefixes9 indices9 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 9)
    prefixes9 prefixes10 indices9 Q Z
    (by decide) (by decide) (by decide) indexed9 hp hE

def indices10 : List (Nat × Nat) := [(0,0),(1,1),(4,4),(5,5),(6,7),(2,2),(3,3),(4,4),(5,5),(6,6),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,19),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(20,20),(21,21),(22,23)]

theorem indexed10 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 prefixes10 indices10 = true := by
  decide +kernel

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 10)
    prefixes10 prefixes11 indices10 Q Z
    (by decide) (by decide) (by decide) indexed10 hp hE

def indices11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(0,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(23,24),(22,25),(26,27),(28,29)]

theorem indexed11 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 prefixes11 indices11 = true := by
  decide +kernel

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 11)
    prefixes11 prefixes12 indices11 Q Z
    (by decide) (by decide) (by decide) indexed11 hp hE

def indices12 : List (Nat × Nat) := [(3,4),(0,0),(1,1),(2,2),(3,3),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,15),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(17,18),(16,16),(17,17),(19,19),(20,20),(21,21),(22,22),(23,23)]

theorem indexed12 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 prefixes12 indices12 = true := by
  decide +kernel

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 12)
    prefixes12 prefixes13 indices12 Q Z
    (by decide) (by decide) (by decide) indexed12 hp hE

def indices13 : List (Nat × Nat) := [(0,1),(2,3),(4,9),(5,6),(7,8),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,31),(25,26),(27,28),(29,30),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47)]

theorem indexed13 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 prefixes13 indices13 = true := by
  decide +kernel

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 13)
    prefixes13 prefixes14 indices13 Q Z
    (by decide) (by decide) (by decide) indexed13 hp hE

def indices14 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(14,14),(15,15),(16,16),(17,17),(18,18),(19,20),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45)]

theorem indexed14 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 prefixes14 indices14 = true := by
  decide +kernel

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 14)
    prefixes14 prefixes15 indices14 Q Z
    (by decide) (by decide) (by decide) indexed14 hp hE

def indices15 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40)]

theorem indexed15 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 prefixes15 indices15 = true := by
  decide +kernel

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 15)
    prefixes15 prefixes16 indices15 Q Z
    (by decide) (by decide) (by decide) indexed15 hp hE

def indices16 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(4,5),(1,1),(2,2),(3,3),(6,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,18),(9,9),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,37),(28,28),(29,29),(30,30),(31,31),(32,32)]

theorem indexed16 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 prefixes16 indices16 = true := by
  decide +kernel

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 16)
    prefixes16 prefixes17 indices16 Q Z
    (by decide) (by decide) (by decide) indexed16 hp hE

def indices17 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,11),(9,10),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,36),(27,28),(29,30),(31,32),(33,34),(35,36),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed17 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 prefixes17 indices17 = true := by
  decide +kernel

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 17)
    prefixes17 prefixes18 indices17 Q Z
    (by decide) (by decide) (by decide) indexed17 hp hE

def indices18 : List (Nat × Nat) := [(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(25,25),(26,26),(27,27),(28,29),(0,0),(1,1),(2,2),(3,3),(13,13),(4,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(15,16)]

theorem indexed18 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 prefixes18 indices18 = true := by
  decide +kernel

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 18)
    prefixes18 prefixes19 indices18 Q Z
    (by decide) (by decide) (by decide) indexed18 hp hE

def indices19 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(14,15),(16,17),(18,19),(13,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(36,37),(35,38),(39,40),(41,42)]

theorem indexed19 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 prefixes19 indices19 = true := by
  decide +kernel

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 19)
    prefixes19 prefixes20 indices19 Q Z
    (by decide) (by decide) (by decide) indexed19 hp hE

def indices20 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(16,17),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(19,19),(20,20),(21,21),(22,22),(23,23),(30,31),(29,29),(30,30),(32,32),(33,33),(34,34),(35,35),(36,36)]

theorem indexed20 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 prefixes20 indices20 = true := by
  decide +kernel

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 20)
    prefixes20 prefixes21 indices20 Q Z
    (by decide) (by decide) (by decide) indexed20 hp hE

def indices21 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,35),(31,32),(33,34),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,57),(51,52),(53,54),(55,56),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73)]

theorem indexed21 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 prefixes21 indices21 = true := by
  decide +kernel

theorem step21 (Q Z : List Nat) (hE : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 21)
    prefixes21 prefixes22 indices21 Q Z
    (by decide) (by decide) (by decide) indexed21 hp hE

def indices22 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 prefixes22 indices22 = true := by
  decide +kernel

theorem step22 (Q Z : List Nat) (hE : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 22)
    prefixes22 prefixes23 indices22 Q Z
    (by decide) (by decide) (by decide) indexed22 hp hE

/-- Twenty-three shared actual original opening edges exclude this four-cell
prefix, with arbitrary remaining suffix and no mass or entry condition. -/
theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,2] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,2],by decide,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,2] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Roots0,76,152 are independently indexed; their words need not coincide. -/
theorem first228_no_prefix174132 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,2] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_twenty_three
#print axioms no_original_twenty_three
#print axioms first228_no_prefix174132
end N228RootPrefix174132
