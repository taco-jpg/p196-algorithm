import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_3.Data
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_2.Basic

namespace N228RootPrefix174133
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

def indices4 : List (Nat × Nat) := [(1,1),(2,2),(3,4),(0,0)]

theorem indexed4 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 prefixes4 indices4 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 4)
    prefixes4 prefixes5 indices4 Q Z
    (by decide) (by decide) (by decide) indexed4 hp hE

def indices5 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9)]

theorem indexed5 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 prefixes5 indices5 = true := by
  decide +kernel

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 5)
    prefixes5 prefixes6 indices5 Q Z
    (by decide) (by decide) (by decide) indexed5 hp hE

def indices6 : List (Nat × Nat) := [(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)]

theorem indexed6 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 prefixes6 indices6 = true := by
  decide +kernel

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 6)
    prefixes6 prefixes7 indices6 Q Z
    (by decide) (by decide) (by decide) indexed6 hp hE

def indices7 : List (Nat × Nat) := [(7,8),(9,10),(1,2),(3,4),(5,6),(0,11),(12,13),(14,15),(16,17),(18,19),(20,21)]

theorem indexed7 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 prefixes7 indices7 = true := by
  decide +kernel

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 7)
    prefixes7 prefixes8 indices7 Q Z
    (by decide) (by decide) (by decide) indexed7 hp hE

def indices8 : List (Nat × Nat) := [(5,12),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(2,2),(3,3),(4,4),(0,1),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,23),(14,14)]

theorem indexed8 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 prefixes8 indices8 = true := by
  decide +kernel

theorem step8 (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 8)
    prefixes8 prefixes9 indices8 Q Z
    (by decide) (by decide) (by decide) indexed8 hp hE

def indices9 : List (Nat × Nat) := [(1,2),(0,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(17,18),(19,20),(21,22),(23,24),(16,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,47),(45,46)]

theorem indexed9 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 prefixes9 indices9 = true := by
  decide +kernel

theorem step9 (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 9)
    prefixes9 prefixes10 indices9 Q Z
    (by decide) (by decide) (by decide) indexed9 hp hE

def indices10 : List (Nat × Nat) := [(1,2),(0,0),(1,1),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(13,13),(14,14),(15,15),(16,16),(19,20),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,32),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(33,33),(34,34),(35,36)]

theorem indexed10 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 prefixes10 indices10 = true := by
  decide +kernel

theorem step10 (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 10)
    prefixes10 prefixes11 indices10 Q Z
    (by decide) (by decide) (by decide) indexed10 hp hE

def indices11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(0,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(23,24),(22,25),(26,27),(28,29)]

theorem indexed11 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 prefixes11 indices11 = true := by
  decide +kernel

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 11)
    prefixes11 prefixes12 indices11 Q Z
    (by decide) (by decide) (by decide) indexed11 hp hE

/-- The first twelve actual edges reach the existing phase12 family;
the eleven later transfer theorems are reused on the same actual words. -/
theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,3] ++ T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,3],by decide,T,hroot⟩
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
  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (Q 12) := by
    simpa only [prefixes12_eq_old] using h12
  have h13 := N228RootPrefix174132.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12old
  have h14 := N228RootPrefix174132.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix174132.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix174132.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix174132.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix174132.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix174132.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix174132.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem no_original_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,3] ++ T)
    (hE : ∀ t, t < 23 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_twenty_three Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

theorem first228_no_prefix174133 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,3] ++ T := by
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
#print axioms first228_no_prefix174133
end N228RootPrefix174133
