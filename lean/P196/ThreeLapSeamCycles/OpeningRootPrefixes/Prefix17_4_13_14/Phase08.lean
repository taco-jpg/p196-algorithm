import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Phase04

namespace N228RootPrefix1741314
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def middle8Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,27),(28,28),(29,29),(30,30)]

theorem middle8_checked : N228IndexedPrefixCertificate.check
    (tableFrame 8) middle9 middle8 middle8Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 8) middle9
      [[2,9,17,10],[2,9,17,11],[2,9,17,12],[2,9,17,13],[2,9,17,14],[2,9,17,15],[2,9,17,16],[2,9,17,17],[3,4,14,1],[3,4,14,2],[3,4,14,3],[3,4,14,4],[3,4,14,5],[3,4,14,6],[3,4,14,7],[3,4,14,8],[3,6,12,5],[3,6,12,6],[3,6,12,7],[3,6,12,8],[3,6,14,11],[3,6,14,12],[3,6,14,13],[3,6,14,14]] [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 8) middle9
      [[3,6,14,15],[3,6,14,16],[3,6,15,9],[3,6,15,17],[3,6,15,18],[3,6,16,0]] [(24,24),(25,25),(26,27),(28,28),(29,29),(30,30)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 h1)

theorem middle8_transfer (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix middle8 Q) : HasPrefix middle9 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 8)
    middle8 middle9 middle8Indices Q Z
    (by decide) (by decide) (by decide) middle8_checked hp hE

def middle9Indices : List (Nat × Nat) := [(0,10),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(18,19),(20,21),(22,23),(24,33),(25,26),(27,28),(29,30),(31,32),(16,17),(15,34),(35,36),(37,38),(40,41),(42,43),(39,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60)]

theorem middle9_checked : N228IndexedPrefixCertificate.check
    (tableFrame 9) middle10 middle9 middle9Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 9) middle10
      [[10,12,7,9],[10,12,7,10],[10,12,7,11],[10,12,7,12],[10,12,7,13],[10,12,7,14],[10,12,7,15],[10,12,7,16],[11,7,9,6],[11,7,9,7],[11,7,9,8],[11,7,9,9],[11,7,9,10],[11,7,9,11],[11,7,9,12],[11,7,9,13],[11,9,9,8],[11,9,9,9],[11,9,9,10],[11,9,9,11],[11,9,11,7],[11,9,11,8],[11,9,11,9],[11,9,11,10]] [(0,10),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(18,19),(20,21),(22,23),(24,33),(25,26),(27,28),(29,30),(31,32),(16,17),(15,34),(35,36),(37,38),(40,41),(42,43),(39,44),(45,46)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 9) middle10
      [[11,9,11,11],[11,9,11,12],[11,9,12,5],[11,9,12,6],[11,9,12,14],[11,9,12,15],[11,9,13,7]] [(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 h1)

theorem middle9_transfer (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix middle9 Q) : HasPrefix middle10 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 9)
    middle9 middle10 middle9Indices Q Z
    (by decide) (by decide) (by decide) middle9_checked hp hE

def middle10Indices : List (Nat × Nat) := [(0,0),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(1,2),(3,3),(4,4),(5,5),(6,6),(28,31),(29,29),(30,30),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(18,27),(32,32),(33,33),(34,34),(35,35),(36,36),(40,41),(37,37),(38,38),(39,39),(40,40),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(56,57),(53,53),(54,54),(55,55),(58,58),(59,59)]

theorem middle10_checked : N228IndexedPrefixCertificate.check
    (tableFrame 10) middle11 middle10 middle10Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 10) middle11
      [[2,5,15,18],[2,5,16,0],[2,5,16,1],[2,5,16,2],[2,5,16,3],[2,5,16,4],[2,5,16,5],[2,5,16,6],[2,5,16,7],[2,5,16,8],[2,5,16,9],[2,5,16,10],[2,5,16,11],[2,5,16,12],[2,5,16,13],[3,9,9,9],[3,9,9,17],[3,9,9,18],[3,15,18,12],[3,15,18,13],[3,15,18,14],[3,15,18,15],[3,15,18,16],[3,15,18,17]] [(0,0),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(1,2),(3,3),(4,4),(5,5),(6,6),(28,31),(29,29),(30,30),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 10) middle11
      [[3,15,18,18],[3,16,9,0],[3,16,9,1],[3,16,9,2],[3,16,9,3],[3,16,9,4],[3,16,9,5],[3,16,9,6],[3,16,9,7],[3,16,9,9],[4,0,0,0],[4,0,0,1],[4,0,0,2],[4,0,0,3],[4,0,0,4],[4,0,3,9],[4,0,3,15],[4,0,3,16],[4,0,3,17],[4,0,3,18],[4,0,4,0],[4,0,4,1],[4,0,4,2],[4,0,4,3]] [(17,17),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(18,27),(32,32),(33,33),(34,34),(35,35),(36,36),(40,41),(37,37),(38,38),(39,39),(40,40),(42,42),(43,43),(44,44),(45,45)] = true := by
    decide +kernel
  have h2 : N228IndexedPrefixCertificate.check (tableFrame 10) middle11
      [[4,0,4,4],[4,0,4,5],[4,0,4,6],[4,0,5,11],[4,0,5,12],[4,0,5,13],[4,0,5,14],[4,0,6,9],[4,0,6,10],[4,0,6,11],[4,0,6,12],[4,0,7,15],[4,0,7,16]] [(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(52,52),(56,57),(53,53),(54,54),(55,55),(58,58),(59,59)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 (check_append _ _ _ _ _ _ h1 h2))

theorem middle10_transfer (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix middle10 Q) : HasPrefix middle11 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 10)
    middle10 middle11 middle10Indices Q Z
    (by decide) (by decide) (by decide) middle10_checked hp hE

def middle11Indices : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,50),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(62,63),(64,65),(61,66),(67,68),(69,70),(71,72),(73,74),(75,76),(77,86),(78,79),(80,81),(82,83),(84,85),(87,88),(89,90),(91,92),(93,94),(95,96),(97,100),(98,99),(101,102),(103,104),(105,108),(106,107),(109,110),(111,112),(113,114),(115,116),(117,118),(123,124),(125,126)]

theorem middle11_checked : N228IndexedPrefixCertificate.check
    (tableFrame 11) N228RootPrefix1741359.prefixes12 middle11 middle11Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 11) N228RootPrefix1741359.prefixes12
      [[8,7,11,15],[8,7,12,6],[8,7,12,7],[8,7,12,8],[8,7,12,9],[8,7,12,10],[8,7,12,11],[8,7,12,12],[8,7,12,13],[8,7,12,14],[8,7,12,15],[9,9,15,12],[9,9,15,13],[9,9,15,14],[9,9,15,15],[9,9,15,16],[9,9,15,17],[9,9,15,18],[9,10,6,9],[9,10,6,10],[9,10,6,11],[9,10,6,12],[9,10,6,13],[9,10,6,14]] [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,50),(41,42),(43,44),(45,46),(47,48),(49,50)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 11) N228RootPrefix1741359.prefixes12
      [[9,10,6,15],[9,10,6,16],[9,10,6,17],[9,10,7,0],[9,12,18,18],[9,13,9,7],[9,13,9,8],[9,13,9,9],[10,4,0,0],[10,4,0,1],[10,4,0,2],[10,4,0,3],[10,4,0,4],[10,4,3,9],[10,4,3,10],[10,4,3,11],[10,4,3,12],[10,4,3,13],[10,4,4,4],[10,4,4,5],[10,4,4,6],[10,4,4,7],[10,4,4,8],[10,4,4,9]] [(51,52),(53,54),(55,56),(57,58),(59,60),(62,63),(64,65),(61,66),(67,68),(69,70),(71,72),(73,74),(75,76),(77,86),(78,79),(80,81),(82,83),(84,85),(87,88),(89,90),(91,92),(93,94),(95,96),(97,100)] = true := by
    decide +kernel
  have h2 : N228IndexedPrefixCertificate.check (tableFrame 11) N228RootPrefix1741359.prefixes12
      [[10,4,4,10],[10,4,5,7],[10,4,5,8],[10,4,5,9],[10,4,5,10],[10,4,6,7],[10,4,6,8],[10,4,6,9],[10,4,6,15],[10,4,6,16],[10,4,7,13],[10,4,7,14]] [(98,99),(101,102),(103,104),(105,108),(106,107),(109,110),(111,112),(113,114),(115,116),(117,118),(123,124),(125,126)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 (check_append _ _ _ _ _ _ h1 h2))

theorem middle11_transfer (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix middle11 Q) : HasPrefix N228RootPrefix1741359.prefixes12 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 11)
    middle11 N228RootPrefix1741359.prefixes12 middle11Indices Q Z
    (by decide) (by decide) (by decide) middle11_checked hp hE

def high8Indices : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,7),(8,8),(9,9),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(10,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18)]

theorem high8_checked : N228IndexedPrefixCertificate.check
    (tableFrame 8) high9 high8 high8Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 8) high9
      [[3,6,14,11],[3,6,14,12],[3,6,14,13],[3,6,14,14],[3,6,14,15],[3,6,14,16],[3,6,15,9],[3,6,15,17],[3,6,15,18],[3,6,16,0],[3,6,16,1],[3,6,16,2],[3,6,16,3],[3,6,16,4],[3,6,16,5],[3,6,16,6],[3,6,16,7],[3,6,16,8],[3,6,16,9],[3,6,16,10],[3,6,16,11],[3,6,16,12],[3,6,16,13],[3,6,16,14]] [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,7),(8,8),(9,9),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(10,11),(12,12),(13,13),(14,14),(15,15),(16,16)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 8) high9
      [[3,6,16,15],[3,6,16,16]] [(17,17),(18,18)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 h1)

theorem high8_transfer (Q Z : List Nat) (hE : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix high8 Q) : HasPrefix high9 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 8)
    high8 high9 high8Indices Q Z
    (by decide) (by decide) (by decide) high8_checked hp hE

def high9Indices : List (Nat × Nat) := [(1,2),(3,4),(0,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(21,22),(23,24),(25,26),(20,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39)]

theorem high9_checked : N228IndexedPrefixCertificate.check
    (tableFrame 9) high10 high9 high9Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 9) high10
      [[11,9,11,7],[11,9,11,8],[11,9,11,9],[11,9,11,10],[11,9,11,11],[11,9,11,12],[11,9,12,5],[11,9,12,6],[11,9,12,14],[11,9,12,15],[11,9,13,6],[11,9,13,7],[11,9,13,8],[11,9,13,9],[11,9,13,10],[11,9,13,11],[11,9,13,12],[11,9,13,13],[11,9,13,14],[11,9,13,15]] [(1,2),(3,4),(0,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(21,22),(23,24),(25,26),(20,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39)] = true := by
    decide +kernel
  exact h0

theorem high9_transfer (Q Z : List Nat) (hE : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix high9 Q) : HasPrefix high10 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 9)
    high9 high10 high9Indices Q Z
    (by decide) (by decide) (by decide) high9_checked hp hE

def high10Indices : List (Nat × Nat) := [(3,4),(0,0),(1,1),(2,2),(3,3),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(19,20),(16,16),(17,17),(18,18),(26,27),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,38),(29,29),(30,30),(31,31)]

theorem high10_checked : N228IndexedPrefixCertificate.check
    (tableFrame 10) high11 high10 high10Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 10) high11
      [[4,0,3,9],[4,0,3,15],[4,0,3,16],[4,0,3,17],[4,0,3,18],[4,0,4,0],[4,0,4,1],[4,0,4,2],[4,0,4,3],[4,0,4,4],[4,0,4,5],[4,0,4,6],[4,0,5,11],[4,0,5,12],[4,0,5,13],[4,0,5,14],[4,0,6,9],[4,0,6,10],[4,0,6,11],[4,0,6,12],[4,0,7,9],[4,0,7,13],[4,0,7,14],[4,0,7,15]] [(3,4),(0,0),(1,1),(2,2),(3,3),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(19,20),(16,16),(17,17),(18,18),(26,27),(21,21),(22,22),(23,23)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 10) high11
      [[4,0,7,16],[4,0,7,17],[4,0,7,18],[4,0,8,0],[4,0,8,1],[4,0,8,2],[4,0,8,3],[4,0,8,4],[4,0,8,5],[4,0,8,6],[4,0,8,7],[4,0,8,8],[4,0,8,9],[4,0,8,10],[4,0,8,11],[4,0,8,12]] [(24,24),(25,25),(26,26),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,38),(29,29),(30,30),(31,31)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 h1)

theorem high10_transfer (Q Z : List Nat) (hE : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix high10 Q) : HasPrefix high11 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 10)
    high10 high11 high10Indices Q Z
    (by decide) (by decide) (by decide) high10_checked hp hE

def high11Indices : List (Nat × Nat) := [(0,9),(1,2),(3,4),(5,6),(7,8),(10,11),(12,13),(14,15),(16,17),(18,19),(20,23),(21,22),(24,25),(26,27),(28,31),(29,30),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,68),(59,60),(61,62),(63,64),(65,66),(67,68),(69,70),(71,72),(73,74),(75,76)]

theorem high11_checked : N228IndexedPrefixCertificate.check
    (tableFrame 11) high12 high11 high11Indices = true := by
  have h0 : N228IndexedPrefixCertificate.check (tableFrame 11) high12
      [[10,4,3,9],[10,4,3,10],[10,4,3,11],[10,4,3,12],[10,4,3,13],[10,4,4,4],[10,4,4,5],[10,4,4,6],[10,4,4,7],[10,4,4,8],[10,4,4,9],[10,4,4,10],[10,4,5,7],[10,4,5,8],[10,4,5,9],[10,4,5,10],[10,4,6,7],[10,4,6,8],[10,4,6,9],[10,4,6,15],[10,4,6,16],[10,4,7,11],[10,4,7,12],[10,4,7,13]] [(0,9),(1,2),(3,4),(5,6),(7,8),(10,11),(12,13),(14,15),(16,17),(18,19),(20,23),(21,22),(24,25),(26,27),(28,31),(29,30),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47)] = true := by
    decide +kernel
  have h1 : N228IndexedPrefixCertificate.check (tableFrame 11) high12
      [[10,4,7,14],[10,4,7,15],[10,4,7,16],[10,4,7,17],[10,4,8,8],[10,4,8,9],[10,4,8,10],[10,4,8,11],[10,4,8,12],[10,4,8,13],[10,4,8,14],[10,4,8,15],[10,4,8,16],[10,4,8,17],[10,4,8,18]] [(48,49),(50,51),(52,53),(54,55),(56,57),(58,68),(59,60),(61,62),(63,64),(65,66),(67,68),(69,70),(71,72),(73,74),(75,76)] = true := by
    decide +kernel
  exact (check_append _ _ _ _ _ _ h0 h1)

theorem high11_transfer (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix high11 Q) : HasPrefix high12 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 11)
    high11 high12 high11Indices Q Z
    (by decide) (by decide) (by decide) high11_checked hp hE

#print axioms high11_transfer
end N228RootPrefix1741314
