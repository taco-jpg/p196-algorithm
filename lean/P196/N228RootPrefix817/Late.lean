import P196.N228RootPrefix817.Data
import P196.N228IndexedPrefixCertificate.Basic
import P196.N76LiteralBridge.Adapter

namespace N228RootPrefix817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def indices12 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(7,8),(4,4),(5,5),(6,6),(7,7),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,19),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(21,22),(20,20),(21,21),(23,23),(24,24),(25,25),(26,26),(27,27),(53,53),(54,54),(55,57),(56,56),(30,30),(31,31),(32,32),(28,29),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(33,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(45,45),(46,46),(47,47),(48,48),(44,45),(49,49),(50,50),(51,51),(52,52),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64),(65,65),(76,77),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(76,76),(78,78),(79,79),(80,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(90,90),(94,95),(91,91),(92,92),(93,93),(99,100),(96,96),(97,97),(98,98),(99,99),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(107,107),(108,108),(109,109),(110,111),(102,102),(103,103),(104,104),(105,105),(106,106),(115,116),(112,112),(113,113),(114,114),(115,115),(117,117),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(125,125),(126,127),(118,118),(119,119),(120,120),(121,121),(122,122),(123,123),(124,124),(128,129),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,74),(75,75),(66,67),(68,68),(143,143),(144,144),(145,145),(146,146),(147,157),(148,148),(149,149),(150,150),(151,151),(152,152),(153,153),(154,154),(155,155),(156,156),(131,131),(132,132),(133,133),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(130,131),(132,132),(133,133),(134,134),(135,135),(136,136),(137,137),(138,138),(139,139),(140,140),(141,142),(158,158),(159,159),(160,160)]

theorem indexed12 : N228IndexedPrefixCertificate.check
    (tableFrame 12) prefixes13 prefixes12 indices12 = true := by
  decide +kernel

theorem check12 : stepCheck (tableFrame 12) prefixes12 prefixes13 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 12) prefixes13 prefixes12 indices12 indexed12

theorem step12 (Q Z : List Nat) (hE : Accept (tableFrame 12) Q Z)
    (hp : HasPrefix prefixes12 Q) : HasPrefix prefixes13 Z :=
  transfer (tableFrame 12) prefixes12 prefixes13 Q Z (by decide)
    (by decide) (by decide) check12 hp hE

def indices13 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,17),(13,14),(15,16),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,39),(33,34),(35,36),(37,38),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73),(74,112),(103,104),(105,106),(107,108),(109,110),(111,112),(113,114),(76,77),(78,79),(80,81),(75,82),(83,84),(85,86),(87,88),(89,90),(91,92),(93,94),(95,96),(97,98),(99,100),(101,102),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(129,130),(131,132),(133,134),(135,136),(137,138),(139,140),(141,142),(143,144),(145,146),(147,148),(149,154),(150,151),(152,153),(155,156),(157,158),(159,160),(161,162),(163,164),(165,166),(167,168),(169,172),(170,171),(173,174),(175,176),(177,178),(179,180),(181,182),(183,184),(185,186),(187,188),(189,190),(249,250),(251,252),(253,254),(255,256),(257,258),(192,193),(194,195),(196,197),(191,198),(199,200),(201,202),(203,204),(205,206),(207,208),(209,210),(211,212),(213,214),(215,216),(217,218),(219,220),(221,222),(224,225),(223,226),(227,228),(229,230),(231,232),(233,234),(235,236),(237,238),(239,240),(241,242),(243,244),(245,246),(247,248),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed13 : N228IndexedPrefixCertificate.check
    (tableFrame 13) prefixes14 prefixes13 indices13 = true := by
  decide +kernel

theorem check13 : stepCheck (tableFrame 13) prefixes13 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14 prefixes13 indices13 indexed13

theorem step13 (Q Z : List Nat) (hE : Accept (tableFrame 13) Q Z)
    (hp : HasPrefix prefixes13 Q) : HasPrefix prefixes14 Z :=
  transfer (tableFrame 13) prefixes13 prefixes14 Q Z (by decide)
    (by decide) (by decide) check13 hp hE

def indices14 : List (Nat × Nat) := [(131,131),(132,132),(133,133),(134,134),(135,135),(136,137),(129,129),(130,130),(149,149),(150,150),(151,151),(152,152),(153,153),(154,154),(155,155),(156,156),(157,157),(163,164),(168,168),(169,169),(170,170),(171,171),(172,172),(173,174),(165,165),(166,166),(167,167),(168,168),(169,169),(170,170),(171,171),(172,172),(173,173),(175,175),(176,176),(177,177),(178,178),(179,179),(180,180),(184,185),(186,186),(187,187),(188,188),(189,189),(190,190),(191,191),(194,194),(195,196),(197,197),(198,198),(199,199),(200,200),(201,201),(202,202),(203,203),(204,204),(2,2),(3,3),(4,4),(0,1),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(38,39),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(40,40),(41,41),(42,42),(46,46),(47,47),(48,48),(49,49),(50,51),(43,43),(44,44),(45,45),(52,52),(53,53),(54,54),(55,55),(56,56),(57,57),(58,58),(59,59),(60,61),(62,62),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(20,30),(31,31),(32,32),(110,110),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(117,118),(109,109),(110,110),(111,111),(112,112),(113,113),(114,114),(115,115),(116,116),(64,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(63,64),(65,65),(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(75,75),(76,76),(77,77),(78,78),(74,75),(84,84),(85,85),(86,86),(87,87),(88,88),(79,80),(81,81),(82,82),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(91,91),(92,92),(90,91),(93,93),(94,94),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(104,104),(105,105),(106,106),(114,114),(115,115),(116,116),(107,108),(136,137),(131,131),(132,132),(133,133),(134,134),(135,135),(136,136),(138,138),(139,139),(140,140),(141,141),(142,142),(143,143),(144,144),(145,145),(146,146),(147,148),(139,139),(140,140),(141,141),(142,142),(143,143),(161,161),(162,162),(163,164),(155,155),(156,156),(157,157),(158,158),(159,159),(160,160),(161,161),(173,174),(172,172),(173,173),(175,175),(176,176),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(184,185),(176,176),(177,177),(178,178),(179,179),(180,180),(181,181),(182,182),(183,183),(184,184),(192,192),(193,193),(195,196),(120,120),(121,121),(122,122),(123,123),(124,124),(125,125),(126,126),(127,127),(119,128),(129,129),(130,130)]

theorem indexed14 : N228IndexedPrefixCertificate.check
    (tableFrame 14) prefixes15 prefixes14 indices14 = true := by
  decide +kernel

theorem check14 : stepCheck (tableFrame 14) prefixes14 prefixes15 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 14) prefixes15 prefixes14 indices14 indexed14

theorem step14 (Q Z : List Nat) (hE : Accept (tableFrame 14) Q Z)
    (hp : HasPrefix prefixes14 Q) : HasPrefix prefixes15 Z :=
  transfer (tableFrame 14) prefixes14 prefixes15 Q Z (by decide)
    (by decide) (by decide) check14 hp hE

def indices15 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50)]

theorem indexed15 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 prefixes15 indices15 = true := by
  decide +kernel

theorem check15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 prefixes15 indices15 indexed15

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z (by decide)
    (by decide) (by decide) check15 hp hE

def indices16 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(11,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,23),(14,14),(15,15),(16,16),(17,17),(18,18),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,42),(33,33),(34,34),(35,35),(36,36),(37,37)]

theorem indexed16 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 prefixes16 indices16 = true := by
  decide +kernel

theorem check16 : stepCheck (tableFrame 16) prefixes16 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 prefixes16 indices16 indexed16

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) prefixes16 prefixes17 Q Z (by decide)
    (by decide) (by decide) check16 hp hE

def indices17 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,46),(37,38),(39,40),(41,42),(43,44),(45,46),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed17 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 prefixes17 indices17 = true := by
  decide +kernel

theorem check17 : stepCheck (tableFrame 17) prefixes17 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 prefixes17 indices17 indexed17

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) prefixes17 prefixes18 Q Z (by decide)
    (by decide) (by decide) check17 hp hE

def indices18 : List (Nat × Nat) := [(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,26),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(27,27),(28,28),(29,30),(0,0),(1,1),(2,2),(3,3),(13,13),(4,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(15,16)]

theorem indexed18 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 prefixes18 indices18 = true := by
  decide +kernel

theorem check18 : stepCheck (tableFrame 18) prefixes18 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 prefixes18 indices18 indexed18

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) prefixes18 prefixes19 Q Z (by decide)
    (by decide) (by decide) check18 hp hE

def indices19 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(14,15),(16,17),(18,19),(13,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(38,39),(37,40),(41,42),(43,44)]

theorem indexed19 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 prefixes19 indices19 = true := by
  decide +kernel

theorem check19 : stepCheck (tableFrame 19) prefixes19 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 prefixes19 indices19 indexed19

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) prefixes19 prefixes20 Q Z (by decide)
    (by decide) (by decide) check19 hp hE

def indices20 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(16,17),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(30,31),(29,29),(30,30),(32,32),(33,33),(34,34),(35,35),(36,36)]

theorem indexed20 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 prefixes20 indices20 = true := by
  decide +kernel

theorem check20 : stepCheck (tableFrame 20) prefixes20 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 prefixes20 indices20 indexed20

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) prefixes20 prefixes21 Q Z (by decide)
    (by decide) (by decide) check20 hp hE

def indices21 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,35),(31,32),(33,34),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,57),(51,52),(53,54),(55,56),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73)]

theorem indexed21 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 prefixes21 indices21 = true := by
  decide +kernel

theorem check21 : stepCheck (tableFrame 21) prefixes21 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22 prefixes21 indices21 indexed21

theorem step21 (Q Z : List Nat) (hE : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z :=
  transfer (tableFrame 21) prefixes21 prefixes22 Q Z (by decide)
    (by decide) (by decide) check21 hp hE

def indices22 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed22 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 prefixes22 indices22 = true := by
  decide +kernel

theorem check22 : stepCheck (tableFrame 22) prefixes22 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23 prefixes22 indices22 indexed22

theorem step22 (Q Z : List Nat) (hE : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z :=
  transfer (tableFrame 22) prefixes22 prefixes23 Q Z (by decide)
    (by decide) (by decide) check22 hp hE

#print axioms step22
end N228RootPrefix817
