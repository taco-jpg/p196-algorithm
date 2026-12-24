import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_12 : List (List Nat) := N228RootPrefix1817.extendOne [[8,14,16]]

def indices7_12 : List (Nat × Nat) := [(444,445),(446,447),(448,449),(450,451),(452,453),(454,455),(456,457),(458,459),(460,461),(452,462),(463,464),(465,466),(467,468),(469,470),(471,472),(473,474),(475,476),(477,478),(479,480)]

theorem checked7_12 : stepCheck (tableFrame 7) source7_12 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_12 indices7_12 (by decide +kernel)

#print axioms checked7_12

def source7_13 : List (List Nat) := N228RootPrefix1817.extendOne [[8,15,7]]

def indices7_13 : List (Nat × Nat) := [(499,500),(501,502),(503,504),(505,506),(507,508),(509,510),(511,512),(513,514),(515,516),(517,527),(518,519),(520,521),(522,523),(524,525),(526,527),(528,529),(530,531),(532,533),(534,535)]

theorem checked7_13 : stepCheck (tableFrame 7) source7_13 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_13 indices7_13 (by decide +kernel)

#print axioms checked7_13

def source7_14 : List (List Nat) := N228RootPrefix1817.extendOne [[8,15,8]]

def indices7_14 : List (Nat × Nat) := [(536,537),(538,539),(540,541),(542,543),(544,545),(546,547),(548,549),(550,551),(552,553),(554,564),(555,556),(557,558),(559,560),(561,562),(563,564),(565,566),(567,568),(569,570),(571,572)]

theorem checked7_14 : stepCheck (tableFrame 7) source7_14 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_14 indices7_14 (by decide +kernel)

#print axioms checked7_14

def source7_15 : List (List Nat) := N228RootPrefix1817.extendOne [[8,15,9]]

def indices7_15 : List (Nat × Nat) := [(481,482),(483,484),(485,486),(487,488),(489,490),(491,492),(493,494),(495,496),(497,498),(489,573),(574,575),(576,577),(578,579),(580,581),(582,583),(584,585),(586,587),(588,589),(590,591)]

theorem checked7_15 : stepCheck (tableFrame 7) source7_15 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_15 indices7_15 (by decide +kernel)

#print axioms checked7_15

def source7_16 : List (List Nat) := N228RootPrefix1817.extendOne [[8,15,10]]

def indices7_16 : List (Nat × Nat) := [(592,593),(594,595),(596,597),(598,599),(600,601),(602,603),(604,605),(606,607),(608,609),(600,610),(611,612),(613,614),(615,616),(617,618),(619,620),(621,622),(623,624),(625,626),(627,628)]

theorem checked7_16 : stepCheck (tableFrame 7) source7_16 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_16 indices7_16 (by decide +kernel)

#print axioms checked7_16

def source7_17 : List (List Nat) := N228RootPrefix1817.extendOne [[8,15,11]]

def indices7_17 : List (Nat × Nat) := [(629,630),(631,632),(633,634),(635,636),(637,638),(639,640),(641,642),(643,644),(645,646),(637,647),(648,649),(650,651),(652,653),(654,655),(656,657),(658,659),(660,661),(662,663),(664,665)]

theorem checked7_17 : stepCheck (tableFrame 7) source7_17 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_17 indices7_17 (by decide +kernel)

#print axioms checked7_17

end N228RootPrefix818
