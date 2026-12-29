import HCParitySupportConsumer
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcQuietHPart1 : List (Fin (223*29)) := [99,101,102,104,105,106,166,180,181,183,186,188,189,190,191,193]
def hcQuietHPart2 : List (Fin (223*29)) := [194,195,196,197,198,200,202,272,273,301,302,359,360,388,389,446]
def hcQuietHPart3 : List (Fin (223*29)) := [447,475,476,504,524,525,526,534,536,537,539,540,541,623,626,627]
def hcQuietHPart4 : List (Fin (223*29)) := [628,652,653,654,655,657,658,659,660,661,662,664,666,746,945,948]
def hcQuietHPart5 : List (Fin (223*29)) := [977,1002,1003,1006,1032,1035,1061,1064,1088,1090,1115,1117,1143,1144,1146,1147]
def hcQuietHPart6 : List (Fin (223*29)) := [1148,1171,1172,1173,1175,1177,1200,1229,1230,1258,1259,1287,1288,1316,1317,1345]
def hcQuietHPart7 : List (Fin (223*29)) := [1346,1374,1375,1403,1404,1432,1433,1461,1462,1464,1490,1491,1519,1520,1549,1550]
def hcQuietHPart8 : List (Fin (223*29)) := [1552,1553,1554,1557,1637,1639,1641,1644,1726,1728,1731,1755,1757,1760,1902,1905]
def hcQuietHPart9 : List (Fin (223*29)) := [2046,2047,2050,2105,2108,2309,2334,2337,2338,2713,2717,2739,2742,2743,2746,2766]
def hcQuietHPart10 : List (Fin (223*29)) := [2767,2770,2795,2796,2797,2799,2801,2804]
def hcQuietHPrefixes : List (Fin (223*29)) := hcQuietHPart1 ++ hcQuietHPart2 ++ hcQuietHPart3 ++ hcQuietHPart4 ++ hcQuietHPart5 ++ hcQuietHPart6 ++ hcQuietHPart7 ++ hcQuietHPart8 ++ hcQuietHPart9 ++ hcQuietHPart10

def HCParityHCompatGate (i : Fin HCGraphHCount) (r : Fin 2) : Prop :=
  let m := (hcParitySupportHData i r).1
  m=0 ∨ (hcGraphHNode i).2.2∈hcQuietHPrefixes ∨
    ∀ z : Fin 11, m.testBit z.val=true → RiskHBitGate i z r
instance (i : Fin HCGraphHCount) (r : Fin 2) : Decidable (HCParityHCompatGate i r) := by
  unfold HCParityHCompatGate; infer_instance
theorem hc_compat_gate_sound (i : Fin HCGraphHCount) (z : Fin 11) (r : Fin 2)
    (hquiet : ∀ b∈hcQuietHPrefixes, QuietH b) (hg : HCParityHCompatGate i r)
    (hb : (hcParitySupportHData i r).1.testBit z.val=true) : OldHParityCompatible i z r := by
  rcases hg with h0|hq|hr
  · rw [h0] at hb; simp at hb
  · exact quiet_old_H_compatible i z r (hquiet _ hq)
  · exact risk_H_compatible i z r (hr z hb)
#print axioms hc_compat_gate_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
