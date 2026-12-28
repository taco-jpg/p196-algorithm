import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenThirtySixNineTables

/-! The b8 branch reaches the existing Q29 frontier. These finite certificates
retain every necessary prefix and assert no physical extension. -/
namespace UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open CompletePrefixTrieChecks PhaseSixteenThirtySixNineTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def b8n0 : DigitTrie := .node true []
private def b8n1 : DigitTrie := .node false [(2,b8n0),(3,b8n0),(4,b8n0),(7,b8n0),(8,b8n0),(9,b8n0)]
private def b8n2 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(12,b8n0)]
private def b8n3 : DigitTrie := .node false [(12,b8n0),(13,b8n0),(14,b8n0),(17,b8n0),(18,b8n0)]
private def b8n4 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(7,b8n0)]
private def b8n5 : DigitTrie := .node false [(2,b8n1),(4,b8n2),(6,b8n3),(9,b8n4)]
private def b8n6 : DigitTrie := .node false [(2,b8n0),(3,b8n0),(4,b8n0),(6,b8n0),(7,b8n0),(8,b8n0),(9,b8n0)]
private def b8n7 : DigitTrie := .node false [(12,b8n0),(13,b8n0),(16,b8n0),(17,b8n0),(18,b8n0)]
private def b8n8 : DigitTrie := .node false [(12,b8n6),(16,b8n7)]
private def b8n9 : DigitTrie := .node false [(2,b8n5),(6,b8n8)]
private def b8n10 : DigitTrie := .node false [(9,b8n0),(12,b8n0),(13,b8n0),(14,b8n0),(17,b8n0),(18,b8n0)]
private def b8n11 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0)]
private def b8n12 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(14,b8n0),(15,b8n0),(16,b8n0),(17,b8n0)]
private def b8n13 : DigitTrie := .node false [(1,b8n10),(4,b8n11),(6,b8n1),(8,b8n12),(9,b8n11)]
private def b8n14 : DigitTrie := .node false [(12,b8n0),(13,b8n0),(14,b8n0),(16,b8n0),(17,b8n0),(18,b8n0)]
private def b8n15 : DigitTrie := .node false [(2,b8n0),(3,b8n0),(6,b8n0),(7,b8n0),(8,b8n0)]
private def b8n16 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(14,b8n0),(15,b8n0),(16,b8n0)]
private def b8n17 : DigitTrie := .node false [(11,b8n14),(16,b8n15),(18,b8n16)]
private def b8n18 : DigitTrie := .node false [(12,b8n13),(16,b8n17)]
private def b8n19 : DigitTrie := .node false [(11,b8n9),(15,b8n18)]
private def b8n20 : DigitTrie := .node false [(18,b8n19)]
private def b8n21 : DigitTrie := .node false [(11,b8n20)]
private def b8n22 : DigitTrie := .node false [(2,b8n21)]
private def b8n23 : DigitTrie := .node false [(5,b8n22)]
private def b8n24 : DigitTrie := .node false [(7,b8n23)]
private def b8n25 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(3,b8n0),(5,b8n0),(7,b8n0),(8,b8n0)]
private def b8n26 : DigitTrie := .node false [(3,b8n0),(4,b8n0),(7,b8n0),(8,b8n0)]
private def b8n27 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(13,b8n0),(14,b8n0),(15,b8n0),(17,b8n0),(18,b8n0)]
private def b8n28 : DigitTrie := .node false [(13,b8n0),(14,b8n0),(17,b8n0),(18,b8n0)]
private def b8n29 : DigitTrie := .node false [(1,b8n25),(2,b8n26),(3,b8n26),(5,b8n27),(6,b8n28),(7,b8n28)]
private def b8n30 : DigitTrie := .node false [(0,b8n0),(5,b8n0)]
private def b8n31 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(14,b8n0),(15,b8n0)]
private def b8n32 : DigitTrie := .node false [(4,b8n30),(8,b8n31)]
private def b8n33 : DigitTrie := .node false [(0,b8n0),(4,b8n0)]
private def b8n34 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(14,b8n0)]
private def b8n35 : DigitTrie := .node false [(14,b8n33),(18,b8n34)]
private def b8n36 : DigitTrie := .node false [(0,b8n29),(2,b8n32),(6,b8n35)]
private def b8n37 : DigitTrie := .node false [(1,b8n0),(2,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(8,b8n0),(9,b8n0)]
private def b8n38 : DigitTrie := .node false [(3,b8n0),(4,b8n0),(8,b8n0),(9,b8n0)]
private def b8n39 : DigitTrie := .node false [(13,b8n0),(14,b8n0),(18,b8n0)]
private def b8n40 : DigitTrie := .node false [(4,b8n0)]
private def b8n41 : DigitTrie := .node false [(0,b8n37),(1,b8n38),(5,b8n39),(6,b8n40)]
private def b8n42 : DigitTrie := .node false [(15,b8n0),(16,b8n0),(18,b8n0)]
private def b8n43 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(8,b8n0),(9,b8n0)]
private def b8n44 : DigitTrie := .node false [(3,b8n0),(4,b8n0),(7,b8n0),(8,b8n0),(9,b8n0)]
private def b8n45 : DigitTrie := .node false [(15,b8n0),(16,b8n0),(17,b8n0),(18,b8n0)]
private def b8n46 : DigitTrie := .node false [(13,b8n0),(17,b8n0),(18,b8n0)]
private def b8n47 : DigitTrie := .node false [(4,b8n0),(9,b8n0)]
private def b8n48 : DigitTrie := .node false [(9,b8n42),(10,b8n43),(11,b8n44),(14,b8n45),(15,b8n46),(16,b8n47)]
private def b8n49 : DigitTrie := .node false [(3,b8n41),(7,b8n48)]
private def b8n50 : DigitTrie := .node false [(1,b8n36),(3,b8n49)]
private def b8n51 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(12,b8n0),(13,b8n0),(15,b8n0),(17,b8n0),(18,b8n0)]
private def b8n52 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(7,b8n0),(8,b8n0)]
private def b8n53 : DigitTrie := .node false [(0,b8n51),(1,b8n28),(2,b8n28),(5,b8n52),(6,b8n26),(7,b8n26)]
private def b8n54 : DigitTrie := .node false [(10,b8n0),(15,b8n0)]
private def b8n55 : DigitTrie := .node false [(0,b8n0),(4,b8n0),(5,b8n0)]
private def b8n56 : DigitTrie := .node false [(3,b8n54),(8,b8n55)]
private def b8n57 : DigitTrie := .node false [(0,b8n0),(4,b8n0),(9,b8n0)]
private def b8n58 : DigitTrie := .node false [(13,b8n34),(18,b8n57)]
private def b8n59 : DigitTrie := .node false [(10,b8n53),(12,b8n56),(16,b8n58)]
private def b8n60 : DigitTrie := .node false [(9,b8n0),(13,b8n0),(14,b8n0),(18,b8n0)]
private def b8n61 : DigitTrie := .node false [(3,b8n0),(4,b8n0),(8,b8n0),(9,b8n0),(14,b8n0)]
private def b8n62 : DigitTrie := .node false [(0,b8n60),(5,b8n61)]
private def b8n63 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(13,b8n0),(14,b8n0),(15,b8n0),(16,b8n0),(17,b8n0),(18,b8n0)]
private def b8n64 : DigitTrie := .node false [(5,b8n0),(6,b8n0),(7,b8n0),(8,b8n0)]
private def b8n65 : DigitTrie := .node false [(3,b8n0),(7,b8n0),(8,b8n0),(14,b8n0)]
private def b8n66 : DigitTrie := .node false [(9,b8n63),(10,b8n28),(14,b8n64),(15,b8n65)]
private def b8n67 : DigitTrie := .node false [(13,b8n62),(17,b8n66)]
private def b8n68 : DigitTrie := .node false [(0,b8n59),(2,b8n67)]
private def b8n69 : DigitTrie := .node false [(4,b8n50),(9,b8n68)]
private def b8n70 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(12,b8n0),(13,b8n0),(14,b8n0),(15,b8n0),(16,b8n0),(17,b8n0)]
private def b8n71 : DigitTrie := .node false [(12,b8n0),(13,b8n0),(17,b8n0),(18,b8n0)]
private def b8n72 : DigitTrie := .node false [(0,b8n0),(2,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(9,b8n0)]
private def b8n73 : DigitTrie := .node false [(2,b8n0),(3,b8n0),(7,b8n0),(8,b8n0)]
private def b8n74 : DigitTrie := .node false [(10,b8n70),(11,b8n71),(12,b8n71),(15,b8n72),(16,b8n73),(17,b8n73)]
private def b8n75 : DigitTrie := .node false [(9,b8n74),(11,b8n58),(16,b8n56)]
private def b8n76 : DigitTrie := .node false [(9,b8n63),(10,b8n28),(15,b8n65)]
private def b8n77 : DigitTrie := .node false [(5,b8n0),(6,b8n0),(8,b8n0),(9,b8n0)]
private def b8n78 : DigitTrie := .node false [(0,b8n60),(4,b8n77),(5,b8n61),(9,b8n64)]
private def b8n79 : DigitTrie := .node false [(12,b8n76),(17,b8n78)]
private def b8n80 : DigitTrie := .node false [(5,b8n27),(6,b8n28),(7,b8n28)]
private def b8n81 : DigitTrie := .node false [(5,b8n52),(6,b8n26),(7,b8n26)]
private def b8n82 : DigitTrie := .node false [(1,b8n35),(4,b8n80),(6,b8n32),(9,b8n81)]
private def b8n83 : DigitTrie := .node false [(10,b8n43),(11,b8n44),(15,b8n46),(16,b8n47)]
private def b8n84 : DigitTrie := .node false [(0,b8n37),(1,b8n38),(4,b8n42),(5,b8n39),(6,b8n40)]
private def b8n85 : DigitTrie := .node false [(2,b8n83),(7,b8n84)]
private def b8n86 : DigitTrie := .node false [(10,b8n75),(12,b8n79),(15,b8n82),(17,b8n85)]
private def b8n87 : DigitTrie := .node false [(18,b8n86)]
private def b8n88 : DigitTrie := .node false [(14,b8n69),(18,b8n87)]
private def b8n89 : DigitTrie := .node false [(10,b8n88)]
private def b8n90 : DigitTrie := .node false [(9,b8n89)]
private def b8n91 : DigitTrie := .node false [(12,b8n90)]
private def b8n92 : DigitTrie := .node false [(4,b8n0),(8,b8n0),(9,b8n0),(13,b8n0),(14,b8n0),(18,b8n0)]
private def b8n93 : DigitTrie := .node false [(0,b8n0),(5,b8n0),(9,b8n0)]
private def b8n94 : DigitTrie := .node false [(3,b8n0),(7,b8n0),(8,b8n0),(18,b8n0)]
private def b8n95 : DigitTrie := .node false [(3,b8n0),(8,b8n0)]
private def b8n96 : DigitTrie := .node false [(4,b8n0),(9,b8n0),(14,b8n0)]
private def b8n97 : DigitTrie := .node false [(10,b8n28),(11,b8n92),(13,b8n93),(15,b8n94),(16,b8n95),(17,b8n31),(18,b8n96)]
private def b8n98 : DigitTrie := .node false [(4,b8n0),(9,b8n0),(14,b8n0),(18,b8n0)]
private def b8n99 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(5,b8n0),(10,b8n0)]
private def b8n100 : DigitTrie := .node false [(3,b8n0),(4,b8n0),(8,b8n0)]
private def b8n101 : DigitTrie := .node false [(4,b8n0),(8,b8n0),(9,b8n0)]
private def b8n102 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(11,b8n0),(14,b8n0),(15,b8n0)]
private def b8n103 : DigitTrie := .node false [(0,b8n0),(4,b8n0),(9,b8n0),(14,b8n0)]
private def b8n104 : DigitTrie := .node false [(0,b8n60),(1,b8n98),(3,b8n99),(5,b8n100),(6,b8n101),(7,b8n102),(8,b8n103)]
private def b8n105 : DigitTrie := .node false [(13,b8n97),(18,b8n104)]
private def b8n106 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(14,b8n0),(15,b8n0),(18,b8n0)]
private def b8n107 : DigitTrie := .node false [(2,b8n106)]
private def b8n108 : DigitTrie := .node false [(14,b8n0)]
private def b8n109 : DigitTrie := .node false [(10,b8n0),(13,b8n0),(14,b8n0),(15,b8n0),(18,b8n0)]
private def b8n110 : DigitTrie := .node false [(0,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(8,b8n0)]
private def b8n111 : DigitTrie := .node false [(9,b8n108),(12,b8n109),(17,b8n110)]
private def b8n112 : DigitTrie := .node false [(14,b8n107),(18,b8n111)]
private def b8n113 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(3,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(10,b8n0),(12,b8n0),(15,b8n0),(16,b8n0),(17,b8n0)]
private def b8n114 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(6,b8n0)]
private def b8n115 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(13,b8n0),(14,b8n0),(15,b8n0),(16,b8n0),(17,b8n0)]
private def b8n116 : DigitTrie := .node false [(0,b8n0),(2,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(9,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(14,b8n0),(16,b8n0)]
private def b8n117 : DigitTrie := .node false [(1,b8n113),(2,b8n114),(5,b8n115),(6,b8n116)]
private def b8n118 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(9,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(14,b8n0),(16,b8n0)]
private def b8n119 : DigitTrie := .node false [(1,b8n0),(5,b8n0),(6,b8n0)]
private def b8n120 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(4,b8n0),(6,b8n0),(9,b8n0),(11,b8n0),(14,b8n0),(15,b8n0),(16,b8n0)]
private def b8n121 : DigitTrie := .node false [(11,b8n118),(12,b8n119),(15,b8n12),(16,b8n120)]
private def b8n122 : DigitTrie := .node false [(1,b8n117),(5,b8n121)]
private def b8n123 : DigitTrie := .node false [(10,b8n105),(11,b8n112),(13,b8n122)]
private def b8n124 : DigitTrie := .node false [(3,b8n0),(4,b8n0),(7,b8n0),(8,b8n0),(9,b8n0),(14,b8n0),(18,b8n0)]
private def b8n125 : DigitTrie := .node false [(9,b8n0),(10,b8n0),(15,b8n0)]
private def b8n126 : DigitTrie := .node false [(8,b8n0),(13,b8n0),(18,b8n0)]
private def b8n127 : DigitTrie := .node false [(0,b8n0),(4,b8n0),(5,b8n0),(9,b8n0),(14,b8n0)]
private def b8n128 : DigitTrie := .node false [(11,b8n124),(12,b8n38),(13,b8n125),(15,b8n46),(16,b8n126),(18,b8n127)]
private def b8n129 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(15,b8n0)]
private def b8n130 : DigitTrie := .node false [(0,b8n0)]
private def b8n131 : DigitTrie := .node false [(9,b8n0),(14,b8n0),(18,b8n0)]
private def b8n132 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(4,b8n0),(5,b8n0),(9,b8n0),(10,b8n0),(14,b8n0)]
private def b8n133 : DigitTrie := .node false [(1,b8n61),(2,b8n101),(3,b8n129),(4,b8n130),(5,b8n39),(6,b8n131),(8,b8n132),(9,b8n40)]
private def b8n134 : DigitTrie := .node false [(3,b8n128),(8,b8n133)]
private def b8n135 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(4,b8n0),(5,b8n0),(8,b8n0)]
private def b8n136 : DigitTrie := .node false [(0,b8n40),(3,b8n135)]
private def b8n137 : DigitTrie := .node false [(10,b8n47),(13,b8n110),(17,b8n109)]
private def b8n138 : DigitTrie := .node false [(4,b8n136),(8,b8n137),(9,b8n107)]
private def b8n139 : DigitTrie := .node false [(10,b8n0),(14,b8n0)]
private def b8n140 : DigitTrie := .node false [(10,b8n0),(12,b8n0),(13,b8n0),(14,b8n0),(15,b8n0),(17,b8n0)]
private def b8n141 : DigitTrie := .node false [(0,b8n0),(2,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(7,b8n0)]
private def b8n142 : DigitTrie := .node false [(11,b8n139),(13,b8n140),(16,b8n33),(18,b8n141)]
private def b8n143 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(12,b8n0),(13,b8n0),(15,b8n0),(16,b8n0),(17,b8n0)]
private def b8n144 : DigitTrie := .node false [(0,b8n0),(2,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(10,b8n0),(11,b8n0),(12,b8n0),(16,b8n0)]
private def b8n145 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(3,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(9,b8n0),(10,b8n0),(12,b8n0),(14,b8n0),(15,b8n0),(16,b8n0),(17,b8n0)]
private def b8n146 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(4,b8n0),(6,b8n0)]
private def b8n147 : DigitTrie := .node false [(0,b8n143),(1,b8n144),(5,b8n145),(6,b8n146)]
private def b8n148 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(2,b8n0),(4,b8n0),(6,b8n0),(9,b8n0),(11,b8n0),(15,b8n0),(16,b8n0)]
private def b8n149 : DigitTrie := .node false [(1,b8n0),(4,b8n0),(5,b8n0),(6,b8n0),(9,b8n0)]
private def b8n150 : DigitTrie := .node false [(10,b8n12),(11,b8n148),(15,b8n118),(16,b8n149)]
private def b8n151 : DigitTrie := .node false [(9,b8n142),(11,b8n147),(15,b8n150)]
private def b8n152 : DigitTrie := .node false [(10,b8n134),(11,b8n138),(12,b8n151)]
private def b8n153 : DigitTrie := .node false [(9,b8n123),(14,b8n152)]
private def b8n154 : DigitTrie := .node false [(4,b8n133),(8,b8n128)]
private def b8n155 : DigitTrie := .node false [(10,b8n47),(13,b8n110)]
private def b8n156 : DigitTrie := .node false [(0,b8n40),(3,b8n135),(7,b8n106)]
private def b8n157 : DigitTrie := .node false [(4,b8n155),(9,b8n156)]
private def b8n158 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(13,b8n0),(15,b8n0),(17,b8n0),(18,b8n0)]
private def b8n159 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(3,b8n0),(5,b8n0),(7,b8n0),(8,b8n0)]
private def b8n160 : DigitTrie := .node false [(1,b8n54),(3,b8n158),(6,b8n30),(8,b8n159)]
private def b8n161 : DigitTrie := .node false [(10,b8n160),(11,b8n150),(16,b8n147)]
private def b8n162 : DigitTrie := .node false [(0,b8n154),(1,b8n157),(2,b8n161)]
private def b8n163 : DigitTrie := .node false [(14,b8n162)]
private def b8n164 : DigitTrie := .node false [(9,b8n153),(14,b8n163)]
private def b8n165 : DigitTrie := .node false [(14,b8n104),(18,b8n97)]
private def b8n166 : DigitTrie := .node false [(9,b8n108),(12,b8n109)]
private def b8n167 : DigitTrie := .node false [(9,b8n155),(14,b8n166)]
private def b8n168 : DigitTrie := .node false [(2,b8n30),(4,b8n159),(6,b8n54),(8,b8n158)]
private def b8n169 : DigitTrie := .node false [(0,b8n168),(1,b8n121),(6,b8n117)]
private def b8n170 : DigitTrie := .node false [(0,b8n165),(1,b8n167),(3,b8n169)]
private def b8n171 : DigitTrie := .node false [(4,b8n170),(9,b8n162)]
private def b8n172 : DigitTrie := .node false [(14,b8n171)]
private def b8n173 : DigitTrie := .node false [(9,b8n164),(14,b8n172)]
private def b8n174 : DigitTrie := .node false [(9,b8n156)]
private def b8n175 : DigitTrie := .node false [(16,b8n139),(18,b8n140)]
private def b8n176 : DigitTrie := .node false [(16,b8n33),(18,b8n141)]
private def b8n177 : DigitTrie := .node false [(9,b8n175),(10,b8n160),(11,b8n150),(14,b8n176),(16,b8n147)]
private def b8n178 : DigitTrie := .node false [(0,b8n165),(1,b8n167),(3,b8n169),(5,b8n154),(6,b8n174),(7,b8n177)]
private def b8n179 : DigitTrie := .node false [(9,b8n178)]
private def b8n180 : DigitTrie := .node false [(9,b8n179)]
private def b8n181 : DigitTrie := .node false [(9,b8n180)]
private def b8n182 : DigitTrie := .node false [(0,b8n173),(5,b8n181)]
private def b8n183 : DigitTrie := .node false [(4,b8n123)]
private def b8n184 : DigitTrie := .node false [(4,b8n183),(9,b8n171)]
private def b8n185 : DigitTrie := .node false [(18,b8n111)]
private def b8n186 : DigitTrie := .node false [(6,b8n54),(8,b8n158)]
private def b8n187 : DigitTrie := .node false [(6,b8n30),(8,b8n159)]
private def b8n188 : DigitTrie := .node false [(1,b8n117),(4,b8n186),(5,b8n121),(9,b8n187)]
private def b8n189 : DigitTrie := .node false [(10,b8n134),(11,b8n138),(12,b8n151),(14,b8n105),(15,b8n185),(17,b8n188)]
private def b8n190 : DigitTrie := .node false [(18,b8n189)]
private def b8n191 : DigitTrie := .node false [(18,b8n190)]
private def b8n192 : DigitTrie := .node false [(14,b8n184),(18,b8n191)]
private def b8n193 : DigitTrie := .node false [(10,b8n192)]
private def b8n194 : DigitTrie := .node false [(4,b8n182),(8,b8n193)]
private def b8n195 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(13,b8n0),(15,b8n0),(16,b8n0),(17,b8n0),(18,b8n0)]
private def b8n196 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(3,b8n0),(5,b8n0),(6,b8n0),(7,b8n0),(8,b8n0)]
private def b8n197 : DigitTrie := .node false [(13,b8n195),(18,b8n196)]
private def b8n198 : DigitTrie := .node false [(2,b8n0)]
private def b8n199 : DigitTrie := .node false [(9,b8n0),(12,b8n0),(17,b8n0)]
private def b8n200 : DigitTrie := .node false [(14,b8n198),(18,b8n199)]
private def b8n201 : DigitTrie := .node false [(1,b8n0),(2,b8n0),(5,b8n0),(6,b8n0)]
private def b8n202 : DigitTrie := .node false [(11,b8n0),(12,b8n0),(15,b8n0),(16,b8n0)]
private def b8n203 : DigitTrie := .node false [(1,b8n201),(5,b8n202)]
private def b8n204 : DigitTrie := .node false [(10,b8n197),(11,b8n200),(13,b8n203)]
private def b8n205 : DigitTrie := .node false [(11,b8n0),(12,b8n0),(13,b8n0),(15,b8n0),(16,b8n0),(18,b8n0)]
private def b8n206 : DigitTrie := .node false [(3,b8n205),(8,b8n37)]
private def b8n207 : DigitTrie := .node false [(0,b8n0),(3,b8n0)]
private def b8n208 : DigitTrie := .node false [(10,b8n0),(13,b8n0),(17,b8n0)]
private def b8n209 : DigitTrie := .node false [(4,b8n207),(8,b8n208),(9,b8n198)]
private def b8n210 : DigitTrie := .node false [(11,b8n0),(13,b8n0),(16,b8n0),(18,b8n0)]
private def b8n211 : DigitTrie := .node false [(0,b8n0),(1,b8n0),(5,b8n0),(6,b8n0)]
private def b8n212 : DigitTrie := .node false [(10,b8n0),(11,b8n0),(15,b8n0),(16,b8n0)]
private def b8n213 : DigitTrie := .node false [(9,b8n210),(11,b8n211),(15,b8n212)]
private def b8n214 : DigitTrie := .node false [(10,b8n206),(11,b8n209),(12,b8n213)]
private def b8n215 : DigitTrie := .node false [(9,b8n204),(14,b8n214)]
private def b8n216 : DigitTrie := .node false [(4,b8n37),(8,b8n205)]
private def b8n217 : DigitTrie := .node false [(10,b8n0),(13,b8n0)]
private def b8n218 : DigitTrie := .node false [(0,b8n0),(3,b8n0),(7,b8n0)]
private def b8n219 : DigitTrie := .node false [(4,b8n217),(9,b8n218)]
private def b8n220 : DigitTrie := .node false [(1,b8n0),(3,b8n0),(6,b8n0),(8,b8n0)]
private def b8n221 : DigitTrie := .node false [(10,b8n220),(11,b8n212),(16,b8n211)]
private def b8n222 : DigitTrie := .node false [(0,b8n216),(1,b8n219),(2,b8n221)]
private def b8n223 : DigitTrie := .node false [(14,b8n222)]
private def b8n224 : DigitTrie := .node false [(9,b8n215),(14,b8n223)]
private def b8n225 : DigitTrie := .node false [(14,b8n196),(18,b8n195)]
private def b8n226 : DigitTrie := .node false [(9,b8n0),(12,b8n0)]
private def b8n227 : DigitTrie := .node false [(9,b8n217),(14,b8n226)]
private def b8n228 : DigitTrie := .node false [(2,b8n0),(4,b8n0),(6,b8n0),(8,b8n0)]
private def b8n229 : DigitTrie := .node false [(0,b8n228),(1,b8n202),(6,b8n201)]
private def b8n230 : DigitTrie := .node false [(0,b8n225),(1,b8n227),(3,b8n229)]
private def b8n231 : DigitTrie := .node false [(4,b8n230),(9,b8n222)]
private def b8n232 : DigitTrie := .node false [(14,b8n231)]
private def b8n233 : DigitTrie := .node false [(9,b8n224),(14,b8n232)]
private def b8n234 : DigitTrie := .node false [(9,b8n218)]
private def b8n235 : DigitTrie := .node false [(16,b8n0),(18,b8n0)]
private def b8n236 : DigitTrie := .node false [(9,b8n235),(10,b8n220),(11,b8n212),(14,b8n235),(16,b8n211)]
private def b8n237 : DigitTrie := .node false [(0,b8n225),(1,b8n227),(3,b8n229),(5,b8n216),(6,b8n234),(7,b8n236)]
private def b8n238 : DigitTrie := .node false [(9,b8n237)]
private def b8n239 : DigitTrie := .node false [(9,b8n238)]
private def b8n240 : DigitTrie := .node false [(9,b8n239)]
private def b8n241 : DigitTrie := .node false [(0,b8n233),(5,b8n240)]
private def b8n242 : DigitTrie := .node false [(4,b8n204)]
private def b8n243 : DigitTrie := .node false [(4,b8n242),(9,b8n231)]
private def b8n244 : DigitTrie := .node false [(18,b8n199)]
private def b8n245 : DigitTrie := .node false [(6,b8n0),(8,b8n0)]
private def b8n246 : DigitTrie := .node false [(1,b8n201),(4,b8n245),(5,b8n202),(9,b8n245)]
private def b8n247 : DigitTrie := .node false [(10,b8n206),(11,b8n209),(12,b8n213),(14,b8n197),(15,b8n244),(17,b8n246)]
private def b8n248 : DigitTrie := .node false [(18,b8n247)]
private def b8n249 : DigitTrie := .node false [(18,b8n248)]
private def b8n250 : DigitTrie := .node false [(14,b8n243),(18,b8n249)]
private def b8n251 : DigitTrie := .node false [(10,b8n250)]
private def b8n252 : DigitTrie := .node false [(4,b8n241),(8,b8n251)]

def b8P34Input : DigitTrie := b8n24
def b8P34Output : DigitTrie := b8n91
def b8P32Output : DigitTrie := b8n194
def b8Take31Output : DigitTrie := b8n252

def b8P30Input : DigitTrie := .node false [(6,b8Take31Output)]

def b8Phase38Config : PrefixConfig :=
  { sourceInlet := 0, residualInlet := 1, sourceReverse := 0,
    leadingPad := 7, literalLeading := false,
    seeds := [[6,6,8,12]], reflectedPorts := [0,1], prepend := [] }

def b8FrontierCheck (f : Nat) : Bool :=
  (runPrefix b8Phase38Config [11,6,11,13,10,14,8,f]).all fun P =>
    (runPrefix p36Config (8::P)).all fun V => trieContains V b8P34Input

private theorem b8_frontier_0 : b8FrontierCheck 0=true := by
  decide

private theorem b8_frontier_1 : b8FrontierCheck 1=true := by
  decide

private theorem b8_frontier_2 : b8FrontierCheck 2=true := by
  decide

private theorem b8_frontier_3 : b8FrontierCheck 3=true := by
  decide

private theorem b8_frontier_4 : b8FrontierCheck 4=true := by
  decide

private theorem b8_frontier_5 : b8FrontierCheck 5=true := by
  decide

private theorem b8_frontier_6 : b8FrontierCheck 6=true := by
  decide

private theorem b8_frontier_7 : b8FrontierCheck 7=true := by
  decide

private theorem b8_frontier_8 : b8FrontierCheck 8=true := by
  decide

private theorem b8_frontier_9 : b8FrontierCheck 9=true := by
  decide

private theorem b8_frontier_10 : b8FrontierCheck 10=true := by
  decide

private theorem b8_frontier_11 : b8FrontierCheck 11=true := by
  decide

private theorem b8_frontier_12 : b8FrontierCheck 12=true := by
  decide

private theorem b8_frontier_13 : b8FrontierCheck 13=true := by
  decide

private theorem b8_frontier_14 : b8FrontierCheck 14=true := by
  decide

private theorem b8_frontier_15 : b8FrontierCheck 15=true := by
  decide

private theorem b8_frontier_16 : b8FrontierCheck 16=true := by
  decide

private theorem b8_frontier_17 : b8FrontierCheck 17=true := by
  decide

private theorem b8_frontier_18 : b8FrontierCheck 18=true := by
  decide

theorem phase38_phase36_eight_frontier_table (f : Nat) (hf : f≤18) :
    b8FrontierCheck f=true := by
  have hcases : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b8_frontier_0
  · exact b8_frontier_1
  · exact b8_frontier_2
  · exact b8_frontier_3
  · exact b8_frontier_4
  · exact b8_frontier_5
  · exact b8_frontier_6
  · exact b8_frontier_7
  · exact b8_frontier_8
  · exact b8_frontier_9
  · exact b8_frontier_10
  · exact b8_frontier_11
  · exact b8_frontier_12
  · exact b8_frontier_13
  · exact b8_frontier_14
  · exact b8_frontier_15
  · exact b8_frontier_16
  · exact b8_frontier_17
  · exact b8_frontier_18

theorem b8_p34_table : runTrieCheck p34Config 9 b8P34Input b8P34Output=true := by
  decide

theorem b8_p32_table : runTrieCheck p32Config 9 b8P34Output b8P32Output=true := by
  decide

theorem b8_take31_table : takeTrieCheck 9 8 b8P32Output b8Take31Output=true := by
  decide

theorem b8_p30_table : runTrieCheck p30Config 9 b8P30Input p28Input=true := by
  decide

#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables.phase38_phase36_eight_frontier_table
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables.b8_p34_table
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables.b8_p32_table
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables.b8_take31_table
#print axioms UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables.b8_p30_table
end UniformCapLeftTailDynamics.PhaseSixteenThirtySixEightTables
