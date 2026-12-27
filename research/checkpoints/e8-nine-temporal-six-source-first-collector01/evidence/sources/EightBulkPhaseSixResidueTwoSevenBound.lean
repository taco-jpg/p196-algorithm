import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY, UNCOMPILED.

The SAME phase-four even edge and phase-five odd edge exclude fifteen
consecutive phase-six residues alternating 2 and 7, in either order.
Each finite-layer equality is checked by ordinary `decide`, with concrete
previous layers to avoid recursively expanding earlier computations.
No arbitrary carry reset, interval occurrence, or global exclusion is assumed.
-/
namespace NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFifteenCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingFifteenLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingFifteenHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingFifteenLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingFifteenHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingFifteenFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingFifteenEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingFifteenWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingFifteenPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

private def encode (a l h p q : Nat) : Nat := 16*a+8*l+4*h+2*p+q

private theorem decode_encode (a l h p q : Nat)
    (hl : l<=1) (hh : h<=1) (hp : p<=1) (hq : q<=1) :
    encode a l h p q/16=a ∧ encode a l h p q/8%2=l ∧
    encode a l h p q/4%2=h ∧ encode a l h p q/2%2=p ∧
    encode a l h p q%2=q := by
  simp only [encode]
  omega

private theorem encode_lt (a l h p q : Nat)
    (ha : a<=18) (hl : l<=1) (hh : h<=1) (hp : p<=1) (hq : q<=1) :
    encode a l h p q<304 := by
  simp only [encode]
  omega

private def mid (u v : Nat) : Nat :=
  (v/16+v/8%2)%10+(u/16+v/4%2)%10

private def twoEdgeArc (u v d : Nat) : Bool :=
  decide (v/8%2=(u/16+u/8%2)/10 ∧
    u/4%2=(u/16+v/4%2)/10 ∧
    v/2%2=(mid u v+u/2%2)/10 ∧
    u%2=(mid u v+v%2)/10 ∧
    ((mid u v+u/2%2)%10+(mid u v+v%2)%10)%9=d)

private def advance (S : List Nat) (d : Nat) : List Nat :=
  (List.range 304).filter (fun v => S.any (fun u => twoEdgeArc u v d))

private theorem advance_mem (S : List Nat) (u v d : Nat)
    (hu : u∈S) (hv : v<304) (ha : twoEdgeArc u v d=true) :
    v∈advance S d := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hv,?_⟩
  exact List.any_eq_true.mpr ⟨u,hu,ha⟩

private def layer2_0 : List Nat := List.range 304
private def layer2_1 : List Nat := [0,1,4,5,8,9,11,12,13,15,16,17,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,90,91,94,95,98,99,102,103,106,107,110,111,114,115,118,119,122,123,126,127,130,131,134,135,138,139,142,143,146,147,150,151,152,153,156,157,160,161,164,165,168,169,171,172,173,175,176,177,179,180,181,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,250,251,254,255,258,259,262,263,266,267,270,271,274,275,278,279,282,283,286,287,290,291,294,295,298,299,302,303]
private def layer2_2 : List Nat := [0,1,4,5,8,9,12,13,16,17,20,21,24,25,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,59,60,61,62,64,65,66,68,69,70,72,73,74,76,77,78,80,81,82,84,85,86,88,89,90,92,94,96,97,98,100,102,104,106,108,110,111,112,114,116,117,118,119,120,122,123,124,126,127,128,130,131,134,135,138,139,142,143,146,147,150,151,152,153,156,157,160,161,164,165,168,169,172,173,176,177,180,181,184,185,188,189,192,193,196,197,200,201,204,205,208,209,212,213,216,217,219,220,221,222,224,225,226,228,229,230,232,233,234,236,237,238,240,241,242,244,245,246,248,249,250,252,254,256,257,258,260,262,264,266,268,270,271,272,274,276,277,278,279,280,282,283,284,286,287,288,290,291,294,295,298,299,302,303]
private def layer2_3 : List Nat := [0,1,4,5,8,9,12,13,15,16,17,19,21,23,24,25,26,27,29,31,33,35,37,39,41,43,45,46,47,49,51,53,57,58,59,61,65,69,70,73,77,78,81,82,84,86,90,91,94,98,102,103,106,110,111,114,115,118,122,123,126,130,134,135,138,142,143,146,147,150,151,152,153,156,157,160,161,164,165,168,169,172,173,175,176,177,179,181,183,184,185,186,187,189,191,193,195,197,199,201,203,205,206,207,209,211,213,217,218,219,221,225,229,230,233,237,238,241,242,244,246,250,251,254,258,262,263,266,270,271,274,275,278,282,283,286,290,294,295,298,302,303]
private def layer2_4 : List Nat := [0,1,5,8,9,13,17,20,21,25,28,29,32,33,37,40,41,45,49,52,53,59,61,62,65,66,73,74,85,86,94,97,98,100,106,108,112,116,117,118,119,120,124,127,128,130,131,135,138,139,143,147,150,151,153,156,157,160,161,165,168,169,173,177,180,181,185,188,189,192,193,197,200,201,205,209,212,213,219,221,222,225,226,233,234,245,246,254,257,258,260,266,268,272,276,277,278,279,280,284,287,288,290,291,295,298,299,303]
private def layer2_5 : List Nat := [4,5,12,13,15,16,19,23,24,25,26,27,31,35,37,43,45,46,49,57,58,69,70,77,78,81,82,84,90,91,94,98,102,103,106,110,111,114,115,118,122,123,126,130,134,135,138,142,143,146,147,150,152,164,165,172,173,175,176,179,183,184,185,186,187,191,195,197,203,205,206,209,217,218,229,230,237,238,241,242,244,250,251,254,258,262,263,266,270,271,274,275,278,282,283,286,290,294,295,298,302,303]
private def layer2_6 : List Nat := [0,1,5,8,9,13,17,20,21,25,28,29,32,33,40,41,52,53,61,62,65,66,73,74,85,86,94,97,98,100,106,108,112,117,118,119,120,127,130,131,139,151,153,156,157,160,161,165,168,169,173,177,180,181,185,188,189,192,193,200,201,212,213,221,222,225,226,233,234,245,246,254,257,258,260,266,268,272,277,278,279,280,287,290,291,299]
private def layer2_7 : List Nat := [4,12,13,16,23,24,25,26,31,35,37,43,45,46,49,57,58,69,70,77,78,81,82,90,91,102,110,111,114,122,123,134,135,142,143,146,147,150,152,164,172,173,176,183,184,185,186,191,195,197,203,205,206,209,217,218,229,230,237,238,241,242,250,251,262,270,271,274,282,283,294,295,302,303]
private def layer2_8 : List Nat := [0,1,8,9,20,21,29,32,33,41,52,53,61,62,65,66,73,74,85,86,94,97,98,100,106,108,112,117,118,119,120,127,130,131,139,151,156,157,160,161,168,169,180,181,189,192,193,201,212,213,221,222,225,226,233,234,245,246,254,257,258,260,266,268,272,277,278,279,280,287,290,291,299]
private def layer2_9 : List Nat := [4,12,13,16,23,24,25,31,35,37,43,45,46,49,57,58,69,70,77,78,81,82,90,102,110,111,114,122,123,134,135,142,143,146,147,152,164,172,173,176,183,184,185,191,195,197,203,205,206,209,217,218,229,230,237,238,241,242,250,262,270,271,274,282,283,294,295,302,303]
private def layer2_10 : List Nat := [0,1,8,9,21,29,33,41,53,61,62,65,66,73,74,86,94,98,100,106,108,112,119,120,127,131,139,151,156,157,160,161,168,169,181,189,193,201,213,221,222,225,226,233,234,246,254,258,260,266,268,272,279,280,287,291,299]
private def layer2_11 : List Nat := [4,12,16,23,24,31,35,43,69,77,81,102,110,114,122,134,142,146,152,164,172,176,183,184,191,195,203,229,237,241,262,270,274,282,294,302]
private def layer2_12 : List Nat := [1,9,21,29,33,41,100,108,112,119,120,127,131,139,157,161,169,181,189,193,201,260,268,272,279,280,287,291,299]
private def layer2_13 : List Nat := [23,31,35,43,102,110,114,122,134,142,146,183,191,195,203,262,270,274,282,294,302]
private def layer2_14 : List Nat := [1,9,157,161,169]
private def layer2_15 : List Nat := []

private theorem step2_0 : advance layer2_0 2=layer2_1 := by decide
private theorem step2_1 : advance layer2_1 7=layer2_2 := by decide
private theorem step2_2 : advance layer2_2 2=layer2_3 := by decide
private theorem step2_3 : advance layer2_3 7=layer2_4 := by decide
private theorem step2_4 : advance layer2_4 2=layer2_5 := by decide
private theorem step2_5 : advance layer2_5 7=layer2_6 := by decide
private theorem step2_6 : advance layer2_6 2=layer2_7 := by decide
private theorem step2_7 : advance layer2_7 7=layer2_8 := by decide
private theorem step2_8 : advance layer2_8 2=layer2_9 := by decide
private theorem step2_9 : advance layer2_9 7=layer2_10 := by decide
private theorem step2_10 : advance layer2_10 2=layer2_11 := by decide
private theorem step2_11 : advance layer2_11 7=layer2_12 := by decide
private theorem step2_12 : advance layer2_12 2=layer2_13 := by decide
private theorem step2_13 : advance layer2_13 7=layer2_14 := by decide
private theorem step2_14 : advance layer2_14 2=layer2_15 := by decide

private def layer7_0 : List Nat := List.range 304
private def layer7_1 : List Nat := [0,1,4,5,8,9,12,13,16,17,20,21,24,25,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,124,126,127,128,130,131,132,134,135,138,139,142,143,146,147,150,151,152,153,156,157,160,161,164,165,168,169,172,173,176,177,180,181,184,185,188,189,192,193,196,197,200,201,204,205,208,209,212,213,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,282,283,284,286,287,288,290,291,292,294,295,298,299,302,303]
private def layer7_2 : List Nat := [0,1,4,5,8,9,12,13,15,16,17,19,20,21,23,24,25,26,27,29,31,32,33,35,37,39,41,43,45,46,47,49,51,53,54,55,57,58,59,61,62,63,65,66,67,69,70,71,73,74,75,77,78,79,81,82,83,84,86,87,90,91,94,95,98,99,102,103,106,107,110,111,114,115,118,119,122,123,126,127,130,131,134,135,138,139,142,143,146,147,150,151,152,153,156,157,160,161,164,165,168,169,172,173,175,176,177,179,180,181,183,184,185,186,187,189,191,192,193,195,197,199,201,203,205,206,207,209,211,213,214,215,217,218,219,221,222,223,225,226,227,229,230,231,233,234,235,237,238,239,241,242,243,244,246,247,250,251,254,255,258,259,262,263,266,267,270,271,274,275,278,279,282,283,286,287,290,291,294,295,298,299,302,303]
private def layer7_3 : List Nat := [0,1,5,8,9,13,17,20,21,25,28,29,32,33,37,40,41,45,49,52,53,57,59,61,62,65,66,70,73,74,78,82,84,85,86,90,92,94,96,97,98,100,102,104,106,108,110,112,114,116,117,118,119,120,122,124,126,127,128,130,131,134,135,138,139,142,143,146,147,150,151,152,153,156,157,160,161,165,168,169,173,177,180,181,185,188,189,192,193,197,200,201,205,209,212,213,217,219,221,222,225,226,230,233,234,238,242,244,245,246,250,252,254,256,257,258,260,262,264,266,268,270,272,274,276,277,278,279,280,282,284,286,287,288,290,291,294,295,298,299,302,303]
private def layer7_4 : List Nat := [0,4,5,8,12,13,15,16,19,23,24,25,26,27,31,35,37,43,45,46,49,57,58,69,70,77,78,81,82,84,90,91,94,98,102,103,106,110,111,114,115,118,122,123,126,130,134,135,138,142,143,146,147,150,152,153,156,160,164,165,168,172,173,175,176,179,183,184,185,186,187,191,195,197,203,205,206,209,217,218,229,230,237,238,241,242,244,250,251,254,258,262,263,266,270,271,274,275,278,282,283,286,290,294,295,298,302,303]
private def layer7_5 : List Nat := [0,1,5,8,9,13,17,20,21,25,28,29,32,33,37,40,41,45,49,52,53,59,61,62,65,66,73,74,85,86,94,97,98,100,106,108,112,116,117,118,119,120,124,127,128,130,131,138,139,151,153,156,157,160,161,165,168,169,173,177,180,181,185,188,189,192,193,197,200,201,205,209,212,213,219,221,222,225,226,233,234,245,246,254,257,258,260,266,268,272,276,277,278,279,280,284,287,288,290,291,298,299]
private def layer7_6 : List Nat := [4,12,13,16,23,24,25,26,31,35,37,43,45,46,49,57,58,69,70,77,78,81,82,90,91,102,103,110,111,114,115,118,122,123,126,130,134,135,138,142,143,146,147,150,152,164,172,173,176,183,184,185,186,191,195,197,203,205,206,209,217,218,229,230,237,238,241,242,250,251,262,263,270,271,274,275,278,282,283,286,290,294,295,298,302,303]
private def layer7_7 : List Nat := [0,1,8,9,20,21,29,32,33,41,52,53,61,62,65,66,73,74,85,86,94,97,98,100,106,108,112,117,118,119,120,127,130,131,139,151,153,156,157,160,161,168,169,180,181,189,192,193,201,212,213,221,222,225,226,233,234,245,246,254,257,258,260,266,268,272,277,278,279,280,287,290,291,299]
private def layer7_8 : List Nat := [4,12,13,16,23,24,25,26,31,35,37,43,45,46,49,57,58,69,70,77,78,81,82,90,91,102,110,111,114,122,123,134,135,142,143,146,147,152,164,172,173,176,183,184,185,186,191,195,197,203,205,206,209,217,218,229,230,237,238,241,242,250,251,262,270,271,274,282,283,294,295,302,303]
private def layer7_9 : List Nat := [0,1,8,9,20,21,29,32,33,41,53,61,62,65,66,73,74,85,86,94,97,98,100,106,108,112,118,119,120,127,130,131,139,151,156,157,160,161,168,169,180,181,189,192,193,201,213,221,222,225,226,233,234,245,246,254,257,258,260,266,268,272,278,279,280,287,290,291,299]
private def layer7_10 : List Nat := [4,12,16,23,24,31,35,37,43,45,49,57,69,70,77,78,81,82,90,102,110,114,122,134,135,142,143,146,147,152,164,172,176,183,184,191,195,197,203,205,209,217,229,230,237,238,241,242,250,262,270,274,282,294,295,302,303]
private def layer7_11 : List Nat := [1,9,21,29,33,41,62,66,74,100,108,112,119,120,127,131,139,151,157,161,169,181,189,193,201,222,226,234,260,268,272,279,280,287,291,299]
private def layer7_12 : List Nat := [4,12,16,23,24,31,35,43,102,110,114,122,134,142,146,164,172,176,183,184,191,195,203,262,270,274,282,294,302]
private def layer7_13 : List Nat := [1,9,21,29,33,41,100,108,112,120,157,161,169,181,189,193,201,260,268,272,280]
private def layer7_14 : List Nat := [134,142,146,294,302]
private def layer7_15 : List Nat := []

private theorem step7_0 : advance layer7_0 7=layer7_1 := by decide
private theorem step7_1 : advance layer7_1 2=layer7_2 := by decide
private theorem step7_2 : advance layer7_2 7=layer7_3 := by decide
private theorem step7_3 : advance layer7_3 2=layer7_4 := by decide
private theorem step7_4 : advance layer7_4 7=layer7_5 := by decide
private theorem step7_5 : advance layer7_5 2=layer7_6 := by decide
private theorem step7_6 : advance layer7_6 7=layer7_7 := by decide
private theorem step7_7 : advance layer7_7 2=layer7_8 := by decide
private theorem step7_8 : advance layer7_8 7=layer7_9 := by decide
private theorem step7_9 : advance layer7_9 2=layer7_10 := by decide
private theorem step7_10 : advance layer7_10 7=layer7_11 := by decide
private theorem step7_11 : advance layer7_11 2=layer7_12 := by decide
private theorem step7_12 : advance layer7_12 7=layer7_13 := by decide
private theorem step7_13 : advance layer7_13 2=layer7_14 := by decide
private theorem step7_14 : advance layer7_14 7=layer7_15 := by decide

/- Closed local walks for the other nonzero parameters. These preserve
finite counterexamples to an acyclicity-only argument, not actual returns. -/
private def localCycle (d parity : Nat) (xs : List Nat) : Bool :=
  decide (0<xs.length ∧ xs.length%2=0) &&
  xs.all (fun u => decide (u<304)) &&
  (List.range xs.length).all (fun i =>
    twoEdgeArc (xs.getD i 0) (xs.getD ((i+1)%xs.length) 0)
      (if (parity+i)%2=0 then d else 9-d))

private theorem remaining_parameter_1_local_cycle :
    localCycle 1 0 [99,66,64,16,48,32,32,48,16,64,0,80,49,115]=true := by decide
private theorem remaining_parameter_3_local_cycle :
    localCycle 3 0 [65,115,150,180,89,99,99,82,180,153,123,66,48,48]=true := by decide
private theorem remaining_parameter_4_local_cycle :
    localCycle 4 1 [97,99,150,196,57,147,35,150,260,8]=true := by decide
private theorem remaining_parameter_5_local_cycle :
    localCycle 5 0 [97,99,150,196,57,147,35,150,260,8]=true := by decide
private theorem remaining_parameter_6_local_cycle :
    localCycle 6 0 [82,180,153,123,66,48,48,65,115,150,180,89,99,99]=true := by decide
private theorem remaining_parameter_8_local_cycle :
    localCycle 8 1 [99,66,64,16,48,32,32,48,16,64,0,80,49,115]=true := by decide

/-- Both actual scan pairs are retained. Fifteen alternating residues
2/7 have no bounded two-edge predecessor, in either parity. -/
theorem even_odd_fifteen_residue_two_seven_impossible
    (A B L H P Q : Nat → Nat) (d : Nat) (hd : d=2 ∨ d=7)
    (ab : ∀ i, i<=15 → A i<=18)
    (lb : ∀ i, i<=15 → L i<=1) (hb : ∀ i, i<=15 → H i<=1)
    (pb : ∀ i, i<=15 → P i<=1) (qb : ∀ i, i<=15 → Q i<=1)
    (lo : ∀ i, i<15 → L (i+1)=(A i+L i)/10)
    (hi : ∀ i, i<15 → H i=(A i+H (i+1))/10)
    (even_row : ∀ i, i<15 →
      B i=(A (i+1)+L (i+1))%10+(A i+H (i+1))%10)
    (plo : ∀ i, i<15 → P (i+1)=(B i+P i)/10)
    (qhi : ∀ i, i<15 → Q i=(B i+Q (i+1))/10)
    (odd_row : ∀ i, i<15 →
      ((B i+P i)%10+(B i+Q (i+1))%10)%9=(if i%2=0 then d else 9-d)) :
    False := by
  let code : Nat → Nat := fun i => encode (A i) (L i) (H i) (P i) (Q i)
  have bound : ∀ i, i<=15 → code i<304 := by
    intro i h
    exact encode_lt _ _ _ _ _ (ab i h) (lb i h) (hb i h) (pb i h) (qb i h)
  have arc : ∀ i, i<15 →
      twoEdgeArc (code i) (code (i+1)) (if i%2=0 then d else 9-d)=true := by
    intro i h
    have d0 := decode_encode (A i) (L i) (H i) (P i) (Q i)
      (lb i (by omega)) (hb i (by omega)) (pb i (by omega)) (qb i (by omega))
    have d1 := decode_encode (A (i+1)) (L (i+1)) (H (i+1)) (P (i+1)) (Q (i+1))
      (lb (i+1) (by omega)) (hb (i+1) (by omega))
      (pb (i+1) (by omega)) (qb (i+1) (by omega))
    simp only [code,twoEdgeArc,mid,
      d0.1,d0.2.1,d0.2.2.1,d0.2.2.2.1,d0.2.2.2.2,
      d1.1,d1.2.1,d1.2.2.1,d1.2.2.2.1,d1.2.2.2.2,
      ← even_row i h,decide_eq_true_eq]
    exact ⟨lo i h,hi i h,plo i h,qhi i h,odd_row i h⟩
  rcases hd with rfl | rfl
  · have h0 : code 0∈layer2_0 := List.mem_range.mpr (bound 0 (by decide))
    have h1 : code 1∈advance layer2_0 2 :=
      advance_mem _ _ _ _ h0 (bound 1 (by decide)) (by simpa using arc 0 (by decide))
    rw [step2_0] at h1
    have h2 : code 2∈advance layer2_1 7 :=
      advance_mem _ _ _ _ h1 (bound 2 (by decide)) (by simpa using arc 1 (by decide))
    rw [step2_1] at h2
    have h3 : code 3∈advance layer2_2 2 :=
      advance_mem _ _ _ _ h2 (bound 3 (by decide)) (by simpa using arc 2 (by decide))
    rw [step2_2] at h3
    have h4 : code 4∈advance layer2_3 7 :=
      advance_mem _ _ _ _ h3 (bound 4 (by decide)) (by simpa using arc 3 (by decide))
    rw [step2_3] at h4
    have h5 : code 5∈advance layer2_4 2 :=
      advance_mem _ _ _ _ h4 (bound 5 (by decide)) (by simpa using arc 4 (by decide))
    rw [step2_4] at h5
    have h6 : code 6∈advance layer2_5 7 :=
      advance_mem _ _ _ _ h5 (bound 6 (by decide)) (by simpa using arc 5 (by decide))
    rw [step2_5] at h6
    have h7 : code 7∈advance layer2_6 2 :=
      advance_mem _ _ _ _ h6 (bound 7 (by decide)) (by simpa using arc 6 (by decide))
    rw [step2_6] at h7
    have h8 : code 8∈advance layer2_7 7 :=
      advance_mem _ _ _ _ h7 (bound 8 (by decide)) (by simpa using arc 7 (by decide))
    rw [step2_7] at h8
    have h9 : code 9∈advance layer2_8 2 :=
      advance_mem _ _ _ _ h8 (bound 9 (by decide)) (by simpa using arc 8 (by decide))
    rw [step2_8] at h9
    have h10 : code 10∈advance layer2_9 7 :=
      advance_mem _ _ _ _ h9 (bound 10 (by decide)) (by simpa using arc 9 (by decide))
    rw [step2_9] at h10
    have h11 : code 11∈advance layer2_10 2 :=
      advance_mem _ _ _ _ h10 (bound 11 (by decide)) (by simpa using arc 10 (by decide))
    rw [step2_10] at h11
    have h12 : code 12∈advance layer2_11 7 :=
      advance_mem _ _ _ _ h11 (bound 12 (by decide)) (by simpa using arc 11 (by decide))
    rw [step2_11] at h12
    have h13 : code 13∈advance layer2_12 2 :=
      advance_mem _ _ _ _ h12 (bound 13 (by decide)) (by simpa using arc 12 (by decide))
    rw [step2_12] at h13
    have h14 : code 14∈advance layer2_13 7 :=
      advance_mem _ _ _ _ h13 (bound 14 (by decide)) (by simpa using arc 13 (by decide))
    rw [step2_13] at h14
    have h15 : code 15∈advance layer2_14 2 :=
      advance_mem _ _ _ _ h14 (bound 15 (by decide)) (by simpa using arc 14 (by decide))
    rw [step2_14] at h15
    exact List.not_mem_nil h15
  · have h0 : code 0∈layer7_0 := List.mem_range.mpr (bound 0 (by decide))
    have h1 : code 1∈advance layer7_0 7 :=
      advance_mem _ _ _ _ h0 (bound 1 (by decide)) (by simpa using arc 0 (by decide))
    rw [step7_0] at h1
    have h2 : code 2∈advance layer7_1 2 :=
      advance_mem _ _ _ _ h1 (bound 2 (by decide)) (by simpa using arc 1 (by decide))
    rw [step7_1] at h2
    have h3 : code 3∈advance layer7_2 7 :=
      advance_mem _ _ _ _ h2 (bound 3 (by decide)) (by simpa using arc 2 (by decide))
    rw [step7_2] at h3
    have h4 : code 4∈advance layer7_3 2 :=
      advance_mem _ _ _ _ h3 (bound 4 (by decide)) (by simpa using arc 3 (by decide))
    rw [step7_3] at h4
    have h5 : code 5∈advance layer7_4 7 :=
      advance_mem _ _ _ _ h4 (bound 5 (by decide)) (by simpa using arc 4 (by decide))
    rw [step7_4] at h5
    have h6 : code 6∈advance layer7_5 2 :=
      advance_mem _ _ _ _ h5 (bound 6 (by decide)) (by simpa using arc 5 (by decide))
    rw [step7_5] at h6
    have h7 : code 7∈advance layer7_6 7 :=
      advance_mem _ _ _ _ h6 (bound 7 (by decide)) (by simpa using arc 6 (by decide))
    rw [step7_6] at h7
    have h8 : code 8∈advance layer7_7 2 :=
      advance_mem _ _ _ _ h7 (bound 8 (by decide)) (by simpa using arc 7 (by decide))
    rw [step7_7] at h8
    have h9 : code 9∈advance layer7_8 7 :=
      advance_mem _ _ _ _ h8 (bound 9 (by decide)) (by simpa using arc 8 (by decide))
    rw [step7_8] at h9
    have h10 : code 10∈advance layer7_9 2 :=
      advance_mem _ _ _ _ h9 (bound 10 (by decide)) (by simpa using arc 9 (by decide))
    rw [step7_9] at h10
    have h11 : code 11∈advance layer7_10 7 :=
      advance_mem _ _ _ _ h10 (bound 11 (by decide)) (by simpa using arc 10 (by decide))
    rw [step7_10] at h11
    have h12 : code 12∈advance layer7_11 2 :=
      advance_mem _ _ _ _ h11 (bound 12 (by decide)) (by simpa using arc 11 (by decide))
    rw [step7_11] at h12
    have h13 : code 13∈advance layer7_12 7 :=
      advance_mem _ _ _ _ h12 (bound 13 (by decide)) (by simpa using arc 12 (by decide))
    rw [step7_12] at h13
    have h14 : code 14∈advance layer7_13 2 :=
      advance_mem _ _ _ _ h13 (bound 14 (by decide)) (by simpa using arc 13 (by decide))
    rw [step7_13] at h14
    have h15 : code 15∈advance layer7_14 7 :=
      advance_mem _ _ _ _ h14 (bound 15 (by decide)) (by simpa using arc 14 (by decide))
    rw [step7_14] at h15
    exact List.not_mem_nil h15

/-- The residue exclusion concerns the SAME actual phase-six row; the
phase-four source starts one cell earlier and all actual scans are retained. -/
theorem returning_phase_six_not_fifteen_residue_two_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r d : Nat) (hd : d=2 ∨ d=7) (hmargin : r+14<(R 0).length) :
    ¬(∀ i, i<15 →
      cell (fullRow k R 6) (8+r+i)%9=(if i%2=0 then d else 9-d)) := by
  intro target
  have edge4 : Accept (rightFrameAt 4) (fullRow k R 4) (fullRow k R 5) :=
    existingFifteenEdge k R hk h 4
  have edge5 : Accept (rightFrameAt 5) (fullRow k R 5) (fullRow k R 6) :=
    existingFifteenEdge k R hk h 5
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingFifteenPorts u).1
    have hr := existingFifteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  let A : Nat → Nat := fun i => cell (fullRow k R 4) (7+r+i)
  let B : Nat → Nat := fun i => cell (fullRow k R 5) (8+r+i)
  let L : Nat → Nat := fun i =>
    lowAt (fullRow k R 4) (rightFrameAt 4).lowIn (7+r+i)
  let H : Nat → Nat := fun i =>
    highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+r+i)
  let P : Nat → Nat := fun i =>
    lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r+i)
  let Q : Nat → Nat := fun i =>
    highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r+i)
  have low4 : ∀ i, i<15 → L (i+1)=(A i+L i)/10 := by
    intro i hi
    have e := existingFifteenLowSucc (fullRow k R 4) (rightFrameAt 4).lowIn
      (7+r+i) (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using e
  have high4 : ∀ i, i<15 → H i=(A i+H (i+1))/10 := by
    intro i hi
    have e := existingFifteenHighSucc (fullRow k R 4) (rightFrameAt 4).highIn
      (7+r+i) (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using e
  have row4 : ∀ i, i<15 →
      B i=(A (i+1)+L (i+1))%10+(A i+H (i+1))%10 := by
    intro i hi
    have crop : (rightFrameAt 4).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 4 (8+r+i)
      (fullRow k R 4) (fullRow k R 5) edge4 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_pos (show 4%2=0 from rfl),crop,Nat.sub_zero] at e
    have previous : 8+r+i-1=7+r+i := by omega
    have next : 7+r+(i+1)=8+r+i := by omega
    dsimp only [A,B,L,H]
    rw [next]
    simpa only [previous,cell] using e
  have low5 : ∀ i, i<15 → P (i+1)=(B i+P i)/10 := by
    intro i hi
    have e := existingFifteenLowSucc (fullRow k R 5) (rightFrameAt 5).lowIn
      (8+r+i) (by rw [hlen]; omega)
    simpa only [B,P,Nat.add_assoc] using e
  have high5 : ∀ i, i<15 → Q i=(B i+Q (i+1))/10 := by
    intro i hi
    have e := existingFifteenHighSucc (fullRow k R 5) (rightFrameAt 5).highIn
      (8+r+i) (by rw [hlen]; omega)
    simpa only [B,Q,Nat.add_assoc] using e
  have row5 : ∀ i, i<15 →
      ((B i+P i)%10+(B i+Q (i+1))%10)%9=(if i%2=0 then d else 9-d) := by
    intro i hi
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 5 (8+r+i)
      (fullRow k R 5) (fullRow k R 6) edge5 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬5%2=0 from by decide),crop,Nat.sub_zero] at e
    have output :
        cell (fullRow k R 6) (8+r+i)=
          (B i+P i)%10+(B i+Q (i+1))%10 := by
      simpa only [B,P,Q,cell,Nat.add_assoc] using e
    exact (congrArg (fun z : Nat => z%9) output).symm.trans (target i hi)
  exact even_odd_fifteen_residue_two_seven_impossible A B L H P Q d hd
    (fun i _ => existingFifteenCellBound _ edge4.1 (7+r+i))
    (fun i _ => existingFifteenLowBound _ edge4.1 _ (7+r+i) (low_in_le 4))
    (fun i _ => existingFifteenHighBound _ edge4.1 _ (7+r+i) (existingFifteenFrameHigh 4))
    (fun i _ => existingFifteenLowBound _ edge5.1 _ (8+r+i) (low_in_le 5))
    (fun i _ => existingFifteenHighBound _ edge5.1 _ (8+r+i) (existingFifteenFrameHigh 5))
    low4 high4 row4 low5 high5 row5

/-- Any explicitly supplied long alternating lift profile in the SAME
phase-six row excludes normalized parameters two and seven. This theorem
does not supply the occurrence of that profile. -/
theorem returning_long_lift_profile_parameter_ne_two_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n d : Nat) (C : Nat → Nat)
    (hmargin : r+n<(R 0).length) (hn : 15<=n)
    (profile : ∀ i, i<n →
      cell (fullRow k R 6) (8+r+i)=(if i%2=0 then d else 9-d)+9*C i) :
    d≠2 ∧ d≠7 := by
  have exclude : d=2 ∨ d=7 → False := by
    intro hd
    apply returning_phase_six_not_fifteen_residue_two_seven k R hk h r d hd (by omega)
    intro i hi
    have value := profile i (by omega)
    by_cases parity : i%2=0
    · simp only [if_pos parity] at value ⊢
      rcases hd with hd | hd <;> omega
    · simp only [if_neg parity] at value ⊢
      rcases hd with hd | hd <;> omega
  exact ⟨fun hd => exclude (Or.inl hd),fun hd => exclude (Or.inr hd)⟩

end NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound

#print axioms NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound.even_odd_fifteen_residue_two_seven_impossible
#print axioms NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound.returning_phase_six_not_fifteen_residue_two_seven
#print axioms NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound.returning_long_lift_profile_parameter_ne_two_seven
