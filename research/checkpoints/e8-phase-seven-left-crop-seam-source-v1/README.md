# Exact phase-seven crop seam

Status: SOURCE ONLY, UNCOMPILED.

The three endpoints in `P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam` use the SAME positive `304*k` return and positive cap width. The public LocalColumns rule has raw-index premise `0 < j`; its phase7 instance at raw index8 reaches target bulk index7 after crop1. That target is the fixed zero in `word 8`.

The actual even6 and odd7 equations force `A6(8)=0`, `A7(8)=10`, and `H7(9)=0`. Reusing the unchanged LEFT profile yields first-cap coefficients `[0,10,0,10,0,10]` at phases2 through7 and reverse scans `H3(9)=H5(9)=H7(9)=0`.

The source imports only unchanged source-reviewed LEFT. Its logical closure is exactly100 accepted original622 records, LEFT, and this target. The width-one case reads source cell8 and permits successor scan9 at the row end; it reads no cell9. No interval, cap-head, parity, residue, FourEdge, Terminal, or Carry premise is added.

The complete API records all own declarations, seven exact private aliases, and 41 full supplier declarations. Every supplier body and all100 complete original records are preserved. The ordinary static checks verify text, source/interface bindings, dependency order, and the concrete index arithmetic. They do not compile or accept the Lean proof.
