# Original14 second coefficient is at least eight

Status: SOURCE_REVIEWED_UNCOMPILED_UNREPLAYED

Complete source with 7 declarations: 4 exact copied helpers, 2 new scalar lemmas, 0 private original-row adapters, one public endpoint.

Original caps with b in {0,80,160} imply that the second coefficient of actual14 is at least8. Actual12 head3 moves to actual13 head8, restricting actual12 second to5/14. The next actual12 output bounds actual13 second below by4. Actual13 head8, low carry1, actual14 head17 force its incoming high carry to0. The actual14 second output is then at least8. All rows, carries, the complete scalar240 cycle remain those of the original caps. Width6 follows from the accepted width theorem.

Source: `849c89e656da1a21d35d46f5c863705cb2975450`. Independent source review: `ed8cb57131ed693fa465f44c86a4a0066993627e`. Compilation, kernel replay, endpoint axiom audit remain pending. Scalar diagnostics are auxiliary finite formula checks only. No full-cap existence or P196 verdict is asserted.
