# Measured width-five carry contradiction repair

The original FourteenThirteen theorem constructs the SAME nongrowing predecessor and then excludes width five. The scalar predecessor proof already gives the low depth-two carry as zero. The reflected depth-three carry is one; at width five its index is two. The measured failed omega leaf reported separate carry(2+1) and carry3 atoms. The correction supplies the explicit depth-two equality proof; no unique compiler-internal cause is asserted.

The sole correction types the existing low carry explicitly as `carry (columnSum r W) 2 = 0`. Equality transitivity with the existing typed `carry (columnSum r W) 2 = 1` yields `(0 : Nat) = 1`; constructor discrimination closes that impossible branch. The full public proposition, hypotheses, witness, all carry arrays, width-six boundary and imported audit remain byte-identical.

The width-six boundary was inspected for the same issue. It already rewrites the reflected index into the desired typed carry3 equality, so its complete proof is unchanged. No additional scalar proof, hypothesis, source import, resource option, native run or accepted proof execution is introduced.

Root supplied the actual original compiler diagnosis and proposed the typed carry identity repair. R126 authored this exact one-frame source correction. The prior genuine static review is retained as provenance; it is not evidence that the failed original elaboration succeeded. The current pair is source-only until genuine current review and the designated native run complete.
