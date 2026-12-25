# Original37 low-one carry obstruction

Status: independent source review PASS; compilation, canonical replay 和 endpoint audit pending. P196 unresolved.

Endpoint: W20ScalarT240.Terminal37LowOneCut.caps_phase37_low_one_excluded.

Assume original capsB width rows=true, independent b=0/80/160, and the actual37 six-prefix is [12,11,8,6,3,1] or [12,15,13,11,7,1]. The endpoint additionally requires the SAME original row's actual highCarry at depth6 to equal0; it never substitutes a freely selected carry.

The sixth coefficient1 differs from scalar37=16/10/4. The accepted width-six and scalar-tail theorems therefore give width>=7. Take the same original36 moving edge at source depth7/target depth6. Its source is [13,a,b,d,e,f,g] with original actual inward carry c.

Writing j=(g+c)/10,k=(f+j)/10,m=(e+k)/10,n=(d+m)/10,p=(b+n)/10,q=(a+p)/10, the head equation gives a8/17. For the first target profile, successive coordinate equations give b3/12,d5/14,e1/10. For the second profile they give b7/16,d6/15,e5/14. These are necessary marginal domains, not realizable Cartesian products.

The fifth output is3 or7 respectively. In both cases its exact equation gives f2/11. The last output1 rules out f2, since its incoming high digit is at least2. With f11, the low carry into g is1. The last equation forces g9 and j0, hence the actual c0. The full low carry through [13,a,b,d,e,11,9] is1: all preceding low carries are bounded0/1, then11 emits1 and9 preserves it.

The accepted MovingNineTail.moving_nine_tail_impossible now applies to the actual original36 edge, source depth7 with final9, low carry1/high carry0, and target37 actual high carry0 at depth6. This is a contradiction. No parity identification of the unknown rows, additional width hypothesis, finite search, independent suffix inlet or closing-edge change is used.

Application: this removes the two low-one alternatives in the separate zero-four fifth/sixth working table c568cac8. That table's remaining fifth/sixth deductions still need their own original-caps formalization; this generic endpoint alone does not prove the whole zero-four branch empty.

Helpers moving_output, partial_bounds, take_succ_getD, three_prefix, four_prefix, five_prefix, six_prefix, seven_prefix are exact copies credited to source8cea072e87bda9b8fcf9fdf75d7d395d15353615. caps_edge_at is the accepted capsB projection, copied from8fff642ce980583f15f785f72a2c36c66997378f. No pending theorem is imported.
