# SAME oldest-width consequence

The full10 endpoint consumes the complete forty-field SixEightFourteenEighteenThreeOlderData and returns that whole record, LV>=5, and D=0 -> LV>=7. No canonical clock, new witness or map is added.

At LV=4, source symmetry gives v1=v2. The retained equations v1=5A and v2+10A=13+D+4B yield 15A=13+D+4B, impossible for the three retained bits. This proves the all-D bound LV>=5.

When D=0 and LV=5, v2 is the central coefficient and must be even. Its retained equation v2+10A=13+4B makes it odd. Thus LV>=6 in this branch.

The additional width-six case uses the SAME retained edge u->z, beyond the oldest prefix alone. LU=LV=6 and LZ=LU+1=7. Symmetry gives u3=u2. Retained u2=6+9B and lowU3=B make both summands of the growing fourth emission equal6, hence z3=12. The existing z ports give lowZ3=0 and highZ3=0. At LZ=7 the latter is lowZ4=0; the carry recurrence at3 instead gives lowZ4=(12+0)/10=1. Therefore LV=6 is impossible and LV>=7.

The full17 parent remains source-only pending its independent/native review. This consequence does not assert an actual clock. A separate actual caller may use its existing canonical width theorem on the SAME v, but that construction and any extra earlier maps are outside this module. Both D branches and all original words/ports remain in the returned parent.

Root independently proposed the width-four/width-five restrictions. BP authored this full-data Lean consumer and the additional SAME-edge width-six contradiction. Author static checks and assessments are not independent review or native elaboration.
