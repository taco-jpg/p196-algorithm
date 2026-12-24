# Original196 exclusion for the fixed m14 control word

Status: complete Lean source, independently reviewed; compilation, official replay, 和 imported audit are pending.

For any s >= 101, canonical digits d of orbit 196 s at width 33 cannot have paired prefix [11,8,8,6,7,2,16,9,0,3,0,4,2,9,0,8] 和 centre coefficient 10.

The prefix gives [11,8,8]. The original thirteenth-predecessor theorem is applied with t=s+12 和 m=14. It returns a canonical predecessor e13 at width 33 with carry zero 和 a complete nextColumns join to the SAME supplied d. The join transports all sixteen target coefficients 和 the original centre coefficient. The fixed-word finite obstruction then contradicts this original predecessor.

The finite core is retained in parent a29b3a8c13b87ec4e7bc67f455c18b28ce1be427. The required thirteenth source modules are retained through additional parent f9f7355382363045e149a5617f860aff3806784a. This statement excludes the specific control word from the late original196 orbit; it does not exclude every thirteen-row history or resolve P196.

The source contains one public endpoint. The audit reproduces its entire type. No native verification is claimed for any pending dependency.
