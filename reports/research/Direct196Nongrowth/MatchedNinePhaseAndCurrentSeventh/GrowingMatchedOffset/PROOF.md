# Generic matched growing offset

Status: SOURCE_ONLY_UNCOMPILED.

The full14 endpoint takes one actual admissible growing row at an interior index. The previous coefficient is base+9h and its two relevant carries are explicitly matched to h. If the actual next-row coefficient is base+c with1<=c<=8, the current coefficient is c+9 times its actual reflected carry, and the next lower carry equals that reflected carry.

The proof copies back_equation, growth_identity and incoming_a_base literally from accepted FourteenAdvance source d1675dc3e4ebb25c33a0801a6cc9fb9573f465e7. No scalar classifier is rederived. The actual growing identity and ordinary column equation cancel the matched old carry and yield q_i+back_i=c+10*low_next. The existing scalar helper then receives the actual carry recurrences and admissibility bounds.

The public statement does not add a base-range premise. Its regular offset range is1..8; offset0 and9 boundaries are excluded explicitly. It does not assert recurrence. Base3/6 with next output9 is a valid future instantiation only after every stated same-row hypothesis is supplied. The new public module remains uncompiled even though its private scalar source was previously accepted.

Author checks: 36 plus 11 findings, two complete reports byte-identical. A finite local arithmetic corroboration evaluates608 compatible assignments from the explicit scalar row relations. These are local checks, not actual196 occurrences or native verification.
