# Exact diagnosed quotient-window repair

Native run51734955269 accepted max18 through strict compilation, official SAME-object replay 和 full imported audit. The following small4/5 source failed at only the two listed private proof bodies: growing_predecessor67:2 和 both first_fifth_profile branches93:32. Its compiler emitted failed-elaboration sorryAx; there is no accepted object or theorem for that failed attempt.

The replacement preserves every private statement, every public statement/proof byte, the entire1783-byte audit, all options 和 all imports.

For growing_predecessor, split y<10 from10≤y. In the first window y%10=y; the equation forcesy≤7, hence(y+c)/10=0 和y=7. In the second window both y/10 和(y+c)/10 are1; Nat.mod_add_div givesy=16.

For first_fifth_profile, split the existing binary a into0/1. At a0, y<10 forces quotient0, y9,c0; the upper window givesy18. At a1, y<9 和y9 each contradict13; in the upper window (y+1)/10=(y+c)/10=1, givingy18. Every quotient fact follows from existing bounds. No new hypothesis or residue enumeration is introduced.

Status: source complete; independent review 和 native verification pending. Original decimal196 remains UNRESOLVED.
