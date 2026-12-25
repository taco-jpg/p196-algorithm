# Ten/Nine complete numerical control

Status: source only, uncompiled. P196 remains undecided.

The attached Lean source checks one complete alternate trajectory from 49549860340090. Three incoming edges reach 1069280788171970, whose paired prefix is [1,7,15,10,9,9,8,15]. Its seven outgoing edges have growth pattern 0001000 and terminate at palindrome 99990001210009999. All eleven listed integers are divisible by 11 and are nonzero modulo 3; the first ten are nonpalindromes.

The closed 17-conjunct endpoint contains canonical decimal representations for every row, every numeric step, every terminal carry and width, all residue conditions, the three incoming prefixes, the current eight-coordinate prefix, the later Q prefix, and the literal orbit-to-palindrome equalities. The complete type audit is attached. It imports only the existing accepted digit-sum foundation; no result about the actual 196 orbit is assumed or proved by this control.

This control prevents treating the local Ten/Nine conditions, these three incoming steps and these two residue conditions as a sufficient contradiction. It does not show that arbitrary support pairs are realizable, nor that this control occurs in the 196 orbit.

Separate exploratory ninth-column and third-incoming relaxations retained all eighteen candidate pairs. Their census counts are recorded as exploratory data and are not promoted to Lean theorems. The numerical control is the specific formalization target. Native compilation, same-object official replay and full imported-type audit remain required.
