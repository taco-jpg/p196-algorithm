# Virtual palindromic half carry laws

Exact source `626e60fadfba3fd6f5ba39c072c347ceddd26560`, independently strict Lean 4.19 and official kernel replay passed all five printed endpoints with only standard axioms.

The source concerns the original local forward and reflected carry recurrences, given explicit carry, range, midpoint and reflection hypotheses. This is not the still-separate bridge from literal `Accepts` paths.

* Even palindromic raw half with actual flat carry boundary remains palindromic.
* Strict-high even growth yields a palindromic virtual odd raw half once the true doubled center is halved and appended.
* An odd virtual palindrome with head at most 4 remains virtual-palindromic through flat input.
* Odd virtual palindrome with head 5–8 and strict second coefficient develops one exact +1 near-center defect and a −10 virtual center debt under the stipulated true carry equations, relative to the nominal palindromic image.

No global reset, all-time drift bound, or decimal Lychrel existence is established. In particular a finite debt-generating step does not imply the debt can be reset before growing genuine defects consume the mirrored payload.

## Original actual path adapter

`VirtualPalindromicPhysical.lean` exact blob `9371441cef778f275a7d2fa5b1b8508fe7820cf2` independently passed strict Lean 4.19 and official kernel replay (three printed endpoints, standard axioms only). It derives the local carry data from the original `Accepts` path and proves the even F physical emitted palindrome and strict even G virtual palindrome from the original `emit` and `terminalCenter`. The odd local gauge results above are stated in carry-recursion form. No productive gauge reset is assumed or claimed.
