# Bounded incoming-U probe

Status: Python computation only; no Lean absence theorem.

All27436 supplied width12 symmetric words were tested against the full fixed Z word. The four supplied heads were[12,1,3], [12,1,12], [12,10,3], [12,10,12]; the remaining three half entries ranged independently over0..18. There were0 exact fullword U→Z matches, so no ordinary first12 seed was constructed. No further family or width was searched.

Unformalized arithmetic diagnostic: in this supplied domain, U2 is3 or12. At output index3, the reflected source coefficient is U2, with a binary incoming carry. Its emitted digit is at most4; the other digit is at most9. Thus this output pair coefficient is at most13, whereas the fixed Z3 is14. This explains the finite-domain failure; coverage outside the supplied domain was not established by this probe.

The complete first11 witness remains unchanged. The follow-on literal Lean certificate was coordinated with control_lean as a separate module after its current8/10 freeze; no12 endpoint is supported.
