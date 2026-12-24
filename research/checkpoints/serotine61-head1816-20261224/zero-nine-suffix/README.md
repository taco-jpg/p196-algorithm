# SAME closing suffix experiment

Status before execution: source-only, not a Lean-verified theorem. The experiment concerns the original four closing edges72--75 returning a word beginning `[18,16,0,9,0]`. No period76 assumption or word-width limit is used.

The state fields `(l72,h72,p72,l73,h73,l74,h74,p74,h75)` retain actual normalization ports. Inputs are one phase72 cell `x` plus the four actual reverse carries of the remaining tails. `Model.lean.txt` is the complete Lean version of the transition relation. `search.py` implements exactly that relation with a first-terminal stopping rule.

After the six fixed initial cells, the possible port states are the eight literal `starts`. Their exhaustive physical coverage has not yet been formalized. A positive model path will be independently checked against the entire literal physical words. A negative model result alone is not a branch exclusion.

At termination, actual external reverse inlets are `(1,0,1,0)`. The terminal low/high digit sums must respectively produce the borders5,10,2 in frames72,73,74. Frame75 retains its actual final border through the complete physical-word check.

The finite state space contains12800 states: seven binary ports plus two decimal previous digits. The query stops after45 seconds if necessary; that outcome is explicitly incomplete. It cannot execute twice without deleting its exclusive marker, which is prohibited by the saved intent.

The earlier temporary directory disappeared before any execution. These source definitions were restored from the retained exact mathematical record. No old census is repeated.
