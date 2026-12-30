# Padded earliest-ancestor proposal

Status: preliminary all-parameter argument; no new native proof is claimed.
The case r=0 is the already checked sixteen-row witness at65d7f0c5.
Manager599 owns the all-parameter Lean continuation; researcher607 remains on
the distinct F5 cache export. No duplicate family native work is authorized here.

For r>=0, take the decimal digit word

`[1,4,9,9] ++ replicate(2*r+1,8) ++ replicate(2*r+1,7) ++ [5,3,0,0]`.

Its full paired row is proposed as
`[1,4,12,14] ++ replicate(4*r+2,15) ++ [14,12,4,1]`.
This pads the EARLIEST genuine ancestor, so later rows arise by ordinary
reverse-and-add. It does not pad U independently while dropping incoming carries.

The intended extension preserves the eight incoming generations before U18,
then the seven-step first-palindrome tail. All widths should gain4r. The initial
modulo9 residue becomes1+3r, while the odd lengths of the two central digit runs
preserve divisibility by11. The proposed actual196 phase label is14+8r; its
modulo9 cycle matches1+3r. Both numerical width inequalities then scale from the
checked r=0 case.

Manager599 reported a finite check at r=0,1,2,3 and a single middle-block form
for each later row, with final decimal word `8750866 ++ 6^(4r) ++ 6680578`.
That report is computational evidence, not a proof for all r. The required
all-parameter statements include exact normalization/carry transport, canonical
widths, all nonpalindrome times0..14, terminal palindrome at15, and the modular
phase/width identities. No actual196 membership or unbounded incoming depth is
asserted.

The companion excluded-from-build `proposals/PaddedAncestor.lean.in` records the
literal parameterized digit word and its numeric evaluation only. It contains
no unfinished theorem, sorry, admit, or new axiom. It is SOURCE_ONLY and has not
been compiled in this packet.
