# Actual incoming family for the retained [1,5,12,9] return

## Full statement

`OneFiveTwelveNineIncoming.actual196_one_five_twelve_nine_incoming` starts with a supplied canonical row of `orbit 196 k`, width `W≥5`, exterior `[1,5,12,9]`. It derives `8≤W`, a positive clock, and the SAME canonical predecessor at `k−1,W−1`.

The predecessor is growing and has exterior

`[10,4+9*a,8+9*b,1+9*c]`.

All four parameters `a,b,c,t` are bounded by1. The complete low carry vector is `[0,1,a,b,c]`; the reflected carry vector is `[1,a,b,c,t]`. Admissibility, overflow1, exact next width, and the full next-column join to the supplied current row are in the public statement. The original row is assumed actual; the proof never treats an arbitrary local row as an orbit occurrence.

The complete raw type is1203bytes with nine explicit audit arguments. Source11318bytes and audit1829bytes are SOURCE_ONLY_UNCOMPILED. Author and whole-returned checks are54/0. Genuine source/API review and native compilation remain pending.

## Actual width boundary

Admissibility of the SAME current row excludes the three small widths before its predecessor is selected.

- At width5, reflection equates columns1 and3, contradicting5 and9.
- At width6, reflection equates columns2 and3, contradicting12 and9.
- At width7, column3 is the center. Its required even parity contradicts9.

Thus the growing predecessor has width at least7. Its full admissibility and the SAME carry array retain any central overlaps. The statement does not claim every independent bit assignment is globally realizable.

## Paired incoming equations

Outer column1 excludes the nongrowing incoming branch by the accepted Prefix obstruction. The growing head is10 and the first low carry is1. Two existing literal scalar proofs give source second `4+9*a`, source third `8+9*b`, and low carries `a,b`.

The new fourth-cell obligation is

`c = (x+t)/10`

and

`9 = (x+b)%10 + (8+9*b+c)%10`,

with `x≤18` and `b,c,t≤1`. Its Lean proof splits the existing b and c bits, then uses integer arithmetic. The result is `x=1+9*c`. The next low carry is therefore c.

Both choices remain:

| c | Incoming fourth x | Compatible b,t under this one scalar cell |
|---|---|---|
| 0 | 1 | both b values and both t values |
| 1 | 10 | both b values and both t values |

`SCALAR_EVIDENCE.json` records the eight bounded cell solutions as computational evidence only. It is not an orbit search and does not establish physical central compatibility. The matching private Lean theorem is included in the source.

## Reuse and research significance

Nine utility declarations are literal copies from Task24's source. The two preceding scalar declarations are literal copies from corrected Task19. Both complete donor sources and their separate genuine reports are retained in `AUTHOR_INPUTS.json`. Their native-pending status is not upgraded. Only the accepted Foundation and Prefix files are direct imports.

Task28 retains this exact return at the original B clock `(((k−14)−2)−1)−1`, width `NH−1`. The new standalone result is the next actual incoming family for that port. This packet does not yet insert it into Task28's complete parent type and does not close a uniform actual-clock induction. All other return ports remain unresolved.

Run `node reproduce.mjs` to repeat the complete source/API and bounded fourth-cell checks. The runner invokes no Lean or original/native tool.
