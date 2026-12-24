# FurtherGrowthBound: independent source review

Status: STATIC_REVIEW_ONLY; SOURCE_ONLY_UNCOMPILED. No native Lean or checker invocation was made. No reviewed source or audit was modified. This review finds no source-level statement, carry-binding, or adapter-contract error; it does not establish compilation or proof acceptance.

## Exact inputs

- Module: `P196.Prefix10176.FurtherGrowthBound`.
- Endpoint: `physical_fourth_ge_sixteen`.
- Source: 4073 bytes; SHA256 `83388b0d108dcf42f0de34f69b165427b314e19a1b387432578665c68a0f3b35`; Git blob `7963c04c2861a3bc5fb7ca0c366c23bcf431e087`.
- Expected audit: 1287 bytes; SHA256 `a399a37d5edbde3ff016a43ea7f4d13e687e684f01b2e4b0eb82d2881b6cac8b`; Git blob `033039fc28d7b7dc1efba55f021a58a1db2b925b`.
- Pending imported endpoint: `P196.Prefix10176.NineFourth.physical_fourth_ge_fourteen`, source blob `4aa928d125ae9c0cf78bfbd046962b43e346e902`, source SHA256 `ac73df8abf0cdb3856ffdb18d8ff7e657ffb6a377b3f8b11c7b82237f5be8776`.
- Accepted transport contract inspected at commit `be4538a97c3f6c8ca51a2291cb11fd89a09bb4ca`, path `research/checkpoints/serotine89-prefix10171/branch1279/PhysicalTransport.lean.txt`, Git blob `fa2367d6e8d02d4acb5a703be2ccc028b67414ec`; accepted source SHA256 `19c626fedf31702ac33e034f0308a0a398a2a5aebf48682315763206f7970d6c`. Its proofs were reused, without reproof.

## Contract 和 carry binding

The proposition retains the SAME rows C,D,E,F, widths W,W,W,W+1, actual terminal clock 001, C admissibility, prefixes C=(3,10,16), D=(7,1,14), E=(14,3,9), F(2)=13, 和 W>=4. Admissibility of D 和 E comes from their displayed physical edges. The pending fourteen-bound is applied with precisely these C,D,E rows; `hEp.2.2` supplies E(2)=9.

The actual low carries at cuts 0,1,2,3 are:

| Row | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| C | 0 | 0 | 1 | 1 |
| D | 0 | 0 | 0 | 1 |
| E | 0 | 1 | 0 | 0 |

In particular, D's low inlet at its fourth coefficient is one. `hlD3` computes this from the actual recurrence; `heD3` uses this value correctly. E's fourth low inlet is zero but is not substituted into a D-row formula.

The accepted nongrowth API at D index2 gives `9 = 4 + (14 + carry D (W-3)) % 10`; the actual binary bound forces `carry D (W-3)=1`.

The accepted growth API is called at E input index1. Its output is F index2, 和 its high inlet is E cut W-2. Substitution gives `13 = 9 + (3 + carry E (W-2)) % 10`, forcing that carry to one. The SAME E-row high transition at input index2 gives `1 = (9 + carry E (W-3)) / 10`, forcing the next inward cut to one. No growth shift is lost.

Writing x=C(3), y=D(3), z=E(3), a=carry C(W-4), b=carry D(W-4), c=carry E(W-4), the final source uses the actual relations

```text
14 <= x <= 18; y <= 18; a,b,c <= 1;
y = (x+1)%10 + (x+a)%10;
z = (y+1)%10 + (y+b)%10;
1 = (y+b)/10;
1 = (z+c)/10.
```

These relations support the stated `14 <= y`, then `16 <= x`, 和 at x=16 force a=1. The source leaves this linear quotient/remainder closure to `omega`; successful elaboration remains a gate obligation.

## Overlapping widths

The code retains actual function applications rather than independent carry variables. All requested column indices satisfy their transport guards under W>=4; the shifted growth guard is 2<W. Natural subtraction identities match the accepted API exactly.

| Width | W-4 | W-3 | W-2 |
|---|---:|---:|---:|
| 4 | 0 | 1 | 2 |
| 5 | 1 | 2 | 3 |

At W=4, the derived D high carry at W-3 would equal its actual low carry at1, which is zero, while the derivation requires one. At W=5, it would equal D's actual low carry at2, also zero. The E growth cut W-2 likewise aliases actual E cut2 or3, both zero. Thus the full premises already exclude these small widths; the conditional theorem needs no separate exclusion premise. The cuts W-4 are actual cuts0 or1, including the fixed zero carry at0. No disjoint-end assumption, reset carry, independent witness, or unguarded fourth coefficient is present.

## Audit 和 scope

The expected audit repeats the exact full proposition 和 supplies all seventeen binders by name: C,D,E,F,W,hW,haC,hCD,hDE,hEF,hzC,hzD,hgE,hCp,hDp,hEp,hF2. Its axiom query names the same single public endpoint. No omitted premise or weakened conclusion was found.

The result is deliberately restricted to D=(7,1,14). Researcher94's Serotine3800 correction that E=(14,3,9) also has a `7119` ancestry does not invalidate this conditional statement. No broad ancestry classification or exclusion of that other branch is asserted or reviewed here.

Disposition: source contract suitable for the separately coordinated later gate, conditional on acceptance of the pending fourteen-bound. First fourteen-bound gate remains separate. No additional implementation, native verification, or branch exploration was performed.
