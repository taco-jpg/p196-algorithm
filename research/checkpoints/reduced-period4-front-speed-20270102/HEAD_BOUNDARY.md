# True-end boundary extension: no f<2 escape

2027-01-02. **Paper adapter + executed local arithmetic; Lean source only.** Extends the ordinary-tip theorem in [README.md](README.md). No decimal Lychrel witness.

The independently checked [necessary head cycle](../strict-gf-autonomous-reduced-ray/HEAD_CYCLE.md) has the actual matched first two pairs 11,54,49,37 in this cyclic order, eventually on any infinite strict-GF reduced ray. At a B checkpoint with no ordinary exterior defect (f<=1, including a perfectly clean prefix), all coordinates i>=2 up to the last outside-collar index agree with B at one of four spatial offsets. Thus once the necessary head cycle holds, there are exactly sixteen possible initial two-column boundaries: four head phases times four body offsets. This is not a cap scan or a choice of independently reset temporal head digits.

At column zero of the literal affine map J=10^m+11D+2, the raw low column is l0+2, raw high column h0+1, rather than ordinary adjacent sums. The low carry starts at zero; the high carry is the actual interior bit. Symmetric addition has initial low carry zero. At later columns use the ordinary equations in the main report. The right-side incoming high bits in the local evaluation can be chosen zero since every retained prefix is separated from that synthetic cut by four settled bulk columns. The general reset argument proves that agreeing physical prefixes with a sufficiently long common clean suffix give identical output prefixes after trimming four cells. Thus for an actual clean prefix through index39 (or any longer one), the first 24 cells of the four-epoch output agree with the test; this is enough to see every reported ordinary tip. The actual center and parity remain arbitrary and are not moved into the synthetic cut.

The checker evaluates only those sixteen forced head/offset cases, starts with the two literal outer pairs plus 42 B pairs, trims four columns at each epoch, and checks both possible bits of both synthetic high incoming carries at every evaluated epoch. In each of the sixteen cases, either a genuine necessary head transition fails, or after four GF epochs a defect at an ordinary index >=2 is present. Table entries Fk mean failure of the necessary head calendar at epoch k; integer entries give the innermost retained mismatch at the next B checkpoint:

| head at B | offset0 | offset1 | offset2 | offset3 |
|---|---:|---:|---:|---:|
| 11 | 6 | 7 | 8 | F4 |
| 54 | F4 | F1 | 8 | 7 |
| 49 | F4 | F2 | 6 | 7 |
| 37 | 8 | F3 | 5 | F3 |

All nine nonrejected cases produce an ordinary defect at indices5..8. For example a perfectly clean B at phase head54, offset0, produces head49→37→11→55, contradicting the necessary recurrent head54. The offset1 case fails immediately (next pair 5,(9,0)).

**Extended conclusion.** Suppose an infinite strict-GF ray with this fixed B,C,E,H reference and spatial offset has a fixed center collar K and a clean suffix of at least40 ordinary pairs outside that collar at every B checkpoint, where the exterior mismatch index is allowed to be -1 (no mismatch) or 0/1. Start sufficiently late that the necessary head cycle holds and at least the first40 columns exist outside the collar. If the exterior already has a mismatch f>=2, use the main theorem. Otherwise the sixteen-case result supplies such a mismatch within one B return or contradicts the necessary head calendar. Since the subsequent ordinary-tip drift is positive and the gap remains at least40 by assumption, no additional short-tip case can arise. The main speed contradiction now applies with no lower bound on the initial exterior mismatch index. This still makes no claim about permanently small gaps, collision/reflection at the true center, a different bulk or a changing calendar.

[head-boundary.js](head-boundary.js) commit f8a24e74a52f8521b061a406e34ee721a5060610 executed exact V8 PASS, 16 cases. Independent Python checked the corresponding literal finite padded integers and matched the table, including all head failure phases. [HeadBoundary.lean](HeadBoundary.lean) commit 8158e8dcbae6db6c4797fb4c7cfccee5c70ddc6d is SOURCE_ONLY_UNCOMPILED, uses the actual +2/+1 endpoint formula and explicit four-epoch finite checker. Original provider and head theorem are unchanged; this is not a newly kernel-verified endpoint.
