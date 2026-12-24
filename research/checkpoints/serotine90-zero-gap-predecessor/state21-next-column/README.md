# State21 next-column source checkpoint

## Scope 和 status

Task: p196-r90-state21-physical-next-column-restriction/fence1.
Parent coordination reference: Serotine4913.

Complete Lean source Git blob: 0f725049762ef8fdd8163906d9f15464d504d1b4.
Source size: 7,526 UTF-8 bytes, 175 physical lines.
Suggested excluded checkpoint path:
research/checkpoints/serotine90-zero-gap-predecessor/marker-state21/ZeroGapMarkerState21NextColumn.lean.txt

Module:
P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn

Sole import:
P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions

Native executions: 0. Official replays: 0. Endpoint audits executed: 0.
This complete source draft is excluded from the active build.
Its neighbour prerequisite awaits the separate canonical scalar repair.
Independent source review is assigned to zero_gap_review; the parent owns
publication, canonical execution 和 acceptance.

## Mathematical statement 和 proof structure

The scalar endpoint state21_label_restriction retains F<=18 和 binary
inward inlets r,s,t. Define image(a,l,h)=(a+l)%10+(a+h)%10,
B=image(F,0,r), C=image(B,0,s), D=image(C,0,t).
Under (F+r)/10=1, (B+s)/10=1, (C+t)/10=1 和 D<=9,
the endpoint concludes F=9 or F=14 or F=17 or F=18.
Its private ordinary decide proof covers Fin19 x Fin2 x Fin2 x Fin2,
exactly 152 scalar cases. The public Nat bridge retains the same inlets.

The physical endpoint physical_four_marker_next_four_next_label retains:
- one complete Admissible q at width L;
- prefix 9,9,10,9, first low marker j>=6 with j<L-4, 和 nines on [4,j);
- q(j)=4;
- g=nextColumns(q,L), W=nextWidth(q,L);
- e=nextColumns(g,W), N=nextWidth(g,W);
- h=nextColumns(e,N), k=nextColumns(h,N), m=nextColumns(k,N);
- all three actual terminal carries of e,h,k equal zero;
- m(i)<=9 at every i<N;
- e(j+1)=4.

It concludes e(j+2) is one of 9,14,17,18.
The existing physical_four_marker_next_four supplies h/k/m(j+1)=9
和 all three source high carries at N-(j+2)=1.
The actual image equations at j+1 force the three low carries at j+2=0.
The actual image equations 和 folded_carry_transition at j+2 supply
the scalar guards using inward image inlets at N-(j+3).
These two reflected boundaries remain distinct in every application.

There is no claim about q(j+2), a converse, complete-word sufficiency,
actual196 membership, or resolution of P196.

## Reused dependency APIs

Pending physical source: 366031983250997c46c23b040af3ae364b2e8e24.
Consumed endpoint:
ZeroGapMarkerNeighbourRestrictions.physical_four_marker_next_four.

Accepted source commit:
7b04f146c9a34d9a8ff13712e7c47e351ca8f54d.
Scalar.lean blob 2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c:
Direct196Nongrowth.image.
Profiles.lean blob f9daf7ce3824a29fc05cf2717100513d73b22a3e:
Direct196Nongrowth.next_column_eq_image.

Existing Foundation APIs:
carry_bounded, folded_carry_transition, NormalizationBridge.admissible_next,
carry, nextWidth, nextColumns 和 Admissible.

Included public audit commands:
#print axioms state21_label_restriction
#print axioms physical_four_marker_next_four_next_label

## Exact finite cross-check

Computational evidence only; the qualifying inlet assignments below imply
no physical realization. The complete ordinary-kernel proof attempt is in
the source blob.

```json
{
  "total_cases": 152,
  "qualifying_cases": [
    {
      "F": 9,
      "r": 1,
      "s": 1,
      "t": 1,
      "B": 9,
      "C": 9,
      "D": 9
    },
    {
      "F": 14,
      "r": 1,
      "s": 1,
      "t": 1,
      "B": 9,
      "C": 9,
      "D": 9
    },
    {
      "F": 17,
      "r": 0,
      "s": 1,
      "t": 1,
      "B": 14,
      "C": 9,
      "D": 9
    },
    {
      "F": 17,
      "r": 1,
      "s": 0,
      "t": 0,
      "B": 15,
      "C": 10,
      "D": 0
    },
    {
      "F": 17,
      "r": 1,
      "s": 0,
      "t": 1,
      "B": 15,
      "C": 10,
      "D": 1
    },
    {
      "F": 17,
      "r": 1,
      "s": 1,
      "t": 0,
      "B": 15,
      "C": 11,
      "D": 2
    },
    {
      "F": 17,
      "r": 1,
      "s": 1,
      "t": 1,
      "B": 15,
      "C": 11,
      "D": 3
    },
    {
      "F": 18,
      "r": 0,
      "s": 0,
      "t": 0,
      "B": 16,
      "C": 12,
      "D": 4
    },
    {
      "F": 18,
      "r": 0,
      "s": 0,
      "t": 1,
      "B": 16,
      "C": 12,
      "D": 5
    },
    {
      "F": 18,
      "r": 0,
      "s": 1,
      "t": 0,
      "B": 16,
      "C": 13,
      "D": 6
    },
    {
      "F": 18,
      "r": 0,
      "s": 1,
      "t": 1,
      "B": 16,
      "C": 13,
      "D": 7
    },
    {
      "F": 18,
      "r": 1,
      "s": 0,
      "t": 0,
      "B": 17,
      "C": 14,
      "D": 8
    },
    {
      "F": 18,
      "r": 1,
      "s": 0,
      "t": 1,
      "B": 17,
      "C": 14,
      "D": 9
    }
  ],
  "status": "read-only arithmetic cross-check; Lean draft pending",
  "allowed": [
    9,
    14,
    17,
    18
  ]
}
```

Exact read-only reproduction program:

```javascript
const image = (a, l, h) => (a + l) % 10 + (a + h) % 10;
const cases = [];
for (let F = 0; F < 19; F++)
  for (let r = 0; r < 2; r++)
    for (let s = 0; s < 2; s++)
      for (let t = 0; t < 2; t++) {
        const B = image(F, 0, r);
        const C = image(B, 0, s);
        const D = image(C, 0, t);
        if (Math.floor((F+r)/10) === 1 &&
            Math.floor((B+s)/10) === 1 &&
            Math.floor((C+t)/10) === 1 && D <= 9)
          cases.push({F, r, s, t, B, C, D});
      }
JSON.stringify({total_cases: 152, qualifying_cases: cases,
  allowed: [...new Set(cases.map(row => row.F))]}, null, 2);
```

## Remaining verification

No unresolved Lean diagnostic exists for this draft because it has not been
compiled. The complete proof attempt is preserved. Remaining gates are the
independent source review, prerequisite acceptance, 和 the parent's canonical
compilation/replay/axiom audits. No failed approach or unpreserved calculation
was omitted from this checkpoint.
