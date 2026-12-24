# State21 source-neighbour pullback checkpoint

## Exact source 和 status

Task: p196-r90-state21-source-two-neighbour-pullback/fence1.
Parent coordination: Serotine4973, issue481.

Lean source Git blob: 905e94aacbb5d93695dfc827d9ea48d8ac9517ca.
Source: 12,000 UTF-8 bytes, 289 physical lines.
Module: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours.
Sole import: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn.

Suggested excluded source path:
research/checkpoints/serotine90-zero-gap-predecessor/marker-state21/ZeroGapMarkerState21SourceNeighbours.lean.txt

Complete source draft; native executions 0, official replays 0,
executed endpoint audits 0. No active-build or ref mutation.
The parent owns publication 和 canonical execution.
Independent source review is assigned to zero_gap_review.
Prerequisite State21NextColumn source 0f725049762ef8fdd8163906d9f15464d504d1b4
has independent source/API review PASS, but remains uncompiled.

Ordered public endpoints:
1. source_two_neighbour_restriction
2. physical_four_marker_source_two_neighbours

Both corresponding #print axioms commands are included.

## Physical claim

Premises retain the preceding State21 endpoint's SAME complete history:
Admissible q at width L; prefix 9,9,10,9; j>=6, j<L-4; nines on [4,j);
q(j)<=8 和 q(j)=4; g=nextColumns(q,L), W=nextWidth(q,L);
e=nextColumns(g,W), N=nextWidth(g,W); the three actual terminal zero
carries of e,h,k; the globally low fifth image m; 和 e(j+1)=4.

For A=q(j+1), B=q(j+2), the conclusion is:
- A=5 和 B in {2,3,4,11,12,13}; or
- A=14 和 B in {2,3,4,9,11,12,13},
  with B=9 implying carry q (L-(j+2))=0.

The exceptional pair (14,9) is retained. There is no sufficiency,
physical-realization, actual196-membership, graph/seed-census,
or conjecture-resolution claim.

## Shared scalar map

A=q(j+1), B=q(j+2), G=g(j+1), V=g(j+2), F=e(j+2).
p=carry q(j+2), r=carry q(L-(j+2)), s=carry q(L-(j+3)).
t=carry q(j+3), u=carry q(L-(j+1)).
v=carry g(W-(j+2)), b=carry g(W-(j+1)).
c=carry g(j+2), d=carry g(j+3), w=carry g(W-(j+3)).

Eight retained quotients:
p=A/10; u=(A+r)/10; b=(G+v)/10; c=(G+1)/10;
r=(B+s)/10; t=(B+p)/10; v=(V+w)/10; d=(V+c)/10.

Four retained emissions:
G+10*p=A+4+u;
4+10*c=G+5+b;
V+10*(t+u)=B+A+p+r;
F+10*(d+b)=V+G+c+v.

Bounds: A,B<=18 和 r,s,v<=1. Nonnegativity suffices for w.
The F-set {9,14,17,18} comes from the pending SAME-history State21 endpoint.

## Proof decomposition

First private ordinary-decide table: Fin19 x Fin2 x Fin2, 76 cases.
With G=A+4+(A+r)/10-10*(A/10), the next-four condition forces
A=5 or14, G=9, c=1, b=v=0.
The actual quotient v=(V+w)/10 gives V<=9.
The last shared emission becomes F+10*((V+1)/10)=V+10.

Second private ordinary-decide table: Fin2 x Fin19 x Fin2, 76 cases.
The Fin2 choice selects A=5 or14. The same B,s determine r,u,t,V,F.
V<=9 和 F in {9,14,17,18} imply the two B-sets 和 the zero-carry exception.

Only standalone two/three-variable arithmetic bridges use omega:
x+k=y implies x=y-k; a zero quotient bounds a nonnegative summand;
the fixed extra ten is cancelled from the second growth emission.
The public scalar proof uses substitutions 和 those small bridges.

The physical proof reuses accepted first_marker_two_step_output 和
first_marker_output_strip for actual prefix ports. It applies
folded_carry_transition 和 next_column_overflow_interior at j+1,j+2.
Every reflected index 和 literal g/e output alias is normalized explicitly.

## Exact finite evidence

The first table has 4 qualifying assignments. The second has 25,
matching the parent's evidence. Its sole B=9 assignment has A=14,s=r=0.
These remain computational observations accompanying the uncompiled Lean
proof source. The public formal conclusion exposes the required r=0.

```json
{
  "status": "read-only arithmetic evidence; uncompiled Lean draft pending",
  "first_total_cases": 76,
  "first_qualifying": [
    {
      "A": 5,
      "r": 0,
      "v": 0,
      "p": 0,
      "u": 0,
      "G": 9,
      "b": 0,
      "c": 1,
      "E": 4
    },
    {
      "A": 5,
      "r": 1,
      "v": 0,
      "p": 0,
      "u": 0,
      "G": 9,
      "b": 0,
      "c": 1,
      "E": 4
    },
    {
      "A": 14,
      "r": 0,
      "v": 0,
      "p": 1,
      "u": 1,
      "G": 9,
      "b": 0,
      "c": 1,
      "E": 4
    },
    {
      "A": 14,
      "r": 1,
      "v": 0,
      "p": 1,
      "u": 1,
      "G": 9,
      "b": 0,
      "c": 1,
      "E": 4
    }
  ],
  "second_total_cases": 76,
  "second_qualifying": [
    {
      "A": 5,
      "B": 2,
      "s": 0,
      "p": 0,
      "r": 0,
      "u": 0,
      "t": 0,
      "V": 7,
      "F": 17
    },
    {
      "A": 5,
      "B": 2,
      "s": 1,
      "p": 0,
      "r": 0,
      "u": 0,
      "t": 0,
      "V": 7,
      "F": 17
    },
    {
      "A": 5,
      "B": 3,
      "s": 0,
      "p": 0,
      "r": 0,
      "u": 0,
      "t": 0,
      "V": 8,
      "F": 18
    },
    {
      "A": 5,
      "B": 3,
      "s": 1,
      "p": 0,
      "r": 0,
      "u": 0,
      "t": 0,
      "V": 8,
      "F": 18
    },
    {
      "A": 5,
      "B": 4,
      "s": 0,
      "p": 0,
      "r": 0,
      "u": 0,
      "t": 0,
      "V": 9,
      "F": 9
    },
    {
      "A": 5,
      "B": 4,
      "s": 1,
      "p": 0,
      "r": 0,
      "u": 0,
      "t": 0,
      "V": 9,
      "F": 9
    },
    {
      "A": 5,
      "B": 11,
      "s": 0,
      "p": 0,
      "r": 1,
      "u": 0,
      "t": 1,
      "V": 7,
      "F": 17
    },
    {
      "A": 5,
      "B": 11,
      "s": 1,
      "p": 0,
      "r": 1,
      "u": 0,
      "t": 1,
      "V": 7,
      "F": 17
    },
    {
      "A": 5,
      "B": 12,
      "s": 0,
      "p": 0,
      "r": 1,
      "u": 0,
      "t": 1,
      "V": 8,
      "F": 18
    },
    {
      "A": 5,
      "B": 12,
      "s": 1,
      "p": 0,
      "r": 1,
      "u": 0,
      "t": 1,
      "V": 8,
      "F": 18
    },
    {
      "A": 5,
      "B": 13,
      "s": 0,
      "p": 0,
      "r": 1,
      "u": 0,
      "t": 1,
      "V": 9,
      "F": 9
    },
    {
      "A": 5,
      "B": 13,
      "s": 1,
      "p": 0,
      "r": 1,
      "u": 0,
      "t": 1,
      "V": 9,
      "F": 9
    },
    {
      "A": 14,
      "B": 2,
      "s": 0,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 0,
      "V": 7,
      "F": 17
    },
    {
      "A": 14,
      "B": 2,
      "s": 1,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 0,
      "V": 7,
      "F": 17
    },
    {
      "A": 14,
      "B": 3,
      "s": 0,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 0,
      "V": 8,
      "F": 18
    },
    {
      "A": 14,
      "B": 3,
      "s": 1,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 0,
      "V": 8,
      "F": 18
    },
    {
      "A": 14,
      "B": 4,
      "s": 0,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 0,
      "V": 9,
      "F": 9
    },
    {
      "A": 14,
      "B": 4,
      "s": 1,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 0,
      "V": 9,
      "F": 9
    },
    {
      "A": 14,
      "B": 9,
      "s": 0,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 1,
      "V": 4,
      "F": 14
    },
    {
      "A": 14,
      "B": 11,
      "s": 0,
      "p": 1,
      "r": 1,
      "u": 1,
      "t": 1,
      "V": 7,
      "F": 17
    },
    {
      "A": 14,
      "B": 11,
      "s": 1,
      "p": 1,
      "r": 1,
      "u": 1,
      "t": 1,
      "V": 7,
      "F": 17
    },
    {
      "A": 14,
      "B": 12,
      "s": 0,
      "p": 1,
      "r": 1,
      "u": 1,
      "t": 1,
      "V": 8,
      "F": 18
    },
    {
      "A": 14,
      "B": 12,
      "s": 1,
      "p": 1,
      "r": 1,
      "u": 1,
      "t": 1,
      "V": 8,
      "F": 18
    },
    {
      "A": 14,
      "B": 13,
      "s": 0,
      "p": 1,
      "r": 1,
      "u": 1,
      "t": 1,
      "V": 9,
      "F": 9
    },
    {
      "A": 14,
      "B": 13,
      "s": 1,
      "p": 1,
      "r": 1,
      "u": 1,
      "t": 1,
      "V": 9,
      "F": 9
    }
  ],
  "sets": [
    {
      "A": 5,
      "B": [
        2,
        3,
        4,
        11,
        12,
        13
      ]
    },
    {
      "A": 14,
      "B": [
        2,
        3,
        4,
        9,
        11,
        12,
        13
      ]
    }
  ],
  "exception": [
    {
      "A": 14,
      "B": 9,
      "s": 0,
      "p": 1,
      "r": 0,
      "u": 1,
      "t": 1,
      "V": 4,
      "F": 14
    }
  ]
}
```

Exact reproduction program with truncated natural subtraction:

```javascript
const sub=(a,b)=>Math.max(0,a-b);
const first=[];
for(let A=0;A<19;A++)for(let r=0;r<2;r++)for(let v=0;v<2;v++){
  const p=Math.floor(A/10),u=Math.floor((A+r)/10);
  const G=sub(A+4+u,10*p),b=Math.floor((G+v)/10),c=Math.floor((G+1)/10);
  const E=sub(G+5+b,10*c);
  if(E===4)first.push({A,r,v,p,u,G,b,c,E});
}
const second=[];
for(const A of [5,14])for(let B=0;B<19;B++)for(let s=0;s<2;s++){
  const p=Math.floor(A/10),r=Math.floor((B+s)/10),u=Math.floor((A+r)/10);
  const t=Math.floor((B+p)/10),V=sub(B+A+p+r,10*(t+u));
  const F=sub(V+10,10*Math.floor((V+1)/10));
  if(V<=9&&[9,14,17,18].includes(F))second.push({A,B,s,p,r,u,t,V,F});
}
JSON.stringify({first_total_cases:76,first_qualifying:first,
second_total_cases:76,second_qualifying:second},null,2);
```

## Outstanding verification

The complete proof attempt is preserved in the source blob. No Lean run or
unresolved compiler diagnostic exists for this new source. Independent review,
prerequisite acceptance, 和 the parent's canonical compilation/replay/audits
remain pending. No older accepted theorem was recompiled or independently
reproved for this checkpoint.
