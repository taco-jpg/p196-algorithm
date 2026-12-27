# Residual third zero boundary: finite nine frontier

Status: SOURCE_ONLY_UNCOMPILED. These are new Lean sources and an author DATA review, not native verification or independent approval.

## Exact scope

The generic endpoint retains all original 26 arguments of ResidualThirdColumnSeven, including 7 < P. It retains the entire prior result and appends a consequence of M(6)=0. The actual endpoint retains the original 24 arguments and entire prior result, with the same canonical J/K/M/S/V/W/X witnesses. No M-back6 field or forward M→K→J condition is added.

The inherited zero boundary is X6=11, W6=1, V6=4, S6=9 and W7=V7=S7=9, M7=0. Its four X reflected-port choices remain.

## Two exact phases

At a cursor i, the phase parameter a is 7 or 2. The invariant is
- X(i−1)=a+9*backX(i−1), lowX(i)=backX(i−1);
- low(W,V,S)(i)=(0,0,1);
- back(W,V,S)(i)=(1,1,1).

X→W grows with Q=P+1. W→V→S→M are nongrowing at the same Q. The previous reflected X output is used only in the growing edge. All other edges use same-index low and reflected outputs.

Phase7 has four complete local cases:

| Case | W_i | V_i | S_i | M_i |
|---|---:|---:|---:|---:|
| Nine | 9 | 9 | 9 | 0 |
| Exit14 | 14 | 9 | 9 | 0 |
| Exit17-zero | 17 | 14 | 9 | 0 |
| Exit17-positive | 17 | 15 | 10+backV(i+1) | 1+2*backV(i+1)+backS(i+1) |

All X and W/V/S low/reflected carries are retained in the source's complete NineStep and ExitRows definitions. The last row has M_i in1..4. Phase2 forces the Nine row and restores phase7 at the next column. The supplemental local calculations contain21 phase7 states and8 phase2 states. A second enumeration uses linear output/carry equations instead of the producer's division formulas and obtains exactly the same states. These are local configurations, not complete finite words or actual196 realizations.

## Finite boundary argument

The retained W prefix gives W0=1, hence carryW1=0. Since Q=P+1,
backCarry W Q P = carry W(Q−P) = carryW1 = 0.

A continuing NineStep at i returns backCarry W Q(i+1)=1. With i<P this excludes i+1=P and gives i+1<P. The same argument already derives8<P from the original7<P premise and the inherited backW8=1; no generic caller strengthening is needed.

Two continuing steps advance i to i+2 and restore phase7. Nat.strongRecOn on P−i therefore yields
  ∃ n, i+2*n<P ∧ ExitRows(i+2*n) ∧
       ∀ k<n, NinePair(i+2*k).
The implementation rewrites the two cursor sums explicitly and reconstructs k=0 and k−1 separately. The initial cursor is8.

The new generic and actual conclusions include M8≤4 and a finite first exit at8+2*n, with every earlier complete nine pair.

## Remaining obligation

Exit14 and Exit17-zero still have M=0. An endless all-nine continuation is impossible in the finite word, but these exits prevent a whole-group contradiction from this argument alone. Root's separate forward-port coupling can test the actual exit frames. This source uses no such coupling and does not assume an endpoint value of M-back6.

## Provenance and execution

- Foundation: 8a865176625283648a8a20dd2411ed77670eb0a2.
- Existing group3 packet: 0a72db55990d3916fc5cb565f134dbf0f1a82566.
- Existing independent source review: c0d654a2bebf9e5157f1d50c0ff56b40fcd0e3f3,935 checks+24 findings.
- New phase input: a11a6fcbc350d47426a37c9c586cd4b55fa191e1.
- New phase producer: 17a8fa213e81a6c06b125eeba201162cdab28b1b.
- New phase DATA: 74346aee668a298ee0d1dca25661ea0931d87869.

Code and complete inputs were genuinely saved and fully read back before their cloud DATA execution. The earlier source-only draft with explicit generic8<P remains immutable history; the final source restores the original7<P interface and derives8<P internally. No Lean, host, provider-original, ref or admission action occurred.
