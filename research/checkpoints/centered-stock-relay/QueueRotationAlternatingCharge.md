# P53 mixed ancestral queue: exact alternating-charge grammar

Date: 2026-12-31 Pacific. Source: main commit
`096e9ef61865659ec9f54aa103cb36cb40726143`,
`Recovery962P53PeriodicAncestralAlphabet.lean`, blob
`13a851a7415318c4bd68a19ee1a22047559f299f`.
This is an arithmetic obstruction and a finite quotient for variable queue
replacement, not a decimal Lychrel existence proof. No original definitions
are modified. No unverified Lean module is added.

## 1. Physical checkpoint invariant

Write an odd-width physical folded word as (w,c), where w lists digit-pair
sums from the outside toward the center and c is twice the center digit.
For a word x put

    p(x)=(-1)^len(x)
    a(x)=sum_i (-1)^i x[i] mod 11
    g(x)=(a(x),p(x)).

For every realization as a decimal integer N (including arbitrary
individual digits realizing the pair sums),

    N = a(w)+p(w)*c/2 (mod 11).

This follows because both digits in a mirrored pair of an odd-width word
have the same power-of-10 sign modulo 11. At even width, rev(N)=-N mod 11;
at odd width, rev(N)=N mod 11. These facts remain true with leading zeros
in the padded reversal. Thus one genuine even-width addition establishes
divisibility by 11 forever. In the verified GFFFG ancestry the first G
makes the width even and the following F starts at even width. Any later
return to source phase 0 must satisfy N=0 mod 11. The initial seed need
not satisfy it.

Concatenation gives the exact dihedral group law over Z/11:

    (a,p)*(b,q) = (a+p*b,p*q)
    (a,p)^(-1) = (-p*a,p).

In particular arbitrary repetitions of source homogeneous nine have a
signature depending only on the parameter's parity. No contact-duration
bound is needed.

## 2. Exact source-phase signature alphabet

The phase-0 physical word has entry E, ordered queue of long/short tiles,
tail [10,14,9,2], and center c=10. The tail has even length and
alternating sum 3, so the right-end argument to the queue is z=3+5=8.

The following tables use (length parity, alternating sum modulo 11).
Bit strings are parameter parities in the original order; each stock has
the verified parameter+1 repetitions. These finite tables were computed
directly from ef, et, lf, lt, sf, st at phase 0 of the specified blob.

| Entry class | (parity,charge) | parameter bits |
|---|---|---|
| E0 | (0,4) | 10,01 |
| E1 | (1,2) | 00,11 |

| Tile | (parity,charge) | parameter bits |
|---|---|---|
| L | (1,9) | 0000,0011 |
| L | (0,6) | 1000,1011 |
| L | (0,3) | 0100,1110,1101,0111 |
| L | (1,1) | 1100,0110,0101,1111 |
| L | (0,0) | 0010,0001 |
| L | (1,4) | 1010,1001 |
| S | (1,2) | 000,011 |
| S | (0,1) | 100,111 |
| S | (0,4) | 010,001 |
| S | (1,10) | 110,101 |

Let G=(a,p) be the group product of the ordered queue. Divisibility by 11
is exactly a(E)+p(E)*(a+p*8)=0. Therefore the entire permissible aggregate
grammar consists of precisely four (entry parity, queue signature) states:

    E0: (10,+1), (4,-1)
    E1: ( 5,+1), (10,-1).

In particular the empty source queue is never divisible by 11 and cannot
be a post-ancestry return to this exact phase-0 entry/tail. This excludes
every pair of entry stock lengths, not just small examples.

## 3. Complete-round obstruction for residue-stable queue rotation

Suppose at successive actual returns to phase 0 the queue rotates its
first tile to the rear and tile signatures remain unchanged (stock lengths
may change by even increments). Allow entry stock parity to change and
allow arbitrary genuine durations. If T is the consumed tile signature,
then

    G_next = T^(-1) * G * T.

A complete round returns the aggregate to its original signature.

If G is a translation, its permitted charges are 10 and 5. Conjugation
by an even tile leaves the translation unchanged; by an odd tile it
negates the charge, giving 1 or 6, neither allowed. Hence every tile must
be even, entry parity cannot change, and the sum of the tile charges
must be 10 or 5 according to the entry.

If G is a reflection, its permitted charges are 4 and 10. For a tile
T=(b,q), conjugation produces the reflection charge q*(a-2*b) mod 11.
The complete permitted edge table is:

| Current charge | Consumed tile (parity,charge) | Next charge |
|---|---|---|
| 4 | L(0,0) | 4 |
| 4 | L(1,4) | 4 |
| 10 | L(0,3) | 4 |
| 10 | L(0,0) | 10 |
| 10 | S(1,10) | 10 |

There is no 4->10 edge. The sole 10->4 edge cannot occur in a complete
round. Thus an odd-total queue with E0 may contain only L(0,0) and
L(1,4), with an odd number of the latter. An odd-total queue with E1 may
contain only L(0,0) and S(1,10), with an odd number of the latter.
In particular, a residue-stable mixed odd queue can recur only in the
second form; a short tile of even length is impossible in either
odd-total case. Entry parity cannot fluctuate during a full rotation.

Physical growth constraint: at each such return the parity of the
folded pair count is preserved (entry parity, total queue parity and
tail parity are unchanged). An odd-to-odd physical macro with G_count
actual digit-growth steps has pair-count increment G_count/2. Thus
every macro in a complete residue-stable round has G_count=0 mod 4.
Since the known ancestral GFFFG contributes two growths, its remaining
return segment must contribute 2 mod 4 growths. This is a necessary
condition, not a construction.

## 4. Evolving queue grammar: arbitrary parity updates and replacement

The previous obstruction does NOT prohibit genuine regeneration with
changed signatures. Here is an exact finite quotient for that case.
If the old queue is T Q, the next queue is Q' U, define the residue debt

    D = g(Q)^(-1)*g(Q').

Then the necessary and sufficient arithmetic transition equation is

    G_next = g(T)^(-1)*G*D*g(U),

where both aggregate states must belong to the four permitted states in
section 2. Equivalently the suffix must supply precisely

    D_required = G^(-1)*g(T)*G_next*g(U)^(-1).

This is not just a total scalar sum: it retains order and parity. It
allows unequal caps (with independently measured signatures), different
tile types at consumption/regeneration, independently varying stocks,
and variable-duration macros. If the suffix remains the same ordered
tile list but changes each tile signature from t_i to t_i*d_i, write
S_i=t_(i+1)*...*t_k using the old signatures. Telescoping gives

    D = product_{i=1..k} (S_i^(-1)*d_i*S_i),

in increasing i. This is the exact noncommutative debt ledger for
simultaneously changing interior stocks. It immediately prunes a proposed
contact substitution whose suffix updates cannot pay D_required. A
prospective physical macro also must satisfy

    G_count/2 = (entryParity_next + queueParity_next)
              -(entryParity_old + queueParity_old) mod 2

for these fixed phase-0 tails and odd centers. Other entry/tail families
must recompute the affine boundary target rather than reuse these four
states.

This finite quotient is deliberately only necessary for physical
renewal. It is sufficient for divisibility by 11, NOT for a Walk,
CompleteStep, genuine leading/terminal carries, actual digit growth,
or nonpalindromicity. A real rotating queue certificate still requires
a physical substitution realizing these signatures, a nonempty
postfixed stock-resource set (or other well-founded positive supply
argument), and an explicit safety witness at every intervening clock.
No such substitution has been obtained here.

## 5. Reproducible finite certificate

Run the following with Python 3, passing the exact Lean source file
named above as argv[1]. It parses the literal arrays rather than
transcribing guessed cap shapes. The table computations and edge
enumeration were independently performed in JavaScript against the exact
GitHub blob. The symbolic proof uses the group law above. This script is
provided for reproducibility; the Lean kernel was not available in this
session and no kernel-validation claim is made for this new theorem.

```python
import json, itertools, sys
from pathlib import Path

data = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.startswith("def "):
        continue
    key = line.split()[1]
    if key not in {"ef", "et", "lf", "lt", "sf", "st", "tail"}:
        continue
    start = line.index("[")
    end = line.index(":List (", start)
    data[key] = json.loads(line[start:end])

def sig(w):
    return (len(w) % 2, sum((-1)**i*x for i,x in enumerate(w)) % 11)

def classes(prefix):
    f,t = data[prefix+"f"][0],data[prefix+"t"][0]
    assert all(x == [9] for x in t)
    out = {}
    for bits in itertools.product(range(2), repeat=len(t)):
        w = f[0].copy()
        for i,b in enumerate(bits):
            w += t[i]*(b+1)+f[i+1]
        out.setdefault(sig(w),set()).add("".join(map(str,bits)))
    return out

E,L,S = (classes(k) for k in "els")
assert E == {(0,4):{"10","01"}, (1,2):{"00","11"}}
assert L == {
    (1,9):{"0000","0011"}, (0,6):{"1000","1011"},
    (0,3):{"0100","1110","1101","0111"},
    (1,1):{"1100","0110","0101","1111"},
    (0,0):{"0010","0001"}, (1,4):{"1010","1001"}
}
assert S == {
    (1,2):{"000","011"}, (0,1):{"100","111"},
    (0,4):{"010","001"}, (1,10):{"110","101"}
}
assert data["tail"][0] == [10,14,9,2]
states = {(e,p,a) for e,b in E for p in (0,1)
          for a in range(11)
          if (b+(-1)**e*(a+(-1)**p*8))%11 == 0}
assert states == {(0,0,10),(0,1,4),(1,0,5),(1,1,10)}
edges = {(a,k,o,b,(-1)**o*(a-2*b)%11)
         for a in (4,10) for k,ts in (("L",L),("S",S))
         for o,b in ts if (-1)**o*(a-2*b)%11 in (4,10)}
assert edges == {(4,"L",0,0,4),(4,"L",1,4,4),
                 (10,"L",0,3,4),(10,"L",0,0,10),
                 (10,"S",1,10,10)}
print("Exact phase-0 parity alphabet and reflection edges verified")
```

## Next physical target

A proposed variable-duration contact rule should report T, U, aggregate
G,G_next, and every changed suffix tile signature, check the exact debt
identity, then check actual carry Walks and boundary terminal at each
clock. Prioritize a genuine parity-changing rule if the fixed-signature
round is ruled out. A parity quotient cycle by itself cannot establish
a decimal Lychrel seed.
