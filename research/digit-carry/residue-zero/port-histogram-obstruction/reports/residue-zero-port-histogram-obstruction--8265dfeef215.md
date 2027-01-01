# Residue-zero common tail: physical-port histogram obstruction

**Status:** exact integer arithmetic and paper implication, with a standalone finite counterexample checker below. **No all-time Lychrel existence proof, no Lean kernel verification.** This is not a WQO/SFT or DFA refinement implementation.

## Common orbit

Write T(n) = n + reverse10(n), with ordinary decimal reversal (including the usual dropping of leading zeroes in the reversal). Exact integer identities:

- T^15(19170) = T^7(4599000) = 1710757917.
- T^24(19170) = T^16(4599000) = 14740512159483.
- T^70(19170) = T^62(4599000) = 355378797875642324336568797884542.

The two proposed residue-zero seeds therefore have the same tail, not independent survival evidence.

## Two terminating twins

For a genuine width-L decimal word s, form the symmetric pair-sum array p_i = digit_i + digit_(L-1-i), with i=0 at the units end. Normalize using c_0=0, c_(i+1)=floor((p_i+c_i)/10), emitted digit (p_i+c_i)%10, and append c_L if it is 1. For each outer-to-inner paired position i < floor(L/2), let the decorated physical port be (high input digit, low input digit, c_i, c_(L-1-i)). These are actual input digits and incoming carries, not free tags. Outgoing carries are determined by them. The genuine odd center digit (if any), its two carry boundaries, the even meeting carry, and final overflow are retained exactly.

First witness: A=14740512159483 and B=14740151259483. They have the same multiset of decorated ports, first five exact decorated ports, even-center meeting carry 0, overflow 0, width 14, digit mass 54 and residue 0 mod 9. B hits the palindrome 44569404040496544 at exactly clock 8.

Stronger witness: A=355378797875642324336568797884542 and B=355377889757642324336756988784542. Their first five AND last four decorated ports are identical, and their entire decorated-port multisets are identical. Both have true center 2 with incoming and outgoing center carries 0, final overflow 0, width 33, digit mass 180 and residue 0 mod 9. B hits 13884785698379566766866766597389658748831 at exactly clock 19.

The second pair is an actual rearrangement of mirrored digit pairs, not merely an arbitrary alternative split of the pair sums. Their folded q words are
    A: 5,9,10,7,15,16,14,18,14,16,13,10,12,7,5,7 ; center 2
    B: 5,9,10,7,15,14,16,16,18,13,10,14,12,7,5,7 ; center 2
The permutations preserve every full decorated-port count, so they preserve arbitrary signed sums of these ports, source digit histograms, one-step normalized digit histograms, and all unweighted additive charges of the ports.

## Exact obstruction

Let S(n) depend only on the signature consisting of width, residue mod 9, the true center and its physical carry boundaries, overflow, the full decorated-port multiset, and the first five and last four decorated ports. Suppose S is an inductive safety predicate: S(n) implies nonpalindromicity and S(T(n)). If S holds at either proposed seed, induction forces S(A) at the common clock above. Since the signatures are identical, S(B) follows, and induction yields S at B's actual palindrome at clock 19, a contradiction. This does NOT exclude arbitrary longer caps, ordered prefix sums, adjacency or higher ordered correlations, position-weighted charges, or any other stronger state space. In particular it does not assert that either candidate itself terminates. It also subsumes a separate exact finite linear-cone obstruction for globally monotone additive port potentials at the common tail; the twin is stronger and much smaller.

## Reproduction (standard Python, no dependencies)

```python
from collections import Counter

def step(n):
    return n + int(str(n)[::-1])

def pal(n):
    return str(n) == str(n)[::-1]

def orbit(n, k):
    for _ in range(k):
        assert not pal(n)
        n = step(n)
    return n

def signature(n, head, tail):
    s = tuple(map(int, str(n)))
    L = len(s)
    m = L // 2
    p = [s[i] + s[L-1-i] for i in range(L)]
    c = [0]
    emitted = []
    for q in p:
        a = q + c[-1]
        emitted.append(a % 10)
        c.append(a // 10)
    if c[-1]:
        emitted.append(c[-1])
    assert int(''.join(map(str, emitted[::-1]))) == step(n)
    ports = tuple((s[i], s[L-1-i], c[i], c[L-1-i])
                  for i in range(m))
    center = s[m] if L % 2 else None
    return (L, n % 9, sum(s), center, c[m], c[L-m], c[-1],
            ports[:head], ports[-tail:] if tail else (),
            Counter(ports), Counter(s), Counter(emitted))

assert orbit(19170, 15) == orbit(4599000, 7) == 1710757917

for A, B, k, j, head, tail, hit, P in [
    (14740512159483, 14740151259483,
     24, 16, 5, 0, 8, 44569404040496544),
    (355378797875642324336568797884542,
     355377889757642324336756988784542,
     70, 62, 5, 4, 19, 13884785698379566766866766597389658748831),
]:
    assert orbit(19170, k) == orbit(4599000, j) == A
    assert not pal(A)
    assert signature(A, head, tail) == signature(B, head, tail)
    assert orbit(B, hit) == P and pal(P)
print("PASS: exact common tail and two physical-port twins")
```

## Next research implication

Do not count 19170 and 4599000 as independent survivors. In any proposed conserved-charge proof for their common orbit, retain enough **order information** to separate the two explicit terminating twins; no order-blind mass refinement of the stated signature can close. This is a rigorous obstruction to a restricted invariant class, not an existence result or a claim of all-time safety.
