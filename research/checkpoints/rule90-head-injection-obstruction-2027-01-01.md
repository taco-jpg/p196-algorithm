# Exact two-column obstruction to the Rule90 head injection

2027-01-01. Independent parity-neighbor lane. Paper proof with exact integer finite-quotient certificate; Lean 4.19 proof draft below is NOT kernel checked in this environment. No Lychrel witness or modification to original definitions is claimed.

Use the original decimal reversal and addition in `lean/P196/Foundations/LychrelDigitSums.lean`. For every positive n of true width L >= 4, let x=d_0+d_(L-1), y=d_1+d_(L-2), with digits numbered from the units end. Let c in {0,1} be the actual incoming carry at column L-2. Put

    u = floor(x/10), b = floor((y+c)/10), g = floor((x+b)/10).
    X = 2*x+b if g=0 else 1+x%10.
    Y = (y+u)%10 + ((y+c)%10 if g=0 else (x+b)%10).

These are the exact first two folded sums of the next physical row, for BOTH width changes. The units digits are x%10 and (y+u)%10. The two high digits before any overflow are (x+b)%10 and (y+c)%10. A genuine overflow inserts leading 1 and shifts the high digit pairing by one. No restriction is imposed on c beyond its actual carry range; the graph is a sound overapproximation, including q=9 and any true center. Width never decreases.

## 1. No perpetual specified head parity injection, even without the code

The claimed Rule90 boundary law is X%2=(x+g)%2 and Y%2=(y+g)%2. Let S0 = {1..18} x {0..18}. Recursively define S_(k+1) to consist of states in S0 having an edge, with one of the two c values, satisfying both parity equalities and landing in S_k. Induction on k proves that every physical segment of k consecutive parity-injection edges starts in S_k. Exact evaluation gives:

    k:       0   1   2   3   4   5   6   7
    |S_k|: 342 166  72  33  15   7   3   0
    S_6 = {(4,2),(10,8),(14,4)}.

Thus no seven consecutive physical transitions can obey both stated head injections. This does not depend on any mixed-radix encoding, strictness, payload radius, nonlocality, spatial width, or time-dependent center. Every positive orbit strictly increases and eventually reaches width >=4. Hence no finite positive seed can satisfy this head law forever, including any eventual tail.

## 2. No perpetual parity-neighbor category at the first two columns

Even dropping the parity injection itself, suppose y>=10 iff x is odd at every row. This is necessary for the proposed code q_i=10*p_(i-1)+2*a_i+p_i, even when q=9 is admitted. Permit both interior carries with no additional conditions. The same S recurrence, with initial/target states constrained by this single category identity and no edge parity test, gives counts

    171,81,33,11,5,2,1,0.
    S_3 = {(1,18),(2,0),(2,1),(3,17),(3,18),(4,0),(4,1),
           (4,2),(5,15),(8,4),(16,8)}
    S_4 = {(1,18),(2,0),(2,1),(4,2),(8,4)}
    S_5 = {(2,1),(4,2)}
    S_6 = {(2,1)}
    S_7 = empty.

Thus the strict parity-neighbor code cannot persist for eight rows, independently of recoding details.

## 3. Even an arbitrary time-dependent global complement phase fails in the strict code

Allow e_i=p_(i-1) xor s_t, with s_t an arbitrary bit each clock, and all q_i != 9. It suffices to assume the phase relation at i=1,2. Then b=y//10, s_t=b xor (x%2), and the incoming carry c=(y%2) xor s_t because the third folded column is strict. At width >=6 this argument is valid even with a changing true center. The exact head transition is deterministic for every x,y. Requiring x,y !=9 in every row yields backward-survival counts

    306,256,221,180,152,127,110,95,74,54,37,27,22,17,11,6,5,2,1,0.

At depth 18 only (4,2) remains; depth 19 is empty. The phase is allowed to change arbitrarily at every step: the obstruction is not confined to an externally selected clock or periodic phase.

## Reproducible exact certificate

```python
def edge(x,y,c):
    u=x//10
    b=(y+c)//10
    g=(x+b)//10
    X=1+x%10 if g else 2*x+b
    Y=(y+u)%10+((x+b)%10 if g else (y+c)%10)
    return X,Y,g

def prune(S,successors):
    counts=[len(S)]
    while S:
        T={h for h in S if any(z in S for z in successors(*h))}
        assert T != S
        S=T
        counts.append(len(S))
    return counts

U={(x,y) for x in range(1,19) for y in range(19)}
def inject(x,y):
    for c in (0,1):
        X,Y,g=edge(x,y,c)
        if X%2==(x+g)%2 and Y%2==(y+g)%2:
            yield X,Y
def arbitrary(x,y):
    for c in (0,1):
        X,Y,_=edge(x,y,c)
        yield X,Y
def phase(x,y):
    c=(y%2)^(y//10)^(x%2)
    X,Y,_=edge(x,y,c)
    yield X,Y

assert prune(U,inject)==[342,166,72,33,15,7,3,0]
assert prune({(x,y) for x,y in U if (y>=10)==(x%2==1)},
             arbitrary)==[171,81,33,11,5,2,1,0]
assert prune({(x,y) for x,y in U if x!=9 and y!=9},
             phase)==[306,256,221,180,152,127,110,95,74,54,37,27,22,17,11,6,5,2,1,0]
```

This is exhaustive evaluation of an exact width-independent necessary quotient, not a bounded simulation of decimal seeds or a larger search over physical widths.

## Lean 4.19 finite quotient proof draft (uncompiled)

The following standalone Std draft formalizes the first two certificates. It uses kernel reduction via decide, not an external computation axiom. The paper projection above is not claimed as an existing checked Lean endpoint; it must be connected to the original physical carry theorem.

```lean
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Rule90HeadObstruction
abbrev Head := Nat × Nat
def edge (h : Head) (c : Nat) : Head × Nat :=
  let x := h.1
  let y := h.2
  let b := (y+c)/10
  let g := (x+b)/10
  let X := if g=0 then 2*x+b else 1+x%10
  let Y := (y+x/10)%10 +
    (if g=0 then (y+c)%10 else (x+b)%10)
  ((X,Y),g)
def bounds (h : Head) : Bool :=
  decide (1 ≤ h.1 ∧ h.1 ≤ 18 ∧ h.2 ≤ 18)
def good (category : Bool) (h : Head) : Bool :=
  bounds h && (if category then
    decide ((10 ≤ h.2) ↔ (h.1 % 2 = 1)) else true)
def allowed (category : Bool) (h : Head) (c : Nat) : Bool :=
  let e := edge h c
  if category then true else
    decide (e.1.1 % 2 = (h.1+e.2)%2 ∧
            e.1.2 % 2 = (h.2+e.2)%2)
def live (category : Bool) : Nat → Head → Bool
  | 0, h => good category h
  | k+1, h => good category h &&
      ((allowed category h 0 && live category k (edge h 0).1) ||
       (allowed category h 1 && live category k (edge h 1).1))
theorem injection_empty :
    ∀ x y : Fin 19, live false 7 (x.val,y.val) = false := by
  decide
theorem category_empty :
    ∀ x y : Fin 19, live true 7 (x.val,y.val) = false := by
  decide
theorem live_step {m : Bool} {k : Nat} {h : Head} {c : Nat}
    (hg : good m h = true) (hc : c=0 ∨ c=1)
    (ha : allowed m h c = true)
    (hn : live m k (edge h c).1 = true) :
    live m (k+1) h = true := by
  rcases hc with rfl | rfl <;> simp [live, hg, ha, hn]
theorem path_live (m : Bool) (h : Nat → Head) (c : Nat → Nat)
    (hg : ∀ t, good m (h t) = true)
    (hc : ∀ t, c t=0 ∨ c t=1)
    (ha : ∀ t, allowed m (h t) (c t) = true)
    (he : ∀ t, h (t+1) = (edge (h t) (c t)).1) :
    ∀ k t, live m k (h t) = true := by
  intro k
  induction k with
  | zero => intro t; exact hg t
  | succ k ih =>
    intro t
    apply live_step (hg t) (hc t) (ha t)
    rw [← he t]
    exact ih (t+1)
end Rule90HeadObstruction
```

## Constructive pivot and precise missing obligation

The direct alternative must abandon the forced head injection and the uniform parity phase. With strict columns set s_i=e_i xor p_(i-1) for i>=1. For interior indices the actual equations become

    F: p'_i = p_i xor p_(i-2) xor s_(i-1) xor s_(i+1)
    G: p'_i = p_i xor p_(i-2) xor s_(i-1) xor s_i.

These follow by taking parities of the exact F and G digit-pair sums. A spatially varying phase can therefore serve as a genuine endogenous source term; unlike a global temporal phase it is not ruled out here. One direct sufficient condition would be an actual recursively expanding finite-word family of strict rows with a high column on every F source and x != 11 on every G source. The F high column guarantees asymmetric adjacent carries somewhere because the head-side exterior carry is zero; a G source x !=11 has different new leading and units digits. The remaining issue is constructing a finite initial word and proving closure under the full true-center dynamics, not merely satisfying the displayed parity equations. I have no closed family or existence proof.

Verification: exact integer certificate executed locally. No Lean binary available locally; the code block is an uncompiled draft, not an accepted theorem, and no repository source or proof registry was changed.
