# Noncanonical FG rank skip with an arbitrary pumped signed-skew source

This exact algebraic and finite physical-walk result proves an all-parameter **noncanonical** disjoint-factor recovery from a first-overlap numeral after the two actual clocks F,G. It is not a closed recurrence or a Lychrel existence proof.

## Source families

Let k≥0 and j∈{0,1}, p=13+22j+44k, Q=10^p. Form the high half of a signed antisymmetric p-digit coefficient vector δ by concatenating

```
prefix [5,4,6]
loop   [2,8,-9,0,9,1,7,3,5,5,3,7,1,9,0,-9,8,2,6,4,4,6] repeated k times
suffix0 [2,8,-9]
suffix1 [2,8,-9,0,9,1,7,3,5,5,3,7,1,9]
```

Use suffix j, central coefficient0, and the negative reverse of the high half. Let E be the signed positional numeric value. Choose D of width p by taking digit max(0,δ_i) at each high-half position, central0, and corresponding reflected digit max(0,−δ_i). Then D−rev_p(D)=E exactly, D>0, E>0 (highest signed coefficient5 dominates all lower signed terms), and E units5.

The actual starting numeral is n=(D+1)(Q−1). Its true width is2p; the two complementary p-digit blocks D and Q−1−D are disjoint. In particular its actual unpadded reversal is (Q−1)(Q−rev_p(D)), so its exact first step, a genuine G, is

N=(Q+E+1)(Q−1)=1 | (E−1)_p | (Q−1−E)_p.

The next two actual clocks are F,G, and the resulting even raw folded row is

```
q=[2,1,10] · 9^(p−5) · [8,17,16], center none.
```

The companion JS contains the small full signed-normalization and physical-walk certificate proving this for *all* parameters. It is not merely a sample check.

## Exact physical pump

A port (l,h,L,H,d) at cut i comprises low/high source carries for the first flat clock, low/high carries for the following growth clock on its intermediate row, and previous emitted high digit d for that growth. From source q, the next port (l′,h′,L′,H′,d′) is constrained by

```
l′=[q+l≥10], h=[q+h′≥10]
r=2q+l+h′−10(l′+h)
L′=[r+L≥10], H=[r+H′≥10]
output y=d+r+L−10L′, d′=r+H′−10H.
```

At the real outer head the input port is (0,0,0,1,1); the initial raw5 produces output2 and reaches (0,1,1,0,1). Thus the first flag is truly F and second truly G. At the real inner cut the port is (0,0,1,1,9): source doubled center8 has first flat center16, then second growth center digit7, paired with previous high9 to emit final16. No imagined boundary is used.

For the signed δ normalization, scan outer digit pairs inward, carrying signed borrows h_b,l_b∈{0,−1}. A signed coefficient x (left), −x (right) generates digits

```
e_left=x+h_b′−10 h_b,
e_right=−x+l_b−10 l_b′,
```

both required in0..9. Outer x=5 gives e_left=e_right=5 with initial outer borrow0, inner high0 and low−1. Keep pending left digit a. At the next pair the first-overlap raw ordinary value consumed from the *left* is q=9+a−e_right, and from the right is18−q: indeed E units5 means only units change on subtracting1, and interior raw q_i=9+e_(i−1)−e_(p−1−i). Advance two physical ports simultaneously (left forward, right backward) with target outputs (1,17) at first interior pair, (10,8) at second, and (9,9) thereafter.

The table in the JS verifies every finite transition using these equations, including the exact full carry and signed borrow boundary states. It has prefix ending at a cut with both ports (1,0,0,1,1), high borrow0, low borrow−1, pending digit6. The 22-coefficient loop returns to this **identical full state**, so arbitrary repetitions are valid. Suffix0 reaches both ports (0,1,1,0,8), equal borrows0, pending1; suffix1 reaches both ports (1,0,0,1,1), equal borrows−1, pending8. The central signed coefficient0 gives middle E digit0 or9 respectively and the last two intermediate raw ordinary values (10,8) or (8,10); their two physical steps meet exactly, both output9. This proves the full true physical walk for p=13+22j+44k, not just an unanchored interior period.

## Nonpalindromicity and exact noncanonical return

The starting n is not palindromic: this would force D+rev_p(D)=Q−1, whose low-to-high digit normalization requires every mirrored raw sum to be9, contradicted by D's outer pair of sum5. N itself begins1 and ends4; after F its ordinary raw head is11 (odd), and after FG its second raw cell is1 (odd), so all are nonpalindromic.

The output row is anti-palindromic over all p+1 ordinary pairs. Put R=10Q, P=10^(p−2). Its original next value is the unnormalized symmetric positional sum: the all-nine baseline contributes (R−1)(R+1); the antisymmetric signed deviations from nine contribute (R−1)E_new with

```
E_new=−7·10^p−8·10^(p−1)+10^(p−2)−100+80+7
     =−779 P−13.
```

Hence the next actual integer is exactly

```
U=(R−1)(221 P−12).
```

This is a disjoint minus factor at the new rank p+1, with cap D_new=221P−13≡1 mod9, so safe (a palindrome disjoint cap would imply D_new+rev(D_new)=R−1, impossible mod9). It is a different cap from the standard 11·10^(p−1) canonical reset.

## Next overlap (exact, not a recursive return)

The disjoint cap recurrence takes three original clocks to its next first overlap:

```
D_new=221P−13 → 431P+965 → 862P+831 → 1724P+563.
```

These follow from padded literal decimal reversals 790P−978, 569P+134, 138P+268, respectively; P≥10^11. R=1000P. Thus the next positive overlap skew is 724P+563, LSD3, **not** the LSD5 branch just proved. No recursive closure follows from this contact; further true variable contact/recharge is essential.

## Replay

The companion JS checks every edge of the small full-state pump and both true terminal completions, then confirms literal big-integer arithmetic for both phases and k=0…12, including the next cap overlap. The finite path plus identical full-state loop is the all-parameter proof; the literal tests are independent diagnostics. No Lean claim.
