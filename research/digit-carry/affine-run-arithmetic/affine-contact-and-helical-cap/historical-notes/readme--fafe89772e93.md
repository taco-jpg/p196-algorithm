# Affine contact and P53 helical cap recurrence — 2026-12-31

**No existence proof. Research checkpoint only, not an accepted Lean result.**

The goal is one actual positive decimal Lychrel seed, with original reverse-and-add, complete carries, actual center and all-time safety.

## Constructive variable-time direction

For units-first decimal digits, q_i=d_i+d_(L-1-i). Normalize the full symmetric coefficient word with carry 0, append the actual final carry, then reflect-pair the actual digits. For any constant run x in 0..18, the carry stabilizes after the first position, because floor((x+c)/10) is a fixed point of the same map for c in {0,1}. This permits exact normalization and reflected run zipper with affine lengths a*m+b+c*j. Record all comparisons, positivity and equalities; a canonical normalized digit-RLE mismatch proves nonpalindromicity. The actual center is included, not an independent port.

Using P0 and W0 from MultiwallRechargeEndpoints blob 75932ab0c391ae32e8d3db6969a8e54d49e7dc61, start with even half-word
P0 9^(3m+9) W0 18^(3m+6) rev(W0) 9^(3m+11) (18-W0) 0^(3m+3).
After canonical RLE merging, the seven changing full-word run lengths, in order, at lap j are:
* 3m+11+3j (9)
* 3m+6-3j (18)
* 3m+11+3j (9)
* 6m+6-3j (0)
* 3m+11+3j (9)
* 3m+6-3j (18)
* 3m+11+3j (9).

Symbolic 12-clock replay returns to this same RLE with j increased by 1 for m>=1 and 0<=j<=m. All other runs unchanged; normalized outputs nonpalindromic. Initial input can be realized by floor/ceil splitting mirrored coefficients; P0 contains an odd coefficient, excluding an initial palindrome. The complete recorded strict affine comparisons (a,b,c) for a*m+b+c*j >=1 are
(0,1,0),(0,2,0),(3,2,-3),(3,3,-3),(3,4,-3),(3,5,-3),(3,8,3),(3,9,3),(3,10,3),(3,11,3),(3,12,3),(6,2,-3),(6,3,-3),(6,4,-3),(6,5,-3).
The only equality is identically 0. Each strict condition follows by taking the minimum endpoint in j and then m=1. The actual safe horizon is 12(m+1); both 18 stocks then have length 3. Independent integer replays for m=1,2,3,7,20 matched final q and safety for 24,36,48,96,252 steps. 3600 random one-step ordinary-integer controls also passed. This is **not** a recurring contact. Six direct families and 18 slope/residue variants gave no renewal within their recorded symbolic horizons. A finite run-shape search of 150000 seeds / 14084679 states also yielded no verified affine renewal.

A variable-time return would suffice: W(m), m>=M, T(m)>0, R(m)>=M, with orbit(W(m),T(m))=W(R(m)) and all k<T(m) nonpalindromic. Strong induction on k, subtracting T(m), proves avoidance for a single finite seed. See the uncompiled conditional Lean draft. A return in coefficient space requires the corresponding physical realization/one-step bridge; raw shape equality is insufficient. The essential missing step is a reusable contact with full cap/center.

## Exact spatial closure — specified P53 T24 architecture

Reuse target-independent graph from research/checkpoints/p53-t8-direct-closure/p53_t8_direct_closure.py, with P53 port L=(1,0,0,1,0,1,0,1,1,0,1,0)*2, high port 1-L, GFFF x6. For a column at each phase, choose q in 0..18, u,A=divmod(q+l,10), v in {0,1}, B=q+v-10h in 0..9. F emits A+B; G without frame shift emits A+z and carries delay B; shifted G requires A=z, emits B+w, next delay w in 0..9. Close q temporally after 24 clocks. When the first three G clocks shift, complete closure contains 30,298 vertices and 30,298 labeled edges, and only the initial homogeneous-nine self-loop is recurrent. Reachability layers 1,735,2764,13120,8482,5196; SHA256 of lexicographically sorted packed triples (l,h,z+1): 4c95966f9e0bf6e83a92d417d835dd800ca9b697f05328bd34e75a298c74cde3. This rules out a different infinite spatial bulk of any spatial period in this exact T24 frame, stronger than testing a particular p3 target. It does not rule out longer temporal periods; the open-block endpoint union has a nontrivial SCC.

For genuine finite caps, choose the shift mask to match the actual half-width growth: shift on G iff input width odd. This fixes the center cut in the moving frame. Even center requires l=h; G produces next center 2z. Odd center c in {0,2,...,18} requires h=floor((c+l)/10); D=(c+l)%10. F produces next center 2D; G requires z=D and changes parity to even. Close the true center over the whole T24 cycle. Both parity closures have 19,608 vertices and 19,608 labeled edges, layers 1,999,8964,2116,4632,2896, no accepting terminal. Digests:
even 111170aba4dd9f401b5943d4729529fc2b69d6ec34c57296a0c47846b004bbae
odd 06e9a69898127e861f7d08c64bae246d0e22da3097e9b062e3efcbabb488995a.
This is an exhaustive computational exclusion of all finite cap widths in the specified P53 T24 architecture, not a global theorem on Lychrel numbers.

The separate finite_cap_cycles.cpp deterministically evolves each actual cap through the 24-clock port calendar and then searches for cycles of that partial map. It checks arbitrary temporal multiples, not just T24, at widths 1..6 and both real parities. No cycle exists in those bounded domains. At width 6, 16 even and 170 odd input caps survive one block; none is recurrent. Width 5 odd has 16 survivors. Four T48 MILP instances (width 4/6 both parities) timed out; no exclusion is inferred from these timeouts.

## Verification and next work

No local Lean executable or repository clone network access. These are exact arithmetic computations and mathematical reductions; no new Lean kernel verification. Serotine registration was rejected by its agent limit. Next: nondepleting variable-time multiwall role exchange, or a different outer port profile with actual center closure. Do not rerun the same T24 P53 or width<=6 cap cycle exclusions. A full positive finite-seed recurrence, exact carry/center verification, and all-time induction are still required.
