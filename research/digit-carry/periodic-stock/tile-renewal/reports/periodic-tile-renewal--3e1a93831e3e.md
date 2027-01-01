# Independent nonconstant periodic-tile renewal — 2027-01-01

STATUS: paper reduction, executed arithmetic and incomplete seam synthesis. No decimal Lychrel existence proof and no Lean verification. Original step, orbit, IsLychrel and DecimalLychrelExistence unchanged. Intake 97dc87d8557b0a128e58bd6d643e653e0575df0a; reviewed README, CURRENT_STATE, original Lean definitions and requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d. No accepted existence certificate found.

## Independent inflation of nonconstant internal tiles

Let q be the physical folded coefficients, outermost to center, with optional actual central digit c. Normalize the full least-significant-first raw column list q ++ [2c if present] ++ reverse(q), starting with carry zero, append actual overflow and fold. On F the output pair is (u_i,v_i), on G it is (u_i,v_(i-1)), with the genuine new leading digit 1.

For an internal p-periodic interval [a,b) of length >=4p, insert any number of complete tile copies at a+2p. Each directional carry map around one period is either constant (if some coefficient is not nine) or identity. Hence the cut has stabilized directional carries and the physical emitted pairs are repeated periodically there. The output is exactly the baseline pair list with the same number of copies of its p-symbol output pair tile inserted, with identical actual overflow, center and next-palindrome flag. The proof extends to several independent disjoint stocks by sequential insertion, and includes neutral-nine tiles.

After the step follow the maximal periodic interval containing the middle output tile. Its length L is at least 2p-1 since [a+p+1,b-p) has stable directional emissions. Normalize to length in [4p,5p-1] by adding/removing whole tiles, recording z=floor((L-4p)/p) (>=-3). Each actual reserve changes by z, exactly. All-time bounded-below partial sums of every z, no interval collisions/merges and literal false next-palindrome flags give a finite positive ordinary Lychrel seed by induction with sufficiently large initial reserves. A normalized recurrent state with nonnegative gain per independent stock suffices. This permits nonconstant stocks and different periods without fixed terminal extreme stock. It is conditional, not an instantiated proof.

## Intrinsically safe true-centered period-five body

For a nonconstant periodic q_i with q_i=q_(K-i), cyclic carry symmetry gives u_i=v_(K-i). The next tile q'_i=u_i+v_(i-g) has reflection axis K+g. Choose actual width N with N-1=K mod 2p, and when N is odd require q at the true central index even and take the real center digit q/2. A sufficiently long periodic suffix physically realizes the same center transition. Every edge with some u_i != v_(i-g) guarantees a nonpalindromic next integer regardless of the head, if a complete unaffected period remains.

Exact body product enumeration uses p=3,4,5, primitive tile, K mod 2p, positive first coefficient h and both possible unknown high input bits x, with g=floor((h+x)/10) and actual first output h%10+(g?1:(h+x)%10). It retains literal intrinsic safety. For p5: 939600 vertices, 1612690 edges, 36820 retained by source/sink pruning, 59120 retained edges (not SCC counts). A local 20-clock FG cycle has 10 genuine growth slots and exact true center. Its first ten rows, F at even t:

    7,10,10,7,2
    15,1,1,15,4
    10,7,2,7,10
    1,15,4,15,1
    2,7,10,10,7
    4,15,1,1,15
    10,10,7,2,7
    1,1,15,4,15
    7,2,7,10,10
    15,4,15,1,1

Start K=3, increment on G; repeat twice to return K mod10 and parity. Every body edge is intrinsically safe. The local guards used for arithmetic validation are independently selected, NOT a coherent exterior.

## Exact head restriction and joint T40 target

In eventual FG alternation the first coefficient before F must eventually alternate 8/17 or 9/18: before F a<=9, b=2a+x, b=9 cannot recur, and a'=2a+x-9 strictly decreases for a<=7. The 9/18 branch is impossible once the second coefficient exists: F needs second coefficient <=9; G makes it >=8, so the next FG makes it >=15, violating the F condition. The independently recovered strict-FG depth-three product (known restriction, not claimed new) has unique recurrent macro cycle (8,12,9),(8,13,5),(8,14,8),(8,16,16), with intermediate G rows (17,5,0),(17,6,11),(17,8,17),(17,13,14). High input at cut3 on F is forced 1,0,0,1 and arbitrary on G. This gives the new joint target lcm(8,20)=40 for the period-five centered body; a successful returning head at T40 gains two complete periods of physical stock, with no separate center cap.

Exact cut-history forward reachability, with temporal cyclic coefficient histories and spatial residue mod5, exhausted all head widths at T10/T20: 257/28673 states for head8, 33/1025 for head9. These are explained by the mandatory head3 period; no all-period exclusion. The T40 reverse search starts from five body cut traces, recognizes the forced prefix3 root directly for all four phases instead of enumerating 2^20 free G-cut bits. It reached 2000001 states after processing two cuts; capped, no matching seam. T40 and longer remain unresolved.

## Executed evidence

- 40000 independent baseline/inflated literal decimal comparisons (21129 G, 36355 odd inputs, 29809 multiple stocks, 90751 nonconstant tiles).
- 28200 sequential physical clocks (1175 complete 24-clock runs), 5005 negative and 12 positive stock updates, exact reserve arithmetic.
- 32624 primitive starts, 6227389 normalized clocks, zero exact recurrent signatures (finite heuristic, no universal bound).
- 222 independent finite integer embeddings of the centered cycles, all actual overflow, true center and next nonpalindrome checks passed.
- Lean/lake absent; no kernel verification or existence claim. No other agents stopped.

Complete executed Python/C++ sources, logs, and hashes accompany the independent checkpoint archive delivered to the user. Repository retains this report and reproducible compact arithmetic/prefix checks. Next target: factor the exact T40 cut relation into two-clock blocks using the coprime four-macro head and five-macro body periods, rather than enumerate exponentially many entire cut histories. A coherent physical seam or an exact nondepleting normalized return remains missing.
