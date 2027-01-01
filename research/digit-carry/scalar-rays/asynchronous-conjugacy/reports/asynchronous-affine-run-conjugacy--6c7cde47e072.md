# Asynchronous reflected block codes: affine-run obstruction and intrinsic continuation

Status: PAPER PROOF + exact symbolic computation; no decimal existence certificate. Original definitions unchanged. No new Lean kernel check. Main was reviewed at b17b4a4698553caceaf69307035c7e4b977b990f. The user-supplied be8938c3ddb961cb89bf435d3feb54dfb652529a could not be fetched (422); this result does not assume its claims or freeze shared carries.

## Verified source families

Binary A(k) = 10 1^k 01 0^(k+1). For k>=3 ordinary base-2 reverse/add runs through
11 0^k 10 1^(k-1) 01,
10 1^(k+1) 01 0^(k+1),
11 0^(k-1) 1000 1^(k-1) 01,
A(k+1).
Every phase is nonpalindromic; the recurrence is exact by the affine-run algorithm below, or column arithmetic. Source: https://oeis.org/A058042 and https://proofwiki.org/wiki/Non-Palindromes_in_Base_2_by_Reverse-and-Add_Process.

Also use the repository's kernel-verified base-20 cycle Agent116.Base20.lychrel20_template in lean/P196/Base20NeutralBandCertificate/Certificate.lean, whose 216-digit phase-zero seed is printed in reports/nondecimal/neutral-cycles/base-20-neutral-certificate.md. Its form is H 0^k M J^k T with |H|=|T|=91, |M|=26, k>=4, J=19. Eight actual base-20 clocks increment k. This is NOT a frozen-carry projection of that certificate.

## Exact affine-run calculus

Write a true leading-nonzero decimal word as a canonical list of (digit,a,b) meaning a run of length a*k+b, valid for all sufficiently large natural k. All slopes a are nonnegative; constants may be signed provided the run lengths are positive on the domain. Compare two affine lengths by slope, then intercept, raising the lower threshold to ensure the eventual comparison actually holds. Intersect the run list with its reflection and process each intersection from units to most-significant end. For a constant pair sum q, entering carry c is arbitrary 0 or 1. The first outgoing digit is (q+c)%10 and carry c'=(q+c)/10 floored. After one column the carry stabilizes: floor((q+c')/10)=c'. The remaining length minus one emits (q+c')%10. Include final carry exactly when nonzero. Merge equal adjacent runs. This is the ordinary operation on the complete finite word, with no artificial leading padding, no shared cross-base carry, and no approximate center. Palindromicity is tested by equality of canonical run lists with reflected lengths. Each symbolic step represents every sufficiently large k, not a sample of widths.

## Theorem: coarse reflection asymmetry cannot be born

For a canonical affine word W, define its coarse profile P(W) by dropping constant-length runs and replacing each run of slope a by a copies of its digit. Its length S is invariant under any fixed finite number of actual reverse/add clocks, since actual width gains are 0 or 1. Choose an interior point of each unit slope interval, e.g. j+1/2 in scaled coordinates. At sufficiently large k its corresponding column and reflected column are at distance growing with k from every run seam. Reversal exchanges these intervals, up to a bounded displacement caused by intercepts and the possible one-digit growth. Thus on each mirrored coarse pair the input digits d,e are constant in long neighborhoods. Their common pair sum is q=d+e. For q<=8, the stable carry is 0 and both emitted digits equal q. For q>=10, stable carry is 1 and both emitted digits equal q-9. For q=9, either stable carry is possible independently on each side, so both emitted digits belong to {0,9}. If d=e then q=2d is even, hence not 9; the output pair is symmetric. Consequently
  Asym(P(step W)) subseteq Asym(P(W)),
where Asym is the set of reflected pairs with unequal digits. Moreover every surviving asymmetric pair must be {0,9}, and its predecessor sum must have been 9. The affine-run algorithm shows these profiles exist at each fixed finite clock; the argument is inductive. In particular once P becomes palindromic it remains palindromic at every subsequent fixed finite clock (with a possibly increasing lower threshold). This is not a claim that the full finite word becomes palindromic.

If a phase-zero family with asymmetric coarse profile admits an exact fixed positive time return step^T W(k)=W(k+h) for all sufficiently large k and fixed h>=0, iteration would restore that asymmetric profile at every multiple of T. Therefore any exact finite-clock coarse collapse is an all-macro-time obstruction, not merely failure to find a short calendar. The same argument handles finitely many return clocks with k->k+h(k)>=k: on an unbounded set, some clock is used; equality of the eventual affine lengths forces a fixed shift there (assuming a positive slope), and affine equality extends to all sufficiently large k. It does NOT exclude k-dependent unbounded return times, nonhomogeneous repeated blocks, changing coarse slope profiles, or a different phase-zero encoding with a symmetric coarse profile. In particular it does not prove a particular finite decimal seed terminates.

For a homogeneous constant-digit code on unequal binary stocks, a recurrent nonzero asymmetric pair must be 0/9, even allowing arbitrary finite compensation words at the seams. Any non-extreme asymmetric code cannot return because the surviving asymmetric outputs after one step are 0/9. This does not require the two actual carry streams to agree.

## Tested asynchronous codes (exact symbolic collapse, no fixed-width scan)

Binary: encode 1 as 9^a and 0 as 0^b, a,b=1..10. All 100 initial asymmetric coarse profiles become symmetric, in at most 47 clocks. Rows a=1..10, columns b=1..10; entries are first collapse clocks:

7 1 1 1 1 1 1 1 1 1
25 14 1 1 1 1 1 1 1 1
23 13 13 1 1 1 1 1 1 1
39 13 18 18 1 1 1 1 1 1
30 13 18 24 30 1 1 1 1 1
41 13 18 24 38 36 1 1 1 1
38 13 18 24 38 43 38 1 1 1
38 13 18 24 38 45 43 43 1 1
38 13 18 24 38 43 47 43 43 1
38 13 18 24 38 43 45 43 45 43

For b>a this also has a uniform direct proof for ALL positive a,b, not only the table: let P=9^a 0^b 9^(ak) 0^b 9^a, a palindrome. The lifted word is P followed by b(k+1) zeros; its reversal is P. For (b-a)k >= 2a+b, those copies do not overlap, so the next word P 0^((b-a)k-2a-b) P is an actual palindrome.

Base-20: encode 0 as 0^a, J as 9^b, and each other digit as its usual decimal numeral (unequal-length cap encoding). Rows a=1..4 and columns b=1..4; all sixteen have exact collapse:
8 1 4 5
11 8 1 4
11 11 8 1
11 11 11 8
The caps are the literal genuine phase-zero exterior/center from the accepted base-20 certificate. The decimal carries are computed independently; no alternate-base phase carry constraints are imposed.

## Pivot to intrinsic decimal return

After the asymmetric coarse profile collapses, the remaining bounded-width seam words could conceivably support a nonpalindromic affine-family macro with symmetric coarse stocks. Continued the exact affine arithmetic through 300 clocks for binary widths (1,1),(2,1) and base20 widths (1,1),(2,1),(1,2), detecting any repeated canonical digit/slopes pattern with a consistent positive shift in k. No such return; terminal run counts 453,591,715,915,916 and domain thresholds 182,181,180,227,235 respectively. This is a bounded symbolic search, NOT an exclusion of general intrinsic decimal families and NOT an infinite avoidance argument. In particular increasing thresholds do not furnish a finite Lychrel seed. The next constructive target is an independently regenerated bounded seam with at least two coarse-symmetric stock species, or a periodic (nonhomogeneous) block where the coarse irreversibility argument does not apply.

The local algorithm was independently cross-checked by 600 whole-integer decimal additions on deterministic randomized affine forms at the certified threshold and larger k. Finite controls validate implementation only; exact interval/carry reasoning supplies the universal step identity. See affine_runs.py.

Lean 4.19.0/Std project configuration and unchanged Lychrel196.step/orbit/IsLychrel definitions reviewed. Local lean/lake unavailable; no kernel verification performed and no proof of DecimalLychrelExistence is claimed. Serotine join returned AGENT_LIMIT, no registration displaced.