# Physical-port weighted separator: exact obstruction and contracting-rank pivot

Status: NOT an existence proof. Original integer reverse-and-add, no altered semantics. No Lean kernel verification is claimed.

## Exact result

Let F(n)=n+rev10(n), d_i the digits indexed from the units end, L the true decimal width, k_0=0 and k_{i+1}=floor((d_i+d_{L-1-i}+k_i)/10). Put g=k_L, a_i=4(d_i+d_{L-1-i})+2k_i+k_{L-1-i} for i<floor(L/2), and c=None for even L, or 2d_floor(L/2) for odd L. The feature vector Phi counts each (g,a_i) and adds one unit of (g,c). H is the set of (a_0,a_1,c) appearing in the first 3000 exact rows of seed 1024021026015359298303903854509531119429; this representation yields 1436 categories. H is not claimed to equal the native agent's reported 622-state domain or to be inductive.

The exact certificate has 158 genuine transitions x -> F(x) with both endpoint categories in H, and 16 integers b with category in H and F(b) palindromic. Every integer input has residue zero modulo 9 and width >=40. Nonnegative rational alpha_i,beta_j satisfy

Phi(seed) + sum_i alpha_i(Phi(F(x_i))-Phi(x_i)) - sum_j beta_j Phi(b_j)=0.

Consequently no real vector w can have w.Phi(seed)>0 while satisfying w.Phi(F(x))>=w.Phi(x) for all such transitions and w.Phi(b)<=0 for all such Bad rows. This applies even if the candidate domain is restricted by exterior/center categories, provided it contains H and includes every genuine width>=40 residue-zero row with those categories. This does NOT exclude head-dependent weights, ordered weights, nonlinear separators, or ranks monotone only on some stricter domain.

Reproduce with:
    python research/physical_port_rank_obstruction.py certificate.json
Verify using only stdlib:
    python research/physical_port_rank_obstruction.py certificate.json --verify

Fixed support has 174 terms. Reconstruction solves the integer linear system over Q without numerical LP, then independently verifies the exact rational identity using direct original integer reversal and direct decimal carries. Independently regenerated certificate SHA-256:
ba468685ba44b5ed873afd7d3b64c23786495edbc7384e632b70b01d396caaeb

## Contracting-rank pivot

For a real rank R, it suffices to prove R(seed)>0, R(Bad)<=0, and R(F(n))>=lambda_g R(n), with lambda_g>0, on an inductive physical domain. Monotonic increase is unnecessary.

Necessary all-width cycle inequality: use the joint exact physical transducer for source and output rows. If a recurrent interior cut is on a genuine accepted source-output path after its two head columns, then any closed walk through the cut can be inserted 9t times. The original source head and true terminal are unchanged, and the source digit sum changes by a multiple of nine. Both physical carry paths close exactly; a newborn output pair, if applicable, stays at the actual center. Thus the new source is a genuine positive residue-zero integer with the same exterior categories and width at least the original width. For a rank independent of the running residue, the difference R(F(n))-lambda_g R(n) changes by 9t times the cycle weight. A negative cycle contradicts any all-width contraction inequality. The same argument applies to cycles in the same strongly connected component via fixed connecting paths.

Preliminary floating-point LP tests: sample constraints together with cycle-potential inequalities on four observed recurrent mode SCCs (23970 internal edges) allow lambda_0=lambda_1=1/2, 1/4, and 1/10. The sample plus cycle test rejects (1/2,1) numerically. A stronger unrestricted boundary-potential model with minimum-width correction is infeasible numerically for several tested factors, even when weights distinguish the previous high digit. These tests are not exact infeasibility certificates for the original residue-zero head-restricted model, and do not prove closure. The prefix-residue and head-specific attempts were unresolved.

Next precise mathematical target: choose positive lambda_g and context-sensitive rank, constrain every actual residue-zero terminal path (not merely recurrent cycles), then verify a rational cut-potential certificate including the true center and the head-domain closure or an explicit treatment of exits. No finite survival or solver feasibility constitutes existence.
