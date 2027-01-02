# Correction audit, exact local inverse, and physical Frobenius lifts

2027-01-01, rooted moving-residue lane, researcher 1127. **PAPER DERIVATIONS + EXECUTED EXACT INTEGER AND FINITE LOCAL RELATION CHECKS. NOT LEAN-KERNEL-VERIFIED. NO DECIMAL LYCHREL EXISTENCE CERTIFICATE.** No scheduled task created or modified. The preceding `README.md` remains independently scoped. The new reproducible source is `audit-physical-lifts.js`, commit 713ccfe3164ee458c7eb289ec63afda554466011. Run `node audit-physical-lifts.js`. Original decimal definitions read from `lean/P196/Core/ReverseAdd.lean`, blob 905926313b717f613d59096b9fe94b30d32d7ff7, Lean toolchain 4.19.0. Local Lean and lake unavailable. No change to original dynamics or definitions, no proof placeholders or nonstandard axioms.

## 1. Audit against corrected native packet

Read commit c8e51339a145c18edb691d4c3f1d17f14403dcc2. For one actual flat row of width L, folded matched outgoing carry e_i means c_(i+1)=c_(L-i)=e_i. Thus its full symmetric raw successor is

    q'_i=2q_i+e_(i-1)+e_(i+1)-20e_i,

with exterior zero bits. Telescoping h flats with the chronological bit aggregate E gives

    q_target_i=2^h q_source_i+E_(i-1)+E_(i+1)-20E_i,
    E_(i+1) = r_i+9e'_i-E_(i-1)+20E_i (mod 2^h).

The omitted term is real. An independent genuine safe strict-matched GFFF example is

    948001 -> 1048850 -> 1637251 -> 3164612 -> 5329225.

The post-G raw row is [1,5,12,16,12,5,1]; the next raw rows are [2,11,5,14,5,11,2], [5,2,12,8,12,2,5], [10,5,4,18,4,5,10]. All three flat carry layers are matched and all outputs nonpalindromic. E=[0,2,5,6,5,2,0]. At i=2 modulo8, the old right side is 2 while the corrected and actual next aggregate is 6.

For the generalized G F^h ledger H_j=M c_j+C_j from README §1, M=2^h, substituting matched growth c_i=c_(L-i) and matched flat C_i=E_(i-1), C_(L-i)=E_i gives exactly

    r_i=M[(s_i-9c_(i+1))+(s_(i-1)-9c_i)]
          +E_(i-1)+E_(i+1)-20E_i.

Thus the earlier A/B aggregate, CRT inverse, both exact centers, discrete flux, and independent pure-prefix obstruction retain the central -20E term and survive the correction. The old strict h>=3 selector counts are NOT reused. The new proof below also avoids the incorrect n+rev(n)<=2n bound: at each true flat the positive raw head doubles or doubles plus one, so after any G at most four consecutive flats are possible. The corrected 2G-T<=3 bound is unchanged and not needed for these exclusions.

## 2. Genuine growth fibers have fixed residues, even with Opp

Let the source full raw word s have actual width K, with ordinary carries c_0=0,c_K=1. At each source column i put a_i=c_(i+1), b_i=c_(K-i), and define

    u_i=s_i-10a_i+b_i,    v_i=s_i+a_i-10b_i.

If s_i!=9 the two outgoing bits are equal. If they differ then s_i=9, giving (u_i,v_i)=(-1,10) or (10,-1). Otherwise u_i=v_i=s_i-9a_i in [0,9]. Therefore v_i=tau(u_i), where tau fixes 0..9 and swaps -1 and 10. The actual width-K+1 target raw row is

    r_i=v_(i-1)+u_i,   v_-1=0,   r_K=v_(K-1).

The high digit appended by G is 1, included in r_0 and r_K, not omitted. For a given target r, u_i is determined recursively by u_i=r_i-v_(i-1), and v_i by tau. Thus **every genuine growth source raw row with the same growth target raw row has the same coefficient residues even modulo 9**, since matched s_i=u_i+9a_i, and either exceptional u fixes s_i=9. In particular changing physical same-next growth representatives cannot repair the mod3 Pascal rank.

The complete fiber of any such u is explicit: for u=0..9 choose s=u or u+9 with equal outgoing bits, within the digit bounds. For u=-1 or10 choose the unique opposed pair with s=9. A q=9 column must transmit its actual incoming bits; the local digit interval checks below enforce this and true center parity. For ordinary strict symbols 1..8, both representatives have the same residue. This is a physical inverse classification, not an independent choice of a new integer at each clock.

## 3. Local actual inverse of flat and growth, all carry categories

Use inward cut ports a=c_i,b=c_(L-i), next a',b' for a flat of width L. Given target ordinary folded sum r_i,

    b'=(r_i-a) mod2,
    s_i=(r_i-a-b'+10(a'+b))/2.

Choose a' in {0,1}; require 0<=s_i<=18 and both actual output digits

    l=s_i+a-10a',   d=s_i+b'-10b

in [0,9]. These exact intervals force ordinary carries (no q=9 convention is imposed). If both a' choices are possible, set t=(r_i-a-b')/2+5b. The common inequalities are 5<=t+a<=9 and 0<=t+b'-10b<=4. If b=0 they force t=4,a=1,b'=0; if b=1 they force t=9,a=0,b'=1. Conversely both choices work in those cases. Hence **flat inverse branching is possible only at r_i=9 with opposite cut ports**, with the exact transitions below, listing (new ports, source coefficient):

    00 -> 01,4
    01 -> 01,9 or 11,14
    11 -> 10,14
    10 -> 10,9 or 00,4

This supplies variable-length neutral-9 inverse stocks rather than a fixed matched palette.

For a growth inverse process the raw r_i after inverse flats, previous source sum p=s_(i-1), current growth cut a=c_i,b=c_(K+1-i). Compute w=r_i-p-a+10b. At w=-1 use (a',b',s)=(1,0,9); at w=10 use (0,1,9); at 0<=w<=9 allow (e,e,w+9e). Require s in [0,18] and actual paired output digits

    l=s+a-10a',    d=p+b'-10b

in [0,9]. At the first cut p=a=b=0, require b'=1 and s>0. This is equivalent to the deterministic signature in §2.

Compose the h flat inverse transitions in reverse chronological order and then the G inverse transition at each ordinary target pair. State consists of two bits per flat, the growth two bits and previous source sum, and one accumulated nonpalindrome flag per clock (set when the corresponding l!=d). The exact closures are:
* Even target 2m, odd source 2m-1: every flat cut closes with its two bits equal; growth a=b; last reconstructed source coefficient is even and is the true singleton. Reflect without duplicating it.
* Odd target 2m+1, even source 2m: reverse every flat at the actual target singleton by s=r/2-a+10b, requiring even s in [0,18]. The preceding growth singleton is exactly 2(p+a-10b), with this actual digit in [0,9]. Reflect the source half with duplication.

The source head is positive, the leading actual digit exists, and all carry bits are pinned by the physical digit equations and true outer terminal. Local output digits in [0,9] are equivalent to the actual ordinary carry equation. Thus accepted local paths reconstruct the literal original macro, and every actual macro is accepted; a nonpalindrome flag at each clock proves safety of every output. One can choose an asymmetric initial digit split if possible, otherwise use the first safe successor. The code verifies actual inverse traces against independent BigInt literal reverse-add, including arbitrary Opp carries.

## 4. Fixed-degree Pascal rank: new mandatory adaptive epochs

Keep the exact rank scheme S_m=(1+X)^m P_m over F3 with declared quotient degree d and true width m+d+1. The flux condition is J_m=(1+X)^(m+1)Q_m. Consider m=2N-1, N=3^k>d. If the entire growth and ONE flat are matched, then D_(i+1)=E_i-E_(i+1), where E is the binary flat carry tape, E_0=E_(L-1)=0. Therefore

    J=(X-1)E/X.

Since X-1 and X+1 are coprime in F3, E is divisible by (1+X)^(2N). Its degree is at most 2N+d, so E=(1+2X^N+X^(2N))B with degree B<=d<N. The three coefficient blocks are disjoint. A nonzero B coefficient gives either 2 in its first block or 2 in the middle block; both contradict binary E. Thus E=0, the flat is carry-free and its output is a palindrome.

This excludes a genuine safe entirely matched GF macro at every such rank-preserving epoch, for ALL fixed d. It is a structural obstruction, not a width search. If an entire orbit forbids Opp, a complete G-only macro cannot connect to another matched G: a matched G starts at head x>=10 and its next head is <=9; head9 can grow only with opposite outgoing outer carries. Hence an all-time no-Opp rank scheme must use at least two flats at these special epochs. With Opp allowed, h=0 or1 is not generally excluded by this result.

A separate exact centered-stock obstruction: if an even target ends at two ordinary folded coefficients 9, and the last three source growth coefficients have alternating nonzero mod3 residues (including the actual odd singleton), no G F^h with 1<=h<=4 can realize this. At every source column with nonzero residue, the growth port bits match. Allow every possible incoming flat bit pair and every such previous source coefficient. The exact §3 transition for r=9, constrained to the negative previous residue, followed by the actual even-target closure, gives these backward cut-set sizes for 0,1,2 preceding 9 columns:

    h1: 12,0,0
    h2: 24,0,0
    h3: 48,8,0
    h4: 96,16,0

This exhaustive relation concerns TWO terminal columns with arbitrary incoming ports, not a cap/width grid. It excludes neutral9 centered stock at single-Frobenius crossings with nonzero alternating residue in the bulk, but not other zero-mod3 center stocks.

## 5. Physical single-Frobenius lift, arbitrary powers N=3^k

Here is an actual lift, not merely polynomial compatibility. Fix d=2, m=N-1, N>=3 a power of3. Source width N+2 is odd. Choose a symmetric growth shadow w whose left half starts [6,5,1], then alternates B-1,1 for B in {3,6}, to the true singleton. Realize its raw coefficients by q_0=15, other ordinary q=w, singleton q=w+9*(w mod2), with mirrored pairs. The actual strict matched G output has raw p, with cap [6,11,6] on both ends and constant B in between. Its actual flat e has 1 only at the second ordinary pair from each end. The macro GF is genuine and safe: G source head15 makes different outer output digits 5 and1, and the flat has actual carries. Target raw head13, so the next actual clock is G. The true even target center needs no padding.

Writing polynomials over F3:

    (1+X) S = (1+X^N)(2X),
    R = (1+X^N)(1+2X+X^2).

Thus source rank is N-1 and target rank is N+2. The exact full-width lift exists for every N>=3 above, with both choices of B, independent of any finite simulation.

**Failed recursive physical lift:** at target growth shadow w, allow every matched raw representative (head15 required). To have a previous source at rank N-2 with the SAME fixed d=2, its first coefficients must equal the expansion of P/(1+X)^2, with P=(a,b,a), a,b in F3, because (1+X)^N=1+X^N. The complete actual inverse relation in §3, h=0..4, has no path past the first five ordinary columns for either B, for every N>=9 (these columns precede the shifted polynomial cap). This is an all-width prefix exclusion of the proposed predecessor, not an increasing-width scan. It already allows every same-growth representative. The positive one-step family is preserved; it does not yield a bounded-root genealogy.

## 6. Physical double-Frobenius lift using complementary flat stacks

Fix d=6, N=3^k>=9, m=2N-1. Source width 2N+6 is even, target width 2N+7 is odd. Design the desired actual growth-output raw row p by reflecting the following half around its genuine singleton:

    [3,8,13,17,10,8,15] 15^(N-7) [15,10,5,4].

Solve w_i=p_i-w_(i-1), w_-1=0, through the ordinary half. The first seven w values are [3,5,8,9,1,7,8]; thereafter they alternate 7,8 until index N-1. At indices N,N+1,N+2 the values are 7,3,2. The terminal p_(N+3)=4=2*w_(N+2), exactly the true growth singleton. All w in [1,9]. Choose symmetric source raw pairs q_0=12, q_i=w_i for w_i<9, and q_i=18 for w_i=9. Their actual growth carries are strict matched and the original G produces p exactly.

The actual first flat starts at head3 and gives head6; the second is also flat and gives head13, ready for the next G. Both flat rows have nonzero actual carries and neither is palindromic. The growth head12 gives units2 versus leading1, so G is safe. The actual first-flat raw left cap is [6,17,7,16,1,18,11]; central half [12,1,11,8]. The complete two-bit matched flat aggregate E has left cap [0,1,2,3,2,1,3] and middle cap [3,2,1,0,1,2,3], with bulk E=3. These follow by substitution into the matched carry equation, using only genuine strict q!=9 at both flat layers; all central equations use the actual singleton.

The p residue cap P=[0,2,1,2,1,2,0] and E residue cap U=[0,1,2,0,2,1,0] are symmetric. The middle caps are their negatives and the right caps repeat the left. Therefore over F3,

    p=(1+X^N)^2 P,
    E=(1+X^N)^2 U,
    (1+X)S=p,
    R=4p+(X+X^(-1)-20)E
      =(1+X^N)^2 (1+X)^2(1+X^4).

Here the Laurent expression is an ordinary polynomial because E_0=0. Since P(-1)!=0, the source rank is exactly 2N-1; the target rank is exactly 2N+2. This is an all-width actual rank-preserving GFF with nonzero adaptive aggregate, including a genuine odd center. The construction was derived by complementing the middle cap and matching alternating bulk shadows, not scanning cap widths. It overcomes the mandatory two-flat epoch of §4 at the level of one genuine macro.

**Failed deeper rooted lift:** allow every degree-six symmetric source quotient P=(a,b,c,d,c,b,a) at rank 2N-2, all 81 coefficient choices, and every raw representative in the target growth fiber. The first seven target shadow symbols are [3,5,8,9,1,7,8], with head raw12. Source residues must equal the expansion of P/(1+X)^2 for these columns. The unrestricted local inverse (even allowing raw9 without first imposing its future matching constraint, hence an overapproximation) has the following cut-state counts summed over the 81 quotients:

    h0:  0,0,0,0,0,0,0
    h1: 27,18,12,8,4,2,0
    h2: 27,18,0,0,0,0,0
    h3: 27,9,12,3,0,0,0
    h4:  0,0,0,0,0,0,0

All vanish. Thus no rank-compatible predecessor exists for ANY N>=9. This is a fixed prefix theorem, not a root-size grid.

We then dropped the prior rank restriction entirely, allowing the full exact same-growth fiber. For its shadow9 at index3, raw9 (matched low) is permitted iff its adjacent raw columns are both low; raw18 is unrestricted. By §2 no other growth-fiber representative exists. For the prefix consisting of the seven cap symbols plus 7,8, h0,2,3,4 all fail, h1 has 9 cut states. Each extra bulk block 7,8 is an exact local inverse relation, and the terminal 7,3,2 uses the actual even-target/odd-source closure plus all safety flags. The finite relation has 20 reachable cut states,25 edges,8 accepting states. The reachable subset orbit has preperiod3 and period1; its only accepting indices are 0 (6 states) and1 (2 states). Hence **no preceding safe physical macro exists in the entire growth fiber for any odd N>=13**, without any predecessor rank restriction. In particular all N=3^k>=27 are genuine orphans at growth-checkpoint scale. This rules out the selected arbitrary-width family as a starting terminal family for unbounded genealogies. At N=9 an actual two-macro lift exists (root width23), with original integer orbit:

    91319444038100000000006
    ->151319444038283044491325
    ->674513884421113489404476
    ->1348918868732237977719952
    ->3948096666054616665918383
    ->7786292332219123332826876.

All five outputs are safe, genuine GF followed by GFF. No arbitrarily deep or all-time inference is made.

## 7. Rooted renewal pivot and exact counting restriction

The two explicit Frobenius constructions satisfy the residue rank and actual physical macro, but their backward predecessor tests fail. The next family must be synthesized from its own predecessor relation rather than choosing terminal caps solely from the quotient polynomial. Use the complete variable-h local inverse of §3, including actual same-growth fibers from §2, and permit rank changes between special epochs; count every genuine G for the width ledger.

A clean sufficient condition for a constructive proof: let L be an unbounded-width language of actual canonical raw checkpoint rows. Define C as the partial deterministic complete macro map (one true G followed by all true flats until the next G, undefined if an output is palindromic). It increases true width exactly one. If L minus C(L) has bounded true width W0, then every target in L has a backwards chain of length at least width(target)-W0 to one of finitely many actual roots of width<=W0. Inductively choose the physical predecessor from L at every larger width; termination is by strictly decreasing true width. There are finitely many actual digit realizations of those roots, and their ordinary successors are uniquely determined by their raw row. Arbitrarily long safe chains select one finite actual seed by pigeonhole, or its first safe successor at width<=W0+1. This proves bounded-root compactness rather than assuming it.

There is a necessary restriction often missed in inverse-language designs: if the above coverage holds, then for every W>W0, |L_W|<=|L_(W-1)|, since C is a deterministic partial function and each target requires a distinct predecessor. Therefore |L_W| is uniformly bounded. A language allowing independent arbitrary carry/payload choices of exponentially increasing width cannot have this full rooted coverage. A regular language with bounded accepted-word count per length is slender: in a trimmed deterministic finite automaton no productive SCC can have two distinct cyclic continuations at a state (iterate equal-length distinct cycles to obtain exponentially many words), and no accepting path can traverse two distinct productive cyclic SCCs (independently repeat equal total-length combinations to obtain unbounded counts). Thus a regular fully covered checkpoint language reduces to finitely many one-pump forms plus finite exceptions. The intended nonregular control tape should instead be thin, with an exact inverse-selection proof; arbitrary polynomial compatibility or a large unconstrained image language is insufficient.

No nonempty unbounded-width L with bounded missing roots is established. This is the precise remaining existence obligation. Do not widen the two excluded cap families or misstate the isolated all-width lifts as arbitrarily deep histories.

## 8. Verification receipts and limitations

Connected JS runtime executed the committed verifier successfully:
- corrected matched GFFF witness above, exact +20 term and complete strict carries;
- 1,717 independent actual literal macro inverse traces, 30,349 growth signature columns, 1,682 genuine growth Opp sites, 830 odd / 887 even target centers, 1,641 macros with every output safe;
- exact 76 local flat input triples for branching classification (2 branches only at 01/10 with target9);
- 2-column true-center relation above, all h1..4 and every possible incoming bit stack;
- 12 physical single-Frobenius cases through N729 and 5 double-Frobenius cases through N729, arbitrary-precision literal integer checks; all-width algebra in §§5–6 independent of finite samples;
- exact fixed prefix exclusions with all quotient possibilities, no cap-width scan;
- exact full-fiber periodic bulk reachability and actual width23 depth-two integer replay.

The local relation counts are reproducible finite computations with analytical completeness proof, not Lean kernel results. The Lean4.19 executable was absent in the runtime; no official replay or endpoint axiom audit was executed. No all-time safe finite seed has been proved. No automation created or modified.
