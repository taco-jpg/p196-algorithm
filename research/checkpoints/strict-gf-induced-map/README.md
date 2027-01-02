# Exact strict-GF induced inner map and scoped temporal diagnostics

Let (R_L) be padded decimal reversal and (X=10^L). For (0\le K<X) with (K+R_LK\ge X), put (S=K+R_LK-X). Original reverse-add gives exactly
[
8,K,0\xrightarrow{F}9,S,8\xrightarrow{G}1,K'\,7,qquad K'=7X+S+R_LS+1.
]
The last word and (8,K'\,0) share their exact next value, not merely a residue; all three literal endpoints have different exterior digits, and the latter word is one digit wider. Consequently an infinite overflow-preserving sequence (K_t\) yields an unbounded original safe component. This is a conditional existence theorem, not a Lychrel witness.

For an arbitrary padded (L)-digit inner (s<X), define (t=[s+R_Ls+1\ge X]), (V=s+R_Ls+1-tX), and (k=7X+s+R_Ls+1=(7+t)X+V). Then
[
s'=(t-3)X+V+10R_LV+7+t.
]
The sole additional condition is (s'\ge0); under it (s'<10X), the next overflow is real, and the finite seed (8,k,0) is valid with inner width (L+1). StrictGFInduced.lean proves this in original semantics, including exact true width via full words and the original SafeComponent theorem. Any infinite s sequence with bounds and nonnegative s' suffices; no such sequence is known.

## Exact local diagnostic, not a general strict-GF exclusion

Write q for raw reflected digit sums of s, with ordinary pair values 0..18 and an even doubled true odd center. The first stage normalizes q+1 from the low end. At a paired cut carry ports c,h and next ports c',h', define the low digit l=q+c−10c' and reflected high digit H=q+h'−10h. Then the second stage has raw contribution w=l+Hprev and ports u,v,next u',v'; output ordinary q'=2w+u+v'−10(u'+v). All physical digits must lie 0..9. Cut state (c,h,Hprev,u,v) has 160 possibilities. Exterior uses low incoming1, high carry t, second low offset 7+t and high offset t−3; thus the second stage exterior output is (l+7+t-10u'+l+t-3+v'\). Leading zero is allowed on padded s only. Actual output s has one extra padded digit.

The two-cell prefix relation has 1160 edges, 335 total vertices (292 source vertices), and 61 after forward dead-end trimming. Recurrent trim leaves four vertices: (5,0)→(6,11)→(8,17)→(13,14)→(5,0). This is necessary for sufficiently long infinite induced trajectories, not sufficient.

The four-sheet synchronous product enforces a fixed four-periodic raw column at each spatial location, after the forced head cycle. From sixteen initial tuples it reaches 234300 cuts. No reachable uniform-stock seam for c=3,6,9 and no reachable two-column returning loop. This excludes fixed temporal four-phase and these stationary spatial tails, including finite terminal collars after an exact two-column period. It does not exclude longer/nonperiodic body, nor temporal nonstationarity away from the head.

A further diagnostic relaxes spatial period: for the four temporal phases widths alternate even/odd/even/odd, and after four steps the base width has increased four, hence exactly two new ordinary folded cells. Start at a reachable synchronous cut. For even first stage require center ports c=h and output doubled center 2(2Hprev+u−10v) with a valid digit. For odd first stage use true doubled q center, digit d=q+c−10h, w=d+Hprev, then second normalization through matched central carry k; sum of its two output digits is the new ordinary pair. Compute two-column extension edges with the exact intermediate even and odd terminations; no requirement to return to the same cut. In each alignment, only four source cuts have 64 distinct such edges total. Every source is removed by dead-end trimming. Hence no infinite prefix-nested four-phase spatial walk with termination at the current cut in every macro. This remains a restricted architecture, not a theorem that strict-GF is universally impossible.

The accompanying standalone JS diagnostic reproduces the exact finite local relations, and independently checks actual BigInt reversal/carry membership for 4936 valid nonnegative updates (28409 ordinary columns) across padded source widths 2..26. The graph computation is a diagnostic, not an additional Lean kernel theorem. No claim of Lychrel existence or nonexistence.
