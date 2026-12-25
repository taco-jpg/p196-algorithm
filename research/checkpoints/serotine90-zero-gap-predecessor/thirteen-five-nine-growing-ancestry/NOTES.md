# Growing-q four-row ancestry: complete source handoff

Status: SOURCE_ONLY_NATIVE_PENDING. Independent source/API review is requested from /root/strip_states_review. No Lean/native execution, original artifact acquisition, controller activation, or ref mutation was performed.

## Selected source and scope

Module: P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineGrowingAncestry
Source: 048ac24877d8d65246df370682cb3df279f9db42
Direct import: P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry at dc0e5ed4897658d69508170c8a2de5d780e1306e.
Public endpoints: thirteen_five_nine_growing_ancestry_entry (24 explicit arguments) and thirteen_five_nine_growing_q_control (zero arguments; 23 complete top-level fields).
Full literal API: 1e437070a733bce260f771cf5b34a9553cc6438c.
Imported full-type and axiom audit: 4f3ce3bc6307361a56a5fbed236ad2b6de161a17.

The main theorem preserves the complete dc0e input header, adding only the actual terminal clock carry q Q = 1. The four supplied admissible rows r,h,q,a, four widths, all three nextWidth equalities, and all three complete finite joins remain unchanged. The successor outputs13,5,9,(9 or14) remain hypotheses. No predecessor existence, actual196 time, reachability, palindrome, fit, modulo or additional width premise is introduced.

The dc0e fourth-nine theorem is invoked once. Its entire five-field result is retained:
Entry a A; nextColumns a A3=9; a3=9; carry a4=1; carry a(A-4)=0.
The existing growing6/12/14 theorem is invoked once on the SAME q row and full q→a join. Its correlated fourth conditional supplies the q fourth profile. Neither existing proof is reconstructed.

## Actual bit conventions and conclusions

Let b=carry q(Q-1), c=carry q(Q-2), d=carry q(Q-3). These are actual reflected carries, all bounded by1. A row's low cuts below mean carry row1,...,carry row4; its high cuts mean carry row(width-1),...,carry row(width-4).

The existing q profile is rewritten as:
q coefficients [15, 6+9b, 8+9c, 1+9d];
q low cuts [1,b,c,d].

The preceding h→q edge is necessarily nongrowing: an actual growing outer output cannot equal15. Consequently H=Q. Four actual nongrowing cells determine:
h coefficients [7, 13+4b, 3+10b+5c, 10(1-c)+(5-b)d];
h low cuts [0,1,b,1-c];
h high cuts [1,b,1-c,(b+d+1)%2].
The source includes all12 coefficient/carry equalities in NongrowingHHead.

For a nongrowing r→h edge, R=H and four actual cells determine:
r coefficients [3, 16+2b, 11+5b+2c, 4+5c+(3-b)d];
r low cuts [0,1,1,c];
r high cuts [1,1,c,1-(1-b)d].
All12 equalities remain in NongrowingRHead.

For a growing r→h edge, H=R+1. The actual growing outer equation gives r0=16 and carry r1=1. The next three actual growing emissions, with their delayed reflected digits, force b=0,c=1,d=1. Thus q coefficients1..3 are6,17,10 and h coefficients1..3 are13,8,5. The source retains:
r0=16, low1=1;
r1=6+9*carry r(R-1), low2=carry r(R-1);
r2=2+9*carry r(R-2), low3=carry r(R-2);
r3=3+9*carry r(R-3), low4=carry r(R-3).
No realization claim is made for arbitrary choices of those reflected bits.

The two r clocks remain explicit alternatives. A general contradiction is not claimed.

## Small-width boundary

The original A>=5 and actual q growth imply A=Q+1 and Q>=4. The public theorem derives the stronger Q>=8:
- Q=4 makes q0=q3, contradicting15 versus1+9d.
- Q=5 makes q1=q3, contradicting residues6 and1 modulo9.
- Q=6 makes q2=q3, contradicting residues8 and1 modulo9.
- Q=7 makes A=8, so the retained cuts carry a4=1 and carry a(A-4)=0 refer to the same actual cut.

All cases use admissibility symmetry or the already-retained actual a cuts. No even/odd width case is silently removed. With Q>=8, every new position0..3 call lies within the relevant source width in both r-clock arms.

## Physical positive control

The complete literal rows are:
r (width8) = [3,18,18,9,9,18,18,3]
h (width8) = [7,17,18,0,0,18,17,7]
q (width8) = [15,15,17,1,1,17,15,15]
a (width9) = [6,12,14,9,2,9,14,12,6]
target (width9) = [13,5,9,9,6,9,9,5,13]

Their actual terminal clocks are0,0,1,0. The four complete nextColumns edges are r→h→q→a→target. All four source rows satisfy admissibility; the target was also checked by the independent direct arithmetic script. The actual q reflected bits are b=1,c=1,d=0. The closed23-field theorem retains four admissibilities, four clocks, four widths, four complete finite joins, four target prefix coefficients, and all three matching q/h/rNG profiles.

This supplied physical control demonstrates that the four-row growing-q assumptions are consistent and attains Q=8. It makes no canonical numeral, orbit, or actual196 occurrence claim.

## Source derivation and actual compiler-risk normalization

The substantive scalar/profile partial d9814584cc3801d392d7c74c225dd9c0bfa85f34 and physical partial7a1ac889d0ed0e2a0516b8a370e6697f9eb10016 are preserved. A full two-stage inverse restores the first partial: replace the completion comment, then remove the appended physical consumers and complete control. The intermediate full draft13dfb12ec98f433bbaf99e159501f8ebe5b47fbf had Q>=5; an exact three-stage record strengthens the conclusion/proof to Q>=8 in c7eb0ffa053c17a78c16ec03ee7a6828cb42afd3.

The selected source then adds exactly three explicit fixed-index change statements at the new growing r columns1,2,3. They reduce r(i-1) definitionally to r0,r1,r2 before rewriting known coefficients. This is the same concrete normalization reviewed against original run51846838076 in peer33bf7a4d590314d9bdad89cfdd1ada77a874352e. It changes no public type or arithmetic statement. The pre-normalization source is retained and the exact inverse is recorded.

The copied NongrowthCell/actual_nongrowth_cell and checked_finite declarations match f243 literally. The growing emission helper matches the existing 8f919 helper literally. These small extraction utilities do not import or duplicate the f243 public ancestry theorem.

## Verification and its limits

The author record contains32 static source/API checks. The exact full24/0 audit examples repeat both complete types; the main example passes all24 arguments unspecialized. Every full old23 input is retained except for adding the requested qG premise. The original five result fields and all finite joins remain literal.

Bounded local arithmetic code ba42c3383df140274637625f2dd16fdc6929f24b checks12 scalar implications over3,914 candidate tuples, with zero counterexamples. It also records the eight necessary local bit profiles and directly recomputes every digit/carry/coefficient of the one supplied positive control. Complete output is bb44034c362f5a26821ff95255fe4816845be1bc. This is a bounded scalar sanity check and direct forward verification, not an inverse row census or Lean acceptance. The scalar conclusions do not assert global realization for every bit mask.

All proof options are explicit: autoImplicit false, Elab.async false, maxRecDepth100000, maxHeartbeats2000000. No sorry, axiom declaration, native_decide, unsafe, or by_contra occurs. The control uses ordinary decide after a finite-list helper.

## Exact dependency graph and status

- Foundation: 8a865176625283648a8a20dd2411ed77670eb0a2; import Std
- Entry: 5d74f76355ca5113a91bd49bfcc6f14de0c0db7d; import P196.Foundations.LychrelDigitSums
- IncomingClock: c6803ad942f1e040e96d03c60a584b9e66b3fa50; import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
- NongrowthAncestry: 24ec3badcde53b602d69d5ec73d7bfe30dabacfa; import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
- FourRowEntry: dc0e5ed4897658d69508170c8a2de5d780e1306e; import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock; import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry

Foundation8a and Entry5d74 are accepted. IncomingClock c680 and NongrowthAncestry24ec are repaired source-only revisions after the original failed4/4/8 attempt; FourRowEntry dc0e is unchanged. Those three dependencies and this new module remain native-pending here. Source/API review does not establish compilation, kernel replay, or official audit acceptance.

## Bounded duplication lookup

The root assigned this complementary growing-q lane; Strip owns the nongrowing-q residual. The retained bounded lookup inspected40 Issue505 comments and two exact GitHub issue queries without a matching earlier growing-q profile. This is a bounded ownership check, not a repository-wide theorem absence claim. No deeper ancestry search was performed.
