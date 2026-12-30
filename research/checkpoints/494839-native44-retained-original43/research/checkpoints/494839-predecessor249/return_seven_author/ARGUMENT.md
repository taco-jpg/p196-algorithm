# Exact x = 7 return and early carry consequences

## Assumptions and scope

The actual late theorem uses one capsB width rows witness, base equal to 0, 80, or 160, width at least 7, actual phase76 prefix [1,2,0,4,3,w,z], and actual next-base fifth coefficient 7. The target is rows[(base+80)%240]. No equation between different lap words is assumed.

## Late profile

The existing ThreeReturnProfile and SeventhProfile imply w=z=9. With a=H76(7), b=H77(6), c=H78(6), and e=H79(6), the result forces a=b=1 while retaining the genuine independent c and e ports. The exact actual prefixes and smaller cuts are:

| Row | Prefix | Required cuts |
| --- | --- | --- |
| phase76 | [1,2,0,4,3,9,9] | H76(6)=1, H76(7)=1 |
| phase77 | [3,2,4,7,13,9] | H77(5)=1, H77(6)=1 |
| phase78 | [7,4,8,15,7,0] | H78(5)=0 |
| phase79 | [8,11,12,14,13,7] | H79(5)=0, H79(6)=e |
| next base | [17,3,6,10,7,15+e] | e<=1 |

The next sixth coefficient is therefore 15 or 16. H78(6) is not fixed by this theorem.

## Early profile and exact join

For an actual allowed-base prefix [17,3,6,10,7,y] with y=15 or16 and width at least6, the separate early source derives:

- actual phase1 Hcut4=1;
- actual phase3 Hcut4=1;
- actual phase4 Hcut4=1;
- actual phase5 prefix [7,10,3];
- y=16 implies actual phase1 Hcut5=0.

The proof imports Frontier's exact Terminal5TenPort upper-bound and third2-exclusion theorems. It does not reproduce their physical steps. The final join applies this result at nextBase base, using nextBase_allowed and the identical row supplied by the late theorem. Thus original H79(6)=1 forces next-base phase1 Hcut5=0.

These results impose necessary carry correlations. They do not assert that both returned sixth values are excluded or that any complete caps witness exists.

## Native and historical qualifications

The first late Algebra dc6a7d exited -9 after 21.149775 seconds, with empty stdout/stderr, no audit and no object. The cause and declaration are unconfirmed. Its complete source and diagnostic are retained. Current successor262c5f preserves every original statement, import, option and audit and replaces proof contexts by small private Nat lemmas. Its first changed-source invocation belongs to Runtime.

The independent early Algebra f1ebde passed its sole original in20.855613 seconds with11 clean audits; its accepted raw identity and authentication are retained. The three actual/join sources and the separate shared phase5 native outcomes remain separately tracked. No physical query, saved graph replay, original endpoint request, or accepted-source recompilation was performed in this author lane.
