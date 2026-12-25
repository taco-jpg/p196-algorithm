# Original A1 paired earlier histories

Status: complete Lean source; independent source/API review pending; uncompiled 和 unreplayed.

## Original premises

The endpoint takes only original capsB width rows, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6], 和 actual25.take5=[8,12,10,1,1]. Exact public A-first-sixth source b7dd gives width>=7 和 actual25 sixth T=10/11. Exact A-low source4c112 supplies the paired actual23/24 five-prefix histories 和 source24 sixth domains. No inlet or predecessor is added as a hypothesis.

## High original24 history is impossible

The high branch has actual24.take6=[14,3,18,10,9,10], actual23.take5=[16,11,8,15,9], H23(5)=0. The original23 depth6 equation is (f+1)%10+(f+c)%10=10 with (f+c)/10=0. It forces actual23 sixth f=4 和 H23(6)=c=1.

The actual moving24 depth7 equation, (g+1)%10+(10+(g+d)/10)%10=T, with T=10/11, forces actual24 seventh g=18 和 T=10. The SAME actual23 depth7 equation would then be r%10+(r+e)%10=18, while (r+e)/10=H23(6)=1. Original r<=18 和 e<=1 make this impossible: the r=9 crossing emits9, while r>=10 gives at most17. No stationary-nine theorem is applied to odd23.

## Low original24 history

The low branch fixes actual24.take5=[14,3,18,1,0], actual23.take5=[16,11,8,10,9], H23(5)=1, 和 actual24 sixth S=1/10. The original23 depth6 projection gives (S,f,H23(6))=(1,10,0) or (10,14,1).

The original24 depth7 equation is
(g+S/10)%10+(S+(g+d)/10)%10=T.
It retains precisely the following necessary alternatives:
S1/T10/g9/d0; S1/T10/g18 with d free; S1/T11/g9/d1; S10/T10/g18 with d free.

For S1, the SAME original23 seventh equation has low carry1 和 inward quotient0. If g=9, its seventh is4 or9, each with H23(7)=0. If g=18, its seventh is8 with H23(7)=1. For S10/g18, the actual inward quotient is1 和 the original23 seventh is18 with H23(7)=1.

## Exclude actual23 seventh4 on the original even22 edge

Exact public ec07 supplies all three actual22 five-prefixes:
[18,11,6,13,5], [18,11,6,13,14], or [18,11,15,4,5].
Write their fifth D=5/14, sixth F, seventh Z. The original22 depth6 equation with target23 sixth10 forces F=5/14. Its distinct depth7 equation with target23 seventh4 forces F=14,Z=9,H22(7)=0.

Each complete source22 prefix then has lowCarry22(7)=1. The accepted StationaryNineTail.stationary_nine_tail_impossible applies to the full SAME original22→23 edge at depth7, using source ninth coefficient, source L7=1/H7=0 和 actual target H23(7)=0. This excludes that single alternative. All three original22 profiles 和 all independent offsets are retained until this witness.

## Public surviving profiles

All profiles retain H23(5)=1.

1. Actual23.take7=[16,11,8,10,9,10,9], H23(6)=H23(7)=0, 和 actual24.take7=[14,3,18,1,0,1,9]. Actual25 sixth10 pairs with H24(7)=0; sixth11 pairs with H24(7)=1.
2. Actual23.take7=[16,11,8,10,9,10,8], H23(6)=0,H23(7)=1, 和 actual24.take7=[14,3,18,1,0,1,18]. Actual25 sixth10; H24(7) remains unspecified.
3. Actual23.take7=[16,11,8,10,9,14,18], H23(6)=H23(7)=1, 和 actual24.take7=[14,3,18,1,0,10,18]. Actual25 sixth10; H24(7) remains unspecified.

The result is a necessary paired history, with no assertion that every listed profile is realizable. It does not exclude the whole A1 branch. The prior symbolic argument22fe18dd5a97ff1eac21a2e864da1a254462a9e2 is preserved as history.

## Source provenance 和 verification limit

Seven complete structural declarations are copied from exact131e326c2534b3ff69f22f09d5054121fdd4a492. The full339-byte caps_edge helper is copied from accepted PrefixWindowCaps4e9b4a7a52dd4be3e61e3529b6d08491d8d620a6. Nine scalar lemmas, four private original-row adapters 和 one public endpoint are new. The direct import graph has four accepted foundations 和 three source-reviewed, native-pending mathematical dependencies. No compiler, census, solver, replay, archive operation, cache installation, ledger write or ref mutation occurred in this source work.
