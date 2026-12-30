# Two actual incoming restrictions for the new third-column roots

Status: source formalization complete, independent source/API peer pending, Lean NOT_INVOKED. Source: Terminal22ThirdColumnIncomingGuards.lean.txt, Git4634ce3e6b3dcd9a7c345d0ee50601c75a93d194. This note asserts no kernel acceptance or full P196 result.

## Exact actual equations

The existing actual-row supplier Terminal21IncomingTwelfth.caps_phase21_incoming_twelfth, combined with Terminal21IncomingTwoColumnActual.incoming_twelfth_output_formula, applies to the SAME phase21 and phase22 rows. For the actual phase21 prefix[9,5,13,6,8,7,9,13,12,6], put a=Q21[10],d=Q21[11],c=H21(12). The bounds are0<=a,d<=18 and0<=c<=1. The actual parameter K=H21(10) and outputs x=Q22[10],y=Q22[11] satisfy

K=floor((a+floor((d+c)/10))/10),
x=(a mod10)+((a+floor((d+c)/10)) mod10),
y=((d+floor(a/10)) mod10)+((d+c) mod10).

For both selected roots K=0. Write h=floor((d+c)/10), which is0 or1. Then a+h<=9, so x=2a+h.

## Root(6,0,0,1)

Here x=0 gives a=0,h=0. Consequently d+c<=9 and y=2d+c=1, which forces d=0,c=1. The actual phase21 prefix12 is[9,5,13,6,8,7,9,13,12,6,0,0]. Its low exit is0.

With width>=13, let q=Q21[12] and eta=H21(13). The SAME actual edge supplies q<=18,eta<=1,(q+eta)/10=1 and Q22[12]=(q mod10)+((q+eta) mod10). An output18 would force both digits9. Since q<=18, q mod10=9 implies q=9, and the other digit9 then forces eta=0. This contradicts the quotient1. Therefore Q22[12]!=18.

Lean endpoints: zero_one_preimage_unique; caps_six_zero_one_preimage; caps_six_zero_one_first_extra_ne.

## Root(6,0,5,4)

Here x=5 gives a=2,h=1. If d=9,c=1 then y=9, impossible. Hence d>=10; put r=d-10. The second equation becomes2r+c=4, forcing r=2,c=0, so d=12. The actual phase21 prefix12 is[9,5,13,6,8,7,9,13,12,6,2,12]. Its low exit is1.

With width>=13, q=Q21[12] and eta=H21(13) satisfy q<=18,eta<=1,(q+eta)/10=0 and Q22[12]=((q+1) mod10)+((q+eta) mod10). The quotient implies q+eta<=9. An output0 forces(q+1) mod10=0, hence q=9; then eta=0 and the second digit is9, contradiction. Therefore Q22[12]!=0.

Lean endpoints: five_four_preimage_unique; caps_six_five_four_preimage; caps_six_five_four_first_extra_ne.

## Role in the new finite proof

The saved lookup leaves4332 unforced triples unresolved, including every second/third-extra pair above first extra18 for root(6,0,0,1), and above first extra0 for root(6,0,5,4). These two actual incoming restrictions eliminate those722 triples from the actual-cap proof without asserting that their unforced future paths are impossible. The separately reviewed sparse query still tests all4332 under its unchanged unforced contract.

The public predecessor theorems require width>=12. The first-extra exclusions require width>=13, explicitly. The current three-column application already assumes width>=15; Construction's width>=23 supplies that premise. These sources use no future-tree membership, selected preimage list, fixed future carry code, or phase27/36 hypothesis.

Remaining work: independent source/API review; native compilation and axiom audits; incorporate the two actual restrictions only if useful in the final root certificate. The sparse calculation and full finite/actual-row exclusion retain their separate proof obligations.
