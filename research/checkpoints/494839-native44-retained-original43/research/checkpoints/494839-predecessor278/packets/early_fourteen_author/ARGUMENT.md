# Sixth-fourteen same-row strengthening

## Result

For the original low11 caller, original capsB rows, a base in {0,80,160}, actual H13cut4=1, 和 actual Q13 sixth=14, the wrapper derives H13cut6=0, H14cut6=1, H15cut6=0 和 actual Q17.take5=[10,7,8,11,10]. The original Q13 seventh coefficient y lies in4..9. At y=9 the separate actual H13cut7 / H14cut7 bits are0 /1.

RefinedProfile extends the entire accepted ActualProfile. All original row prefixes, cut6 bits, the H13cut7 bit, H17cut5 bit, gates 和 suffix links remain available. A new Fin2 witness g is bound separately to actual H14cut7.

## Gate provenance

The core profile_fourteen_refinement explicitly assumes ActualProfile at sixth14 plus EarlyInverse on the same a/b/c bits. It does not assert the late five-value classifier. The original-caps wrapper obtains both premises from Root's accepted Terminal13HighEarlyInverse.caps_low11_high13_early_profile (source78d9). That theorem already discharges FiveValues through a separate accepted actual supplier. Accepted width>=7 supplies the interior-index bound.

## Same-row shifted trap

Accepted sixth_selection gives a=H13cut6=0; EarlyInverse gives b=H14cut6=1. Hence the existing row identity specializes to Q14.take6=[17,12,12,17,5,9].

Forward normalization exits cut6 with low carry0 for either initial binary carry. The actual sixth high digit is (9+H14cut6)%10=0. If c=H15cut6 were1, shifted_no_trap at t=base+14, i=6 would have all four forbidden conditions: low14cut6=0, high14cut6=1, high15cut6=1, previous highDigit14(index5)=0. The actual edges are Q13->Q14->Q15; phase13 is nonshifted/nonadvancing 和 phase14 is shifted/nonadvancing at each permitted base. Thus c=0.

The exact scalar values are sixth14(14,0)=9, sixth15(14,0,1)=15 和 sixth16(14,0,1,0)=11. For either independent d=H16cut6, fifth17=1+8+(11+d)/10=10. The retained ActualProfile transports this to actual Q17.

## Linked seventh coefficient

The existing suffix relation gives 0=(y+e)/10 for actual e=H13cut7, hence y<=9. Its exact Q14 seventh is z=(y+1)%10+(y+e)%10. With g=actual H14cut7, the recurrence at the same Q14 index6 gives 1=(z+g)/10.

If y<9, both remainders reduce, so 2*y+1+e+g>=10. Since e,g<=1, y>=4. If y=9, the first link forces e=0; z=9 then makes the second link force g=1. No two suffix bits are identified.

## Preservation

The uninvoked26f97 predecessor is retained. Current7dbf only moves the RefinedProfile sort annotation before extends, matching official Lean4.19 syntax; every other declaration body 和 four audits stay exact. The one-region inverse is complete. Author compiler calls0; diagnostic calls0. Root owns the first native under unchanged1200s/6GiB/one-job limits, reusing accepted dependencies.
