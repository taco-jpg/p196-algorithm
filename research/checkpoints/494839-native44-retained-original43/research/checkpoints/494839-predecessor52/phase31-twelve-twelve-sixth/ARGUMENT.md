# Surviving fourth12 branch: sixth6

Complete source, pending independent review/compilation/replay. All originalcaps/rows/carries and independent offsets0/80/160 are retained.

Premises:31.take4=[8,10,12,12],H31(4)=1;33.take4=[10,7,12,7],H33(4)=0;34 fifthD=1or10. These are explicit, not inferred from unrelated carry quotients.

1. The reviewed fifth10 necessity gives31fifth10/H31(5)=0. SAME31d5 gives32.take5=[18,1,6,6,1].
2. Letv=32sixth,c=H32(6),Y=33fifth. SAME32d6 equation v%10+(1+(v+c)/10)%10=Y givesY>=1;Y5 impliesv4or13.
3. SAME33carry relationH33(4)=0 gives(Y+H33(5))/10=0. Its fifth output is Y%10+(Y+H33(5))%10=D. D1or10 yields(Y0,H33(5)=1)or(Y5,H33(5)=0). The positive bound excludes0. HenceY5/H33(5)=0 and32sixth4or13.
4. Letx=31sixth,e=H31(6). ActualH31(5)=0 gives(x+e)/10=0. The SAME31d6 output(x+1)%10+(x+e)%10=32sixth gives(x1,e1)or(x6,e0), retaining the x9 wrap case.
5. Existing31third12 history fixes SAME30.take3=[15,4,8]. SAME30d6 fourth12 output forces30fourth4or13; fifth10 output then forces30fifth6or15. With either fifth, the next high digit is at least5, so actual31sixth>=5, independent of its low digit.
6. Thusx1 is impossible. The result is31sixth6/H31(6)=0 and33fifth5/H33(5)=0.

Seven exact private helpers are copied from original253e (their bytes are unchanged in b739); five new scalar lemmas prove all cases algebraically. No guessed finite boundary, source width increase, extra H32 carry premise or claimed full residual-arm exclusion is introduced.
