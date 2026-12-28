# New second2 range obstruction

The inherited TwoProfile fixes Q57[8,2,10], Q58[16,5,0], Q59[15,12,5], Q60[11,5,12], Q61[7,8], actual57/59cut3s0/1, and actual61third in11/12/16/17.

For the same actual fourth57=x and separate57..60cut4s a,b,c,d, put U=(x+1)%10+(x+a)%10, V=U%10+(U+b)/10, W=V%10+(V+c)%10. The57 gate gives U<=18. The59 gate(V+c)/10=1 forces (V,c)=(9,1),(10,0),(10,1), so W=9,0,1. Moving60 yields third61=(W+1)%10+2+(W+d)/10 in2/3/4. The two actual61 sets are disjoint.

Width4 is derived internally. The four genuine edges retain four-column prefixes57..60 and a three-column prefix61. Both gates are derived by highCarryAt_eq at literal index3; no suffix bit is replaced by an independent choice. The public range exclusion takes only originalcaps/base/pair57/third57-range.

Frontier independently checked the displayed ports by hand. No numerical query, compiler invocation, old trace replay, or raw export occurred here. The kernel certificate is new source, with all first-native outcomes owned by Root.
