# Centered zero stock with a palindromic raw cap

An exact two-clock birth yields the raw shape needed by a duplicate-cap bounded-root reduction, but does not supply arbitrarily long safe future duration.

Let x,b be 7 or 8, t in {7,8,17,18}, and k>=1. Start with even folded raw word
[x,b+10,t,b,x] 9^k [14].
Actual F carries follow strict categories [0,1,d,0,0] where d=[t>=10]. The long9 wire has l=0,h=1. The last strict14 has incoming low0, outgoing low1 and true matched11 even center, so its output raw is9. Thus F produces the even word P 9^(k+1), where
P=[2x+1,2b+d,2t-20d+1,2b+d,2x+1].
Every P entry is high and P is a literal palindrome. The next original step is G; the entire following9 wire now has matched11 ports, including the true even terminal. The exact next folded word is H 0^k, odd center0, with z=P-9 componentwise and
H=[z0,z0+z1,z1+z2,z2+z3,z3+z4,z4].
Hence H is a literal palindrome with a high nonextreme marker. The initial and middle rows have an odd raw9 pair (therefore are nonpalindromic); the last actual numeral has leading1 and units2x-9 in {5,7}, therefore is also nonpalindromic. Both original growth decisions and the true center are as stated.

For fixed x,b,t choose the finite six-digit m whose complementary raw sums are H, for example by taking the high-side digit min(9,H_i) and the low side remainder for i<3. The actual integer m|0^(2k+1)|m has precisely the same fold as the terminal H 0^k,c0 and therefore the same literal next value. For x=b=t=8, H=[8,15,15,15,15,8] and m=899660. This example is NOT a Lychrel number: its fifth reverse-add is palindrome88255288. The construction does not prove unbounded safe future duration for any fixed m, nor any actual Lychrel seed.

Checker pal-zero-birth.cjs, immutable blob 0ee167fe945f85fa3652512f2f965ad9d3a882ce. Independent root replay: 112 combinations of the displayed parameter sets and k=1,2,4,11,31,100,301, all true F/G, all three actual rows nonpal, all pal raw heads and exact duplicate aliases. All-parameter arithmetic above does not depend on the finite check.
