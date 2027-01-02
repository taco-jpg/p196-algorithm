# Pal-mask derivative width edge: forced next growth and immediate alias obstruction

This is a scoped continuation of `pal-mask-derivative-width-edge.md`, not a recurrence or unrestricted impossibility. Strengthen the same mask assumptions to j>=6, all internal runs/gaps>=6. Put x=10 and p=m+1-j. The earlier N4 is
~~~~
N4=22x^(m+1)-121x^p+30393S-11x^j-88.
~~~~
Three further actual clocks are F,F,G:
~~~~
N5=44x^(m+1)-242x^p+59796S-22x^j-176,
N6=869x^m-374x^p+118602S-451x^(j-1)-242,
N7=1727x^m-5291x^(m-j)+1391841S/x+176x^(j-1)-374.
~~~~
All actual widths of N4,N5,N6 are m+3, and N7 width is m+4. The target N7 has leading digit1 and units6, hence cannot have a same-width F predecessor. This excludes an immediate wider-source alias at this first following width event only. Delayed coalescence and other roles are not excluded.

## Exact reversal at each forced clock

N4's reverse equals N4-990 S by the parent packet, so N5 is as displayed. For N5, inner 9C S with C6644 has disjoint blocks C(x^h-1) of length h+4 and padded reversal 9Phi(C) S=58806 S (true enclosing width m+3). Its top two digits are66 at positions p,p+1. Remove these and replace by high cap
~~~~
44x^(m+1)-176x^p = x^p(44x^j-176).
~~~~
Normalize upper coefficient43 and lower x^j-176. The latter reverses to429 x^(j-3)-1 (complement of 175; its reverse571). Thus true reversed high cap is429 x^(j-1)-66. Removed two top digits reverse66 x^j, giving high correction -231x^(j-1)-66.

Low correction -22x^j-176 fills x^j-176 and borrows23 from first two inner digits56 (C=6644, lower complement). They become33, whose digit changes are -3,-2 at j,j+1. Reverse changes -3 x^(m+2-j)-2 x^(m+1-j); reversed low block adds429 x^m-x^(m+3-j). Sum low correction429x^m-132x^p. Therefore
~~~~
R(N5)=429x^m-132x^p+58806S-231x^(j-1)-66.
~~~~
Add N5 to obtain N6.

For N6 inner C13178 has block width h+5. Gaps>=6 keep them disjoint. Padded reflected inner coefficient is 9Phi(C)/x=205821/x (Phi13178=22869); S trailing zeros ensure integral. Its top three digits are131 at p,p+1,p+2. Remove these and replace by high cap x^p(869x^(j-1)-243). Top actual868, lower x^(j-1)-243 reverses to758x^(j-4)-1 (complement of242). Shift3 and add rev868 to give758x^(j-1)-132; removed inner cap reflects131x^(j-1), so high correction627x^(j-1)-132.

Low -451x^(j-1)-242 fills block x^(j-1)-242, borrows452 at j-1, leaving digit8 there and subtracting46 from the first inner digits822, which become776 (changes +4,+5,-1 at j,j+1,j+2). Reversal of low block is858x^(j-4)-1 (complement of241, rev142), shifted m+4-j gives858x^m-x^(p+3). Remaining reflected changes +8x^(p+2)+4x^(p+1)+5x^p-x^(p-1). Combine low correction858x^m-1551x^(m-j). Thus
~~~~
R(N6)=858x^m-1551x^(m-j)+(205821/x)S+627x^(j-1)-132.
~~~~
Add N6 for N7.

## True widths, safety and exact F gate

For all these formulas S< x^(m-j-1)/9 and j>=6; all lower terms are tiny relative to leading block (the bounds apply even to the larger coefficients). The leading scales of N5,N6,N7 are respectively approximately 440x^m,869x^m,1727x^m; these give the stated exact widths. N5-R(N5)=11x^m-110x^p+990S-22x^j+231x^(j-1)-110>0 by separation. N6-R(N6)=11x^m-2189x^(m-j)+(980199/x)S-1078x^(j-1)-110>0 by separation. N7 is nonpalindromic because first1 and units6 differ. For literal decimal reverse-add on a source without top growth (F), its outer digit sum q0 is <=9, and the result's units digit is q0 while its leading digit is q0 or q0+1 (inward carry bit). Thus an F result can never have leading digit smaller than units. N7 cannot be an F result of width m+4, regardless of any digit-split choices. This is an immediate alias obstruction at N7, not a general ancestry or component result.