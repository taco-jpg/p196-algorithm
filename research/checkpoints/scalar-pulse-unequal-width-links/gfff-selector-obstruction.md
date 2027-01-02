# Scoped GFFG/GFFF inverse selector obstruction

This appendix rejects one particular attempted head coalescence for the first pulse edge; it does not reject all variable-clock returns.

Start A(u,v,p) as in first-edge.md. After the verified GFFG link, the next actual four clocks are GFFF for all u>=7,v>=4, both true parities. Direct ordinary-head prefixes during the latter four steps are:
- A4 [10,4,7,5] scalar6
- A5 [1,5,11,12,11] scalar12
- A6 [2,11,3,6,4] scalar6
- A7 [5,2,7,12,8] scalar12
- E=A8 [10,4,15,4,18,5] scalar6.
The protected first six growth-shadow values of E are [1,4,6,4,9,5]. E has genuine G. The base literals u7,v4 of each parity have both full scalar loop cuts at left6→7 and right (m−2)→(m−1) in every row 0..8, with matched states 00,11 alternating; pump either stock independently. This proves the same protected target prefix for every larger pair of stocks.

Proposed closure: A' of width |A|+1 with head raw11, actual GFFG, endpoint E' of same width as E and same *whole true G shadow* (and terminal folded output) as E. If safe it would give f^10(A)=f^6(A') by equality of folded outputs after that final G. The exact composed inverse selector allows every source q in 0..18 (head11 fixed), all five physical carry walks with clocks GFFGG, both true parities, and exact final shadow plus folded target. No head collar or pulse alphabet restriction.

Outside-in state: five full cuts (l_t,h_t) at current column and delayed G symbols for layers 0 and 3. The final G's delay is already fixed by E's preceding shadow and delta (delta=1 for s10, -1 for s−1, 0 otherwise). At each ordinary column choose q for first layer, determine next low c=floor((q+l)/10), enumerate next high h' satisfying h=floor((q+h')/10); then F emits 2q+l+h'−10(c+h), G emits head 1+q−10c or ordinary s+t_prev where s=q−10c+h and new t=q+c−10h. Iterate over the five layers at the same folded index. Carry/clock starts exactly (0,g). Terminal rules are included: even l=h; odd actual c even 0..18 with h=floor((c+l)/10); F odd center doubles normalized center digit, G even emits center doubled delayed high digit, G odd emits last pair c−9h+t_prev. All choices are exact ordinary carries.

Complete reachable state counts at columns 0 through 5: 4,16,32,20,2,0, identically both parities. Dead before any true terminal, so no selector for the fixed GFFG GFFF versus GFFG candidate with this target prefix, arbitrary source raw body. Checker independently derives E and verifies both stocks' full cut loops from literal original reverse-add and then exact state enumeration. No broader period, cap or length scan.

This leaves the two earlier actual finite edges unchanged; no recurrence, no all-time safety or Lychrel claim.
