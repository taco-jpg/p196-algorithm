# Unit-sector complementary scalar wall pulse link

Same conventions as the first packet 9a86003decd419f553725fa9385b48f1bf64157e. Let C(u,v,odd) be raw [13,12,14] 12^u [14,14] 12^v, true center 12 if odd. Let D(u,v,odd) be raw [4,4,2,15,5] 6^(u-1) [4,4] 6^v, true center 6 if odd. u>=7,v>=4. D has one extra folded pair (width +2). Literal representatives as before.

Exact C calendar G,F,F,G, with w=v−1 for initial even, w=v for initial odd:
- C0: [13,12,14] 12^u [14,14] 12^v.
- C1: [4,7,8,8] 6^(u-1) [8,10,8] 6^w, true center 6 if initial even, otherwise none.
- C2: [8,14,16,16] 12^(u-1) [17,0,17] 12^w, true center 12 if initial even, otherwise none.
- C3: [17,9,14,14] 6^(u-1) [15,2,15] 6^w, true center 6 if initial even, otherwise none.
- C4: [8,8,5,10,11] 12^(u-1) [8,8] 12^v, true center 12 if initial odd, otherwise none.
D is genuine F and D1 is samefold C4. The F inverse port sequence through C4 head [8,8,5,10,11] is 00→00→00→01→10→00, giving exact source [4,4,2,15,5], then scalar6 matched00 and pulse4,4. This is why the one-digit q2=14 head perturbation in C matters: it crosses the 6→10 threshold after the second flat and returns the F inverse to matched00 instead of opposite cut. No cap search is required. Other unperturbed viable q0=12/13 heads fail this scalar6 return.

Derivation uses the same exact F/G ordinary-column formulas and true center rules as first packet. Both stock cuts have matched ports (11,00,11,00) throughout C four-clock path. Inserting one scalar cell at either independent full loop cut shifts subsequent collars by one and inserts the next scalar; actual parity unchanged by +2 width. Both base parities u=7,v=4 explicitly checked, full loop ports, then arbitrary independent u,v via this exact local pump. D's F walk matched00 in both scalar stocks. True center remains other scalar under each F/G, with parity switching only at G.

All vertices safe: C0 odd q0=13; C1 odd q1=7; C2 odd pulse17; C3 odd q0=17; C4 odd q2=5; D0 odd q3=15; D1 samefold odd q2=5. The shared successor f(C4)=f(D1) has F (head8 with q1=8 low), and its raw q at index2 is 11 (q2=5, low incoming0, high incoming1 from next q10), odd, so safe. Literal checker verifies original f^5(C)=f^2(D) and all actual safe rows.

Interpretation: opposite bulk pulse direction to first packet, but four distinct head roles: first A_G versus new D_F (both scalar6 pulses4,4); first B_F versus new C_G (both scalar12 pulses14,14). Their prefixes differ and cannot be identified by bulk equality. Unlike the q2=13 complementary edge, this corrected q2=14 edge is in the unit mod3 sector: C digit sum ≡1, D digit sum ≡2, independently of u,v,odd. This removes the prior mod3 obstruction to a join with the first edge, but no actual head join is supplied. These two actual finite edges do NOT yet compose into a nonzero-width cycle; no unbounded component or Lychrel proof.


Independent replay: root PASS14, max width1031, both unit residues and full cut ports.
