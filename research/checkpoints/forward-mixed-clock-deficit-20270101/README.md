# Forward mixed-clock deficit arithmetic (researcher 1041)

Status: exact paper derivation and integer diagnostic, NOT Lean accepted; no Lychrel existence proof. Source anchor: b953f9fb812610e484cea7a9d088074add092d5b (StrictGFReducedRay blob be82078422859bfb97cbe464385f28833ea59fc1). The supplied hashes were blob identifiers; the commit was recovered by message search.

## Full physical arithmetic

For m>=1, B=10^m, 0<=A<B, 1<=a<=9, 0<=b<=9, write the actual canonical numeral as N=(a+1)*10B-10A+b-10, i.e. outer digits a,b and the digitwise nine-complement of the padded m-digit deficit A. R_m is reversal padded to m digits (including zero digits). Put s=a+b, t=floor(s/10), v=s mod 10, Q=A+R_m(A). Ordinary reverse-and-add gives
N'=10Z+v, Z=(s+2)B-Q+t-2.
This follows by reversing the actual canonical width m+2; zero trailing digits are allowed, since padded reversal has the same numeric value as original reversal. Thus actual G iff Z>=10B, and F otherwise. The exact output coordinates are:
- G: (a',b',m',A')=(1,v,m+1,Q+(18-s)B+1-t).
- F: (a',b',m',A')=(floor(Z/B),v,m,B-1-(Z mod B)).
They include all carries and the actual center, not a port choice. Since 0<=Q<=2B-2, s>=10 implies G, s<=8 implies F, and s=9 implies G iff Q+1<B. For F put k=floor((Q+1)/B) in {0,1}: A'=Q+1-kB, a'=s+1-k, b'=s, s'=2s+1-k. The s=9 F branch necessarily has k=1. For G, s'=s-9 for s>=10, and s'=10 for s=9. Consequently each physical growth is followed by at most four F clocks before the next growth (each F at least doubles positive s, and s>=10 forces G).

## Reduced ray with exact carries for every branch

Let q_i=A_i+A_(m-1-i) (units indexed first), c_0=c in {0,1}, c_(i+1)=floor((q_i+c_i)/10), k=c_m, u_i=q_i+c_i-10c_(i+1). Let U=value(u), T=sum_(j=1..m) c_j 10^(m-j), D=Q-9T. By symmetry D's digits r_i=q_i-9c_(m-i) lie in 0..9; paired digits agree or are opposite 0/9. Telescoping gives U=Q+c-kB. Reversing the normalized digits:
10 R_m(U)=10Q+cB-99T-k=11D-Q+cB-k.
Indeed the reversed incoming carry contribution times ten is cB+T-k; the outgoing contribution is 100T.

For a G source choose c=1-t and e=18-s. Its new deficit H=(e+k)B+U, with e+k<=9 by the true growth gate. Thus R_(m+1)(H)=10R_m(U)+e+k and
Q(H)=(e+c)B+11D+e+c.
For s=17 this is B+11D+1, and the subsequent F adds 1, recovering the strict-GF gate exactly. For any G with s<=17 and s>=10, the next F is automatic, and its exact deficit is J=(e+c)B+11D+e+c+1 - K*10B with K=floor(((e+c)B+11D+e+c+1)/(10B)). The head is s-8-K; tail s-9. For s=18, the next s'=9 uses its real threshold; for s=9, the next s'=10 is a true G. For any F choose c=1, k as above, and
10 Q(A')=9Q+11D+(1-10k)B+10-k.
This is the exact arithmetic mixed return, not merely a strict-GF candidate. Keep the padded canonical deficit A (or reconstruct A' from Q, s, m) so each next D comes from its actual normalized digits. No artificial calendar, loss of center, or unchosen endpoint carries. Palindrome test for every output is precisely a'=b' and A'=R_(m')(A'). In F language it is equivalent to all source deficit raw q_i>=9; in G language it requires s=11 and every deficit raw q_i in {7,18}, by the original carry criteria.

## Obstruction: eventual outer mismatch alone cannot support a mixed calendar

If all states from some time onward have unequal outer digits, a G output must have s!=11, and every F has k=0. The head-sum map is then s->s-9 for s>=10, s->10 for s=9, s->2s+1 for s<=8. Its only cycles on 1..18 are (8,17), (2,5,11), (1,3,7,15,6,13,4,9,10); all other points feed one of these. The middle cycle is excluded by G11.

The 9-cycle is arithmetically impossible. After its G9, the s=10 deficit A has leading digit 9. Let l be its units digit. The G10 deficit H=8B+Q(A) has leading digit 8 or 9 and units (9+l) mod 10. If l=0, its paired end sum is >=17, so the first F cannot have k=0. If l>=2, Q(A)>=B (leading digits of A and its reverse sum >=11), H has leading 9 and units >=1, again impossible for k=0. Thus l=1, H has leading 9 and units 0. Every strict F from such a deficit preserves leading 9 and units 0: its new deficit Q+1 is >=A>=0.9B, <B, and divisible by 10. The required three F clocks therefore leave those endpoints unchanged. G15 then has new deficit 3B+Q, leading >=3 and units 9. Its paired end sum is >=12, making the following F6 strict gate impossible. In these arguments any paired outer deficit sum >=10 gives Q+1>=B. Hence eventual unequal endpoints imply eventual strict GF with s alternating 8 and 17. Any genuinely recurrent mixed calendar must pass infinitely many equal-endpoint states; those states need an interior safety witness, not a finite allowance of endpoint matches.

## Width-uniform actual escape through three equal-endpoint states

Take fixed B=10^m, m>=5, initial a=8,b=1,A=0. This is the actual integer 899...991 with m interior nines. Each row is the genuine next state (a,b,w,P,C), deficit P*B+C padded to width m+w. For m>=w, R_(m+w)(PB+C)=R_w(C)B+R_w(P), since P,C<10^w and the middle zeros do not overlap. Substitution into the full formula gives exactly:

time clock a b w P C
1 G 1 9 1 9 1
2 G 1 0 2 90 10
3 F 2 1 2 91 20
4 F 4 3 2 93 40
5 F 8 7 2 97 80
6 G 1 5 3 405 159
7 F 6 6 3 356 664
8 G 1 2 4 6822 1317
9 F 3 3 4 3953 3604
10 F 7 6 4 8016 7198
11 G 1 3 5 66933 13306
12 F 4 4 5 27264 47273
13 F 9 8 5 64538 93546

At equal endpoints t=7,9,12, P differs from R_w(C) (466,4063,37274 respectively), so the actual whole integer is nonpalindromic. All other states including the seed have unequal endpoints. This uniform genuine GGFFFGFGFFGFF segment returns to s=17, but does not regenerate the initial family. No assertion of continued nonpalindromicity follows. The strict gate or a global mixed interior invariant is still required.

Diagnostic: exact integer checks of 99,900 states (all m=1..3, all allowed a,b,A) compared every transition to actual reverse-add and verified both reduced carry identities. The table was separately checked for m=5,6,10,20,200. The symbolic proof is above, not inferred from those tests. No Lean executable is installed in the current environment; the Lean kernel gate was not run. Next substantive target: an invariant on the canonical paired debts that preserves interior safety through the forced equal-endpoint F branches, or a genuine regenerative return from the last state; neither has been found.
