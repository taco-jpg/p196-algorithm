# Nonmonotone two-parity defect, exact safe width+1 role

Finite original safe-component bridge only. No repeated return or decimal Lychrel existence asserted.

Let x=10, U_l=(x^l-1)/9. Let m,u,i be even, u>=4, i>=u+4, i<m/2-3. Put j=m-1-i, v=m+1-u. Define the complementary binary word B by b_k=1 iff k>=u on even positions or k>=v on odd positions, 0<=k<m. Thus R=U_m-B is its padded reversal. Let B*=B-x^i+x^j, a genuine complementary word with an extra defect pair. Put H=x^v U_u, I=x^u U_(i-u), n0=99(6U_m-3B*).

Define E0c=6U_m-3B, E1c=3(R-B)+H, E2c=2E1c. True decimal reverse-add f yields
  n1=f(n0)=99(E1c+6x^i+5x^j+I),
  n2=f(n1)=99(E2c+12x^i-x^j+I).
All n0,n1,n2 are nonpal; widths m+2,m+2,m+3. Unlike the monotone core (whose first iterate is palindrome), the inserted third parity-switch defect gives E2-2E1=-11x^j-I<0.

At odd quotient width m+1 let P=sum_{k even,0<=k<=m}x^k=(x^(m+2)-1)/99. The literal pal shift M=99(E2+P)=n2+x^(m+2)-1 shares the actual next f(n2)=f(M). Width M=m+3. The new repick flattens the 4/5 stock to5 and 5/6 stock to6 while retaining the localized defect. This is a genuine safe +1 component relation from n0 to M (not recurrence).

## Carry proof
For a decimal quotient e of width l with digits e_k, let q_k=e_(k-2)-e_k, beta_k=[q_k-beta_(k-1)<0], e outside range0. Normalized n digits q_k-beta_(k-1)+10 beta_k. In the full physical width l+2, f(99E)/99=E-R_l(E)+rev_(l+1)(beta). All lag-two q_k have absolute value<=9, beta bits 0/1.

For core E0c, q positive at u,v, beta 1 on [0,u-1], 0 elsewhere, reflected H. With defect B*, beta additionally 1 on [i,i+1] and [j+2,v-1], as j>i+5. Its reflected gain is x^j(1+x)+I. Thus n1 formula follows from B* reflection anti change. Actual n1 quotient has leading7, units3, full width; the first side alternating stock (7,2) becomes (8,3) on [u,i-1]. At i,i+1 it becomes (3,3) by carry; at j odd coefficient2 becomes7. Other digits unchanged.

Core E1c has beta 1 on [0,u], [v,m-1], zero elsewhere. Defected n1 instead has beta 1 on [0,i-1], {i+2}, [j,j+1], [v,m-1]. Difference reflection is x^(j+2)U_(i-u-1)+x^(j-1)+x^i(1+x). Normalized quotient digit change from core E1c is +1 on [u,i-1], -4 at i, +1 at i+1, +5 at j. Its padded reverse change equals x^(j+1)U_(i-u)-4x^j+x^(j-1)+5x^i. Therefore E2-E2c=12x^i-x^j+I.

Core E1c is a palindrome after multiplication by99: second formula equals 2E1c, since 10R-(R-1)/10=x^(v-1)+x^(u-1)-1. This core is NOT a safe component source. Defect destroys its palindrome.

Core E2c actual decimal quotient digits have low 6^u, alternating even4/odd5 through v, high5^... then leading1. Defect adds +1 on [u,i-1], gives 6,6 at i,i+1, and j→4. The actual lag2 borrow for E2 is 1 on [0,u-1], [i,i+1], [j+2,m-1], 0 elsewhere. Adding P to E2 is carry-free and modifies lag2 signed coefficients only at k=0 and k=m+2; q0 stays strictly negative and q_(m+2) stays strictly positive. Thus true borrow unchanged. P is a literal palindrome of width m+1. Formula E-R(E)+rev(beta) then proves exact identical next f(n2)=f(M).

## Safety + true widths
n0 high3, units4; n1 nonpal by E2-2E1<0; n2 high1, units4; M high2, units3. All widths stated from explicit normalized digit rows. Moreover u>=4 ensures n2 leading1539 and ending9934, so f(n2) leading59, ending85; it is nonpal and retains width m+3. All component vertices safe.

Independent literal checker verifies formulas and common next. The attached Lean RLE proof (when completed and separately kernel verified) treats actual original reverse10 and step, arbitrary stock sizes. No claimed reciprocal edge or unbounded component.
