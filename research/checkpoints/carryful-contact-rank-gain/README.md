# Carryful contact factor rank gain

Finite actual reverse-and-add bridges, not an existence result.

## Adjacent rank gain

Let X=10^m, m≥5, and V=0..8. Source N=(X−1)(AX−E), A=5006,E=4905+10V. Its three separated signed coefficients are A at X², −(A+E) at X, E. True d=4 for high A−1. Let R_d padded reversal and B the reflected internal carry word in (A−1)+E. For E>0 and (A−1)+E<10^d, signed block reversal gives A′=A+R_d(E), E′=E+R_d(A−1)−10^d, and a′=−A−E+10^d−R_d(A+E−1); hence A′+a′+E′=99B. Here B=100 (only LSD carry), A′=100(101+V), E′=−90+10V, so A′=10E′+110B. Therefore exact next N′=(10X−1)((101+V)10X+90−10V). Original N not divisible by the larger factor 10X−1, target divisible. Source nonpal because outer matched complementary digits in the separated run; target trailing0 (actual leading nonzero). This gives a literal rank increase, not a cycle.

The signed next step from new Y=10X has cap coefficients (121+11V,−121(V+1),−1089+110V); factor lost. `fixed-contact.js` exact independently root-replayed blob e6d94fe345fd001357459a438835f2a58c0b84a8 PASS63 original gain cases, 63 literal continued safe steps across V up to the next two true width gains; no return to plus/minus factor at ranks Y,10Y,100Y in this bounded continuation. This is scoped finite evidence.

## Independent unbounded cap precision and recharge

Let P=10^r,r≥2, X=10^m, independently choose m≥2r+4. A=50P+6,E=49P+5. Then (A−1)+E=99P+10, only one LSD carry, B=P. Exact A′=100(P+1), E′=10−P, giving N1=(10X−1)((P+1)10X+P−10). Source outer high stock9 vs low0 makes nonpal, target trailing0. Cost first true rank increase by1.

With Y=10X, second original step yields N2=11(P/10+1)(Y²−Y)−11(P−1). N2 nonpal: high normalized cap 11P/10+10 followed by9, whereas reversed low cap begins 11 then zeros and98; mismatch (for r2 high120 vs low reverse1198).

For the exact subsequent separated class put T=10, u=11,v=110 at N2, and
  N=[(uP+v)Y²−u(P+T)Y−(vP−Tu)]/T.
Allow v terminating decimal rational, take S a power10 clearing its denominator (u integer). Write three scaled signed coefficients U P+V, −U P−W, −V P+W with U=Su,V=Sv,W=STu, denominator ST. While P>max(V,W), and Y separates all scaled coefficient digits, let d0=digits(U). Signed block reversal gives exactly
  u′=u+rev(u),
  v′=v+T(10^d0−R_d0(V−1)),
where R_d0 reverses padded decimal digits with fractional powers10 if the requested width is shorter than the integer representation. Reversal of the top/bottom cap terms gives matching coefficient identities; the middle negative coefficient's reverse equals −rev(u)(P/T+1). This remains exact after clearing decimal denominators (reversing a trailing factor10 does not change ordinary reversal). Outer separation sufficient: under the internal guard the scaled coefficient magnitudes are less than P² and next raw reversal coefficients fit beneath an extra constant number of digits. m≥2r+4 in the actual checker.

Safety in separated regime: v′≡2 mod9 in Z[1/10] since S,T≡1, padded reversal preserves residue, and v≡2 initially. If an actual N were palindromic, f(N)=2N; with separated exponents, coefficient uniqueness after clearing denominators forces v′=2v, which violates mod9. This proves nonpal only while the stated guards remain, with the finite checked contact endpoint included in the diagnostic.

`scalable-contact.js` exact independently root-replayed blob 368a245de683b44f34a9644c5636fea37e28939e PASS27 independent r,m choices, 714 literal safe transitions (r50 gives86 recharge clocks). Reaches actual internal precision contact. No renewed contact or all-time proof. Separated literal precision exchange cannot close: reparameterizing same number with P′≠P and fixed T,Y requires v(P′+T)=T u(P′−1), impossible mod9 since v≡2. The overlap/contact is indispensable.
