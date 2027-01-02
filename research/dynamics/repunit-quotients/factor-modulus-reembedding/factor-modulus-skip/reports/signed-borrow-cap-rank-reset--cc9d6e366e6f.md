# Signed borrow-cap rank reset with automatic safety

Let p≥2, w=2p, Q=10^p, S=Q²=10^w. Choose X of true width w and 0≤Y<S, with padded w-digit reversal R. Put n=(X+1)S−(Y+1)=X S+(S−1−Y), a true numeral of width 2w. Its reverse is (S−R(Y))S−(S−R(X)). This follows by reversing the literal top X and bottom digitwise complement of the padded Y. Hence its original reverse-add is
```
n′=(X′+1)S−(Y′+1), X′=S+U, Y′=S+V,
U=X−R(Y), V=Y−R(X).
```
Define signed coefficients t_i=X_i−Y_{w−1−i}, i=0 from low end. Then U=Σt_i10^i and V=−Σt_i10^{w−1−i}. Each |t_i|≤9.

If U>0, U≡0 mod100 and V≥0, the first two t_i equal0 (signed digits in [−9,9]), hence V<10^{w−2}=B. The same original n′ is exactly
```
n′=(X*+1)(10Q)^2−(Y*+1),
X*=(S+U)/100−1=B−1+U/100, Y*=V.
```
The new X* has true width w−1 because 0<U<S and 100|U; Y* is padded to this width and strictly smaller than B. Thus the actual numeral grows exactly one digit, while rank p rises by1 and the unused padded gap has length3 (new 2(p+1)−(w−1)).

**Safety of the endpoints is automatic.** At the source, palindrome would require X+R(Y)=S−1, impossible since t0=t1=0 implies the least digit sum even (zero or even total up to18; units9 impossible). At target, palindrome would require X*+R_{w−1}(V)=10^{w−1}−1, by comparing the literal reverse of the separated signed caps. Write u=U/100>0. Since V<B, padded reversal ends0; the palindrome equality forces u≡0 mod10. More generally if 10^r|u then the first r coefficients of t₂,t₃,… vanish by iterated reduction mod10, so V has at least r+1 leading zeros when padded to width w−1. Palindrome equality now forces u≡0 mod10^{r+1}. This would imply u=0, contradiction. In fact at any given r=v10(u), the modular equality already fails. No restriction to periodic t is needed.

Arbitrarily many source ranks and arbitrary nonperiodic payloads are available: choose t0=t1=0,t₂<0,t_{w−1}>0, arbitrary interior signed coefficients, and take X from positive parts and Y from mirrored negative parts. Then U,V>0 (highest nonzero signed coefficient controls sign), X true width w. The companion exact BigInt audit uses fixed and nonperiodic t.

For subsequent true separated signed-cap steps, if X true width h≤2p and Y padded to h, the same literal decomposition proves X′=10^h+X−R_h(Y), Y′=10^h+Y−R_h(X). No equality of true X,Y widths is needed. This is conditional while Y≤10^h−1 and before overlap with S; a single rank reset does NOT establish indefinite renewal. A minimal uniform ±3 signed interior plus two guards does not regenerate in the targeted exact sample. Open: return to the crossing conditions at the larger rank with a fixed actual initial seed, rather than choose fresh signed coefficients for each rank.
