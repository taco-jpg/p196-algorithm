# Anti-factor borrow tape and rank transfer

**Scope.** Exact arithmetic identities for the original decimal reverse-and-add map, independently replayed by the root on the unchanged packet. These are necessary/sufficient local factor gates, not a Lychrel-existence proof or a regenerative macro.

Let (Q=10^m), (H=KQ+V), (1\le K<Q), (0\le V<Q), and (N=(Q-1)(H+1)). Let (T(H)=10^{\mathrm{digits}(H)}+H-\mathrm{rev}(H)).

* For (V\ge K), the canonical blocks are (K\mid V-K\mid Q-1-V). Writing (D=10^{\mathrm{digits}(K)}), and (W=\sum_{i=1}^{m-1}b_i10^{m-1-i}) for the decimal borrow bits of (V-K), the exact identity is
  [
  N+\mathrm{rev}(N)=(Q-1)(T(H)+1)+99DW.
  ]
  The factor persists iff ((Q-1)\mid99W). If (m) is odd this forces (W=0); if (m) is even it forces (W=0) or (W=(Q-1)/99), the alternating borrow tape. In that nonzero case the new parameter is (T(H)+D); it requires (K) to have at least (m-1) digits.
* For (V<K), set (L=K-1), (D=10^{\mathrm{digits}(L)}) (use (D=1) for (L=0)), and take (W) from (L-V). Exact output is
  [
  (Q-1)(H+1+DQ+D-D\mathrm{rev}_m(V)-\mathrm{rev}(L))-99DW.
  ]
  The same zero/alternating borrow classification holds.
* Under an ordinary (T) phase, and also for (H<Q), (N) is palindromic iff (H+\mathrm{rev}(H)=10^{\mathrm{digits}(H)}-1). A (T) output is (1\pmod 9), which excludes that relation wherever the next exact conjugacy is applicable.
* A factor rank change (Q\to10^sQ), with (g=\gcd(m,s)), is possible iff (H+1) is divisible by ( (10^{m+s}-1)/(10^g-1)). For either carry-free branch, the new multiplier is (2) or (4\pmod9); with nonzero alternating borrow it is (3\pmod9). Thus a rank jump whose quotient summand count is divisible by 3 needs alternating borrow, not a carry-free branch. The packet gives the repeated two-digit contact calculation and the odd-rank denominator-11 transition.

## Separated doubling obstruction

Suppose an ordinary (T) step reaches (H'=r(Q+1)-1), (r\ge2), (d=\mathrm{digits}(r)), (m>d+1). In a nongrowth step, (Z=\mathrm{rev}(H)-H=(10^d-r)Q-(r-1)>0) has a middle stock of 9s. In the signed antisymmetric digit-difference normalization, both reflected borrow bits must be -1 on every middle 9 pair, so its raw middle differences are zero. The outer signed (d)-digit word therefore evaluates to (10^d-r) and its raw reversal to (r-1), by separation of magnitudes. The symmetric coefficient sum is (10^d-1); its outer coefficient is congruent to 9 mod 10 and lies in [-18,18], so is -11, -1, or 9. Either negative leading option cannot produce the positive repunit, since all lower coefficients have magnitude at most 18. Inductively every symmetric coefficient is exactly 9. Each signed difference digit is then in [0,9], and (r-1) is anti-palindromic in padded width (d). Except for (r=10) (padded 09), its actual width is (d), and (r(Q^2-1)) is a palindrome. The (r=10) exception cannot occur: a nongrowth predecessor has (H=10Q+\delta), (0\le\delta\le8), by strict increase of (T), and (T(H)=(110-10\delta)Q+\delta-1>10Q+9).

In a growth step write (r=10^{d-1}+s), (0\le s<10^{d-1}). Then (Z=H-\mathrm{rev}(H)=sQ+r-1) has a central zero stock. Both reflected borrow bits are zero there, hence the raw outer word evaluates to (10s) with raw reversal (-(r-1)). Its low digit is zero, so the reversal has leading zero and magnitude at most (10^{d-1}-1), impossible when (s>0); (s=0) would force the whole raw word zero. This proves no safe separated doubling by ordinary (T), independent of the number of preceding clocks. It does not exclude true overlap or the alternating-borrow correction.

## Reproduce

`node verify.mjs` (Node.js, BigInt only). The original exact packet is `packet.json`, blob 185a0cea7a390513e611892a5a1f3990417cf207. It contains the detailed algebra and the exact independent replay reported by the root: 5013 upper cases (2088 alternating), 4950 lower cases (2025 alternating), 1200 random cases (222 divisible), and ten denominator-11 starting coefficients failing carry-free in at most six transitions. The separated doubling verifier additionally checks 800000 ordinary (T) cases (450 matching separated gates, none growing, all padded anti).
