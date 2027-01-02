# Mixed-step signed rank gains (exponent increases 2 then 1)

Generalize the signed borrow-cap reset by using S=10^w for any w≥2 (no parity assumption) and a rank increment h with 1≤h<w. For an actual even-width source n=(X+1)S−Y−1, X true width w, Y padded w, let U=X−R_w(Y),V=Y−R_w(X). If U>0, 10^h divides U, V≥0, write u=U/10^h and B=S/10^h. The signed coefficients t_i=X_i−Y_{w−1−i} are in [−9,9]. Repeated taking residues modulo10 shows t0,…,t_(h−1)=0, so V<B. The original next integer is exactly

 n′=(X*+1)10^h S−V−1,  X*=B−1+u,

with X* true width w+1−h, Y*=V padded. Digit width grows precisely one because U>0. The source is not pal (t0=0 means the last pair's raw sum is9). The target is not pal: palindrome would force X*+R_(w+1−h)(V)=10^(w+1−h)−1. As V has a padded leading zero, this forces u divisible10; each additional zero low signed coefficient of u forces another leading zero in V, yielding the same contradiction as the h=2 proof. The generalized rank reset is exact and automatically safe.

Apply to the previous literal signed-rank source with parameter p≥14. Clocks1..11 give exponent 2p→2p+2 as proved. Nine additional actual clocks (20 total) reach an even crossing before the last one, with signed U positive, V positive, and U≡40 mod100. Although h=2 fails, h=1 works exactly: exponent 2p+2→2p+3. Thus there are two true successive rank increases with different increments.

All p≥14 proof: base p14 exact ordinary rows through20. Use the same symmetric literal carry insertion as the eleven-clock packet, now at fixed cut16 from each end. Base carries at both cuts equal1 in even age (digit6) and0 in odd age (digit3); on growth the high insertion shifts one and commutes across the verified equal scalar at index16 of the next row. Insert two copies of the phase digit per increment p. By induction every base row pumps. All nonpal mismatches survive removal of the symmetric insertions. At each crossing the pumped scalar pair lies strictly within X/Y, so true lengths and signed low two coefficients remain fixed. Sign of U/V is determined by the first nonzero signed coefficient at the corresponding outer end; both stay positive. The exact rank increment conditions therefore hold for all p≥14. Companion script checks original literal BigInt identities and audits p14..60.

Scope: three total exponent units gained over20 original clocks, not an all-time orbit. The next h=1 crossing in p10 instance fails because its terminal raw sum is11 instead of9; no indefinite rank-reset assertion.
