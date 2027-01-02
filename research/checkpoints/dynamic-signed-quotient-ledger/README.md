# Dynamic signed quotient ledger

For the unchanged decimal reverse-and-add map, write an actual positive state divisible by 11 as n=11P. Put d=digits(11P)-1 and pad the quotient digits p_i to that physical axis. Let c_i be multiplication-by-11 carries, c_0=0. The next quotient has exact signed raw coefficients

    q_i = p_i + p_(d-1-i) - 9 c_(d-i).

Normalize with b_0=0 and b_(i+1)=floor((q_i+b_i)/10). Every signed normalization carry lies in {-1,0,1}. With actual width growth Δ∈{0,1}, the new physical axis is d+Δ, including the possible padded leading zero.

The module proves the original numeric step equality, exact physical normalization, digit charge, opposite endpoint safety, local binary wall impulse/normalization identities, and mirror balance/axis-shift arithmetic. Write S=sum p_i, C=sum c_(i+1), B=sum b_(i+1). Then S'=2S-9(C+B) and 2S'-9(d+Δ)=2(2S-9d)+9(d-2(C+B)-Δ).

The separate addendum proves that a palindrome 11P forces C+B=H, where H is the count of padded quotient digits at least 5. Thus a nonzero imbalance C+B-H certifies the actual state nonpalindromic. No invariant ensuring this value stays nonzero has been established.

Both exact source blobs were independently replayed against the original definitions with Lean 4.19 and the official lean4checker. All eight ledger endpoints and all three safety endpoints passed with only propext, Classical.choice and Quot.sound. Dependencies: CompressedRankBridge and P196.Foundations.SafeComponent.

This is general exact arithmetic, not a growing recurrence or a Lychrel seed. In particular the local binary stock flip identities do not alone prove synchronization with the genuine head and center.
