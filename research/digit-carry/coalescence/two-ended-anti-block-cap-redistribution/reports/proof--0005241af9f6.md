# Two-ended anti-block pal-payload cap redistribution

Let H true h digits, W padded w digits, h≥w, u=h−w≥1, B=10^p, L=10^w,T=10^h,L U=T. Let D=A U+d with A an arbitrary padded palindrome of p−u digits, d padded u. Form N=H|comp_p D|D|W, width2p+h+w. Exact literal reversal and cancellation of pal A give
f(N)=L(H+1+rev_u d+U rev_w W)B² + L(U−1−d−rev_u d)B + L(d−U)+W+rev_h H.
Literal-valid branch map: v=d+rev_u d−U, δ=W+rev_h H−L rev_u d, H0=H+rev_u d+U rev_w W.
If v≥0 and 0≤δ<L, output exact anti-block H′=H0,D′=v,W′=δ.
If v≤−2 and L≤δ<2L, output exact anti-block H′=H0+1,D′=B+v+1,W′=δ−L.
These are sufficient exact branches, not all possible reclassifications. New h′ is actual digits H′ (h or h+1), fixed w, u′=h′−w. In first branch upper A′ all0, low d′=v; in second upper all9, d′=10^u′+v+1. As long p>u′, each state has interior raw9 pair(s), hence actually nonpal; no safety assumption on H.

Literal high→low cap redistribution for u≥3: if units H equals units d=x, and leading digit d=9−x, move H units into start of comp D, shift comp D last into start of D, and D last into first of W. Then same literal integer with Htil=floor(H/10), Wtil=x·L+W,h−1,w+1,u−2, Dtil=(9−x)·10^(p−1)+floor(D/10), dtil=middle d digits. Its upper palindrome is (9−x)|A|(9−x), exact. No same-next shortcut used in this redistribution.

Exact separate same-folded rank+1 alias reducing both caps by one (w≥2,u≥1 unchanged): old ordinary q at low index i is H_i(high)+W_i(low) for i<w, H_i+d_(i−w) for w≤i<h, all9 for h≤i<w+p, and 18−d_s−d_(u−1−s) beyond w+p, with true center 18−2d_((u−1)/2) if u odd. Require old H units+d_lead=9 (old q_(h−1)=9). New p′=p+1,h′=h−1,w′=w−1, same d, arbitrary new padded pal A′, W′=W without first digit. H′ first w−1 digits unchanged; digit at i=w−1 equals H_i+W_lead−d_0; subsequent i=w..h−2 equals H_i+d_(i−w)−d_(i−w+1). Require all actual head digits valid, leading positive. This preserves every old q and true center, since new interior9 starts one earlier and ends same place; terminal index w′+p′=w+p unchanged. Thus same width and identical next.

Potential rank renewal: start h=w+u. Exactly two true G grow h by2 while w fixed, then literal redistribution gives h+1,w+1,u original, then rank+1 alias restores h,w,u original. If a finite cap graph contains positive cycle, original actual next of each macro equals next of new state, and every actual intermediate nonpal by raw9. This is a genuine possible recurrent mechanism if gates hold, not assumed closure.

Minimal exact check h=2,w=1,u=1: all9000 H true2 digits,W,d digits. Follow only exact valid cap map through at most two G (≤4F per gap; check gate immediately after second G and after any valid F before third G). Literal redistribution gate at h4 uses H units=d_last, d_lead+d_last=9. New d=middle digit; then Htil units+d_middle=9 and target second head digit Htil second + d_last−d_middle∈[0,9]. Output cap widths original and p+1. Complete graph:900 first-valid states,1081 total valid exact steps verified against actual integer reversal and nonpal at p=6;53 reach second G (none delayed after),0 pass first redistribution gate,0 rank edges, all9000 eventually invalid before third G, max4 valid clocks. No time/cap cutoff reached; no larger u/w scan. Scope only literal-valid branch plus specified redistribution/rank alias. Invalid-branch arithmetic and other rank strategies remain open.

Separate literal checks:2000 arbitrary valid redistribution cases,1397 variable complete rank aliases (1603 invalid digit choices rejected), all exact full raw/center/next. No finite Lychrel existence claim.

Independent root replay of b8528fd2b525aa02186c6263e25ba4c42c7a98f9 PASS. Scope minimal h2,w1 literal branches, general exact alias; no recurrence.