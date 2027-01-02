# Complete literal centered-nine stock law and necessary large-stock rebirth (2027-01-01)

Status: unrestricted paper derivation and executed original integer controls, not Lean-verified or an existence proof. Original definitions unchanged. Read main affine-run-existence-20261231/README.md blob 66ad84aefb47ecf4e51fba825def85b58aa57e96, nonuniform-alternating-packet-contact-20270101/README.md blob 30d17fcd813c5b848c12db9bc0f1f7fb727170ee, Foundations/LychrelDigitSums.lean blob 8a865176625283648a8a20dd2411ed77670eb0a2, recent commits e0774f7347e9a91e6b04f56a5fadf89e7ba0963a, 5f431e41585b9ec14e409434c4c98ddefe7047e2 and related centered-nine research fba411e82b843938fc958403541241eb31b10a90, 2fdb804333ff6c693943ebc484a1b75ac44992dc, e3a6d9e5907c0e6daa04b668ce86de0649654f40, 1b465d9d1ec904ac91cb3d470b593e2c79027247. Stock here means LITERAL centered digits9 (raw18 pairs), not folded raw9. Repository-wide novelty not certified.

## Exact disjoint law

For any positive n of true width w, use units-first digits d_i, raw symmetric q_i=d_i+d_(w-1-i), carry c_0=0, c_(i+1)=floor((q_i+c_i)/10), output e_i=q_i+c_i-10c_(i+1). Physical growth g=c_w in {0,1}, appending leading1 if g=1. Let r be maximal length of a literal contiguous all-nine interval centered at the actual midpoint (w-1)/2, or 0 when none exists. Next stock r' satisfies:

* r>0: h=(w-r)/2, v=c_h. G gives r'=r-1; F with v=1 gives r'=r; F with v=0 gives r'=max(0,r-2).
* r=0, w even: let L be maximal length of a centered raw constant-nine interval, or0. If L>0 and c_((w-L)/2)=0 then r'=L-g; otherwise0.
* r=0, w odd: m=(w-1)/2. If d_m=4 and c_m=1, F gives r'=1; G gives2 precisely when m>=1 and q_(m+1)=9, otherwise0. In all other odd cases r'=0.

In particular every birth of length >=3 requires an even-width predecessor with centered complementary raw9 and incoming carry0.

## Unrestricted proof

Positive stock: interval [h,w-1-h] has raw18 throughout. Any immediately adjacent outer raw value s is <18 by maximality and symmetry. Incoming v=1 emits all9; v=0 emits8 then r-1 nines. With v=1, the low-side neighbor cannot emit9 (would require s+c_(h-1)=19). The high-side neighbor receives1 and emits9 only if s=8; that forces v=0 on the symmetric low side. For F midpoint is unchanged, giving r or max(0,r-2). For G midpoint shifts +1/2 toward MSD in units-first coordinates: [h+1,w-1-h] is centered and all9. It cannot extend on low side if v=0, or high side if v=1, by the preceding observations. Thus r-1 exactly, including r=1 (empty interval). If h=0 all digits9, v=0 and g=1, and directly r-1 is exact including w=1.

Zero stock, even width: innermost raw pair has common q. For q<=8 its low copy resets carry0 and the high digit is q, not9. For q>=10 high digit is q-9, equal9 only when q=18, excluded by zero stock. For q=9 both copies emit9 iff incoming0. This decides G's new center (high copy) or F's new pair. A maximal raw9 interval of length L with incoming0 emits all9. High neighbor if present has q!=9 and incoming0, so cannot emit9; otherwise numeral boundary or appended1 gives the obstruction. F yields L exactly, G L-1. Incoming1 yields all0, neither center can be9.

Zero stock, odd width: actual center d_m!=9. Its output e_m is9 iff 2*d_m+c_m=9 (19 would need d_m=9), i.e. d_m=4,c_m=1. Both F and G require e_m=9 for nonempty centered stock. Outgoing carry is0. In F the adjacent symmetric pair cannot both emit9: the low neighbor must emit9 with outgoing1, forcing raw18 and incoming1; its high copy receives0 from center and emits8. Hence F gives1. In G center pair is e_m=9 and e_(m+1), which receives0 and emits9 iff raw neighbor is9 (if absent appended1 cannot supply9). Its low copy must have outgoing1 into center and therefore incoming1, emitting0 and preventing any extension. Thus G gives2 or0. These are actual center and physical carry cases.

## Consequence for previous sparse-factor bridge

Within positive-stock episodes r never increases; each G consumes exactly1. Starting r0, stock cannot persist through r0 growth clocks. It cannot persist forever, since n increases strictly and so cannot remain at bounded width. Quantitatively, before exhaustion h<=h0+r0-1 with h0=(w0-r0)/2: each G increases h by1, and each F loss of2 increases h by1. A constant-positive-r plateau has constant width and h. Reversal is at least 9*10^(w-1-h), from the source nine at index h; the plateau must exit within ceil(10^(h+1)/9) clocks. There are at most r0 such plateaus. Thus a loose finite exhaustion bound is r0*ceil(10^(h0+r0)/9).

Previous exact 15-clock bridge ends at N=11*10^7*(10^(2S+6)-1), S=K+J>=2. Put b=2S+6. Exact literal word is 10|9^(b-2)|89|0^7, width b+9, maximal centered stock b-9=2S-3 (h=9). An alternating packet source with at least S centered raw18 pairs has literal stock >=2S. Any return from N to such a same-or-larger-stock source necessarily passes r=0 and subsequently has a birth from an even-width predecessor with incoming carry0 and a centered raw9 interval of length >=2S (>=2S+2 if birth is G by parity). This is a necessary contact cut, not a prohibition of post-exhaustion births. Merely continuing the same literal centered stock cannot close the renewal.

## Verification

audit.py (commit c75d7282bdf398284af95377ae2c04779b0c42ae) executed with literal Python reverse/add and independently computed exact carry prediction: 124020 controls passed. All positive n<=100000, 20000 capped stocks, 100 all-nine widths, 3920 arbitrary complementary interiors with even or center4. Positive-stock F0 7488, F1 5534, G0 7296, G1 8964; even zero-stock 10960; odd center4 5528; other odd 78250. Regression tests support the unbounded paper proof, not kernel certification. Neither lean nor lake available locally. Serotine not used; no agents displaced.

Next decisive obligation: construct a genuine stock-free contact trajectory reaching the even complementary centered raw9 chamber with incoming carry0 and length >=2S, then prove the literal birth returns to an alternating packet cap or another closed chamber, all-time safe. No such trajectory or all-time certificate obtained.
