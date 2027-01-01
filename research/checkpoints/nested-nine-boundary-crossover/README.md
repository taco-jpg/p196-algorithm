# Nested nine boundary crossover

Exact original 24-clock backwards selectors at the small-nine boundary of the nested timer. The source may have a changed collar, not the standard repeated N frame. For any stock vector with nine lengths at least 3 and other lengths at least 1, each nine of length 3, 4, or 5 uses the indicated new finite patch; the other stocks use the previously exact split-12 singleton edits.

All four patches are independent in space, preserving the original complete head and true terminal through both halves. The second and fourth have complementary local histories. The physical width of the predecessor is exactly six smaller. A fixed odd folded coefficient before the first patch proves every realization is nonpalindromic on all 24 clocks. There is identical folded target, and one further original reverse-add gives identical numeric successor for any realization of that target.

Independent original full-word replay: 86 parameter vectors (81 simultaneous patch combinations and mixed tests), 935,040 carry columns. No Lean theorem or recurrent class claimed. In particular selected nine lengths 0,1,2 are not covered by this patch construction.

`boundary-packet.json` includes source reference rows, all twelve local paths, buildSource/verifySource, and four literal sample receipts. To reconstruct one family member:

```js
const P = require("./boundary-packet.json");
const build = eval("(" + P.buildSource + ")");
const verify = eval("(" + P.verifySource + ")");
const rows = build(P, [3,1,4,1,5,1,3,1]);
if (!rows || !verify(rows)) throw Error("physical replay failed");
```

The open task is to continue the width-decreasing ancestry through the altered collar, not just repeat the original protected macro.