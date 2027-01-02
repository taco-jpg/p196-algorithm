# Multiplicative stock requirement for immediate three-cap renewal

2027-01-02. Exact necessary whole-epoch bound, no assumed fixed calendar, no all-time trajectory. Providers [master cap arithmetic](../centered-nine-master-debt-contact-20270102/README.md), [immediate rebirth classification](../contact-immediate-rebirth-20270102/README.md), and [last-consumption calendars](../epoch-terminal-consumption-relay-20270102/README.md). We use the unrestricted actual physical equations and positive-time stock safety in those providers, not their finite controls.

Suppose one actual initial birth of the proposed family
```
Y(i,k,r)=(i+2)(i+k-9)k 9^(2r) (k+1)(i+k-9)(i+1),
1<=i<=7, 0<=k<=8, i+k>=9, r positive odd,
```
executes its original centered-nine epoch through first stock-free contact W, then immediately returns in one real step to another member Y(i',k',r') with r' positive odd. In particular the necessary last-consumption GFG or BFFFG calendared faces for large r' are allowed. No samefold replacement at an intermediate time is permitted.

**Claim:** necessarily
```
  7r <= 5r'  and  r'+1 <= 2r.
```
Consequently any repeated immediate return chain on these three-cap births must increase stock by at least a factor 7/5 per epoch (up to integer rounding), no fixed additive-rank or bounded-width increment scheme can close this architecture indefinitely, and the actual number of clocks grows without bound. This does NOT exclude a genuine multiplicative reset; it requires one.

## 1. Original width and stock ledger

Use F for a flat nonborrowing clock, B for a flat borrowing clock, G for actual growth, and write f,b,g for their counts through the old epoch's first contact W (exclude the final birth-producing step). The return's last step is F because Y starts in a digit >=3. By the exact immediate rebirth classification the old contact is a genuine growing exact exhaustion; all its old centered stock is consumed. Thus G costs one old nine, B costs two, F costs none:
```
  2r = g+2b.
```
Both birth cap lengths are 3 and width grows exactly one per actual G, so
```
  2r' = 2r+g,
  g=2(r'-r), b=2r-r'.
```
Odd r,r' force g divisible by four and b odd, hence b>=1. This alone gives r'+1<=2r.

## 2. Inner actual cap cooldown

Let q be the raw sum of the single mirrored cap pair immediately adjacent to the still-nonempty centered-nine stock. A B clock emits new innermost left digit9 and right digit8, so the new inner cap raw sum is exactly17.

As long as inner q>=10, the cap's low addition C+R_m(A) is >=10^m (its leading raw coefficient is q), so b_local=0: no borrowing event is possible. In this regime a true G appends right digit9 and high-cap units (q+1) mod10=q-9; the innermost cap raw therefore stays exactly q. A flat nonborrowing transition has inner low digit q+a-10 with actual incoming low carry a in {0,1} from the farther exterior, and high digit q+1-10 from the true center carry one, hence its new inner cap sum is 2q+a-19.

After a B, q=17. Even after the first nonborrow F one has q>=15, and after the second q>=11; any interleaved actual G while q>=10 preserves it. Therefore at least three nonborrow F clocks are needed before the next borrowing event (even a borrowing G), in particular before another B. The same requirement holds after the final B until the contact G: the actual immediate-birth classification demands the precontact inner cap raw be exactly9 in the nonborrow case or exactly0 in the borrow case. Neither can occur within the first two nonborrow flats after that B.

These are real cap pairs at the actual stock boundary, not padded centers. If stock were exhausted earlier it would contradict the stipulated final growing exact contact. Starting with no active cooldown, assign to every B itself and the first three subsequent nonborrow F clocks. They are disjoint for distinct B and lie within the old epoch. Thus
```
  total old flat clocks = f+b >= 4b.
```

## 3. Exterior head potential for all calendars

Let Q be the actual outer folded raw sum, always 1..18. Ordinary flat addition takes it to Q'=2Q+h with h the true binary high-side incoming carry. Actual growth gives Q'=1+(Q mod10) and requires Q>=9. Define P(Q)=floor(log2 Q) using the four cut thresholds 2,4,8,16. Flat increases P by at least1. Growth decreases it by at most3: for 9<=Q<=18 substitute Q'=1+(Q mod10); the finite inequality is exact. Consequently telescoping from birth to first contact:
```
  f+b <= 3g+P(Q_W)-P(Q_Y).
```
The source Y's outer raw Q_Y=2i+3>=5 has P>=2. The unique true flat predecessor of the target has outer raw Q_W=i'+1<=8, hence P<=3. Therefore f+b<=3g+1.

Combine with the inner cooldown: 4b<=3g+1. Since g is divisible by four, integrality implies 4b<=3g exactly. Substituting the true width/stock ledger gives
```
  4(2r-r') <= 6(r'-r)
  7r <= 5r'.
```
This proves necessity for arbitrary whole cap dynamics, including arbitrary multiple alternating runs of G/F/B and either allowed terminal calendar; no restriction on how long the old epoch lasts has been imposed.

## Formal and check status

`ImmediateBirthRankBudget.lean` is a standalone local and event-word arithmetic draft formalizing the exact head thresholds, actual inner high-pair arithmetic, F cooldown and G potential counts, and multiplicative inequality. The true whole-word master-table adaptation and return ledger are the paper proof above. Strict Lean 4.19 and official checker pending unless a later exact-blob receipt is supplied. The independent checker enumerates only the finite local head/carry arithmetic, not a trajectory or cap sweep.

The remaining positive problem is to construct a source-linked actual recurrence with r' in this multiplicative interval and exact reborn caps. A fixed small growth-clock macro cannot suffice; merely identifying larger spatial packets at the contact is also insufficient. No such recurrence has yet been constructed.
