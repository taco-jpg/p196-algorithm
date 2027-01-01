# All-period synchronized cap synthesis by bisimulation (2027-01-01)

**OPEN. No decimal seed or Lean proof.** Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 still says unresolved. Required free-calendar-periodic-quotient-20261231 README and preceding free-calendar-bidirectional-mixed-20270101 README read. Unlike the preceding enumeration of 337 simple product calendars, the construction below keeps arbitrary closed temporal walks, including mixed nonsimple walks, without choosing a temporal period.

## Constructive reduction

Use the preceding genuine opposite-nine stock architecture Q_t(k) = head_t ++ 9^k ++ cap_t ++ 9^k ++ reverse(head_t). The head has fixed positive width w, its first coefficient is positive, and the canonical cap is symmetric with at most K ordinary pairs and an optional even true center. Leading 9 pairs are assigned to stock. An empty even cap cannot meet opposite carries because every 9 preserves its incoming carry. The cap's first non-nine coefficient (or the true even center) determines p: p=1 iff it is less than 9. Normalize the cap with incoming p and require outgoing 1-p. Append the actual adjacent stock emission 9p on a growth clock. Refold emitted digits, strip leading 9 pairs, and retain the true center. This is the exact cap graph from the preceding checkpoint.

Start a temporal edge at exterior port (l,h,d)=(0,g,g) with its cap edge labels (g,p). In a spatial lift, append coefficient x to source and y to destination. Choose v in {0,1}, define (u,A)=divmod(x+l,10), B=x+v-10h, require B in 0..9. Then y=A+B on flat, y=A+d on growth; next cut port is (u,v,0) on flat and (u,v,B) on growth. At the first lift restrict both x and y to 1..18, then 0..18 thereafter. At a complete stock cut require (l,h,d)=(p,1-p,9p*g). These exact equations are the previous exterior equations, now lifted over the entire temporal graph, not over fixed calendars. Retain only internal edges of SCCs with a growth edge: every growing closed walk lies in such an SCC. This trimming preserves every growing temporal walk needed for the construction.

## Exact cyclic-language compression (paper argument)

Label each edge by the complete tuple (g,p,l,h,d). The reserve increment need not be a label: the actual cap state sequence recovers it from the length equation. Refine the vertex partition until any two members of a class have identical sets of (edge label,destination class). This strong forward bisimulation preserves periodic closed-walk labels up to repetition. For a quotient closed walk with word W, every representative of its starting class has a lift of W ending in that class. Repeating W induces a finite class-to-itself walk; some representative repeats at a lap boundary. The segment between repeats is a genuine closed walk labeled W^m for finite m>=1. Backward bisimulation has the same property by reversing edges and words. The code alternates these compressions and verifies the defining outgoing-set equalities for every vertex.

Spatial lifting commutes with this cyclic-language equivalence up to repetition: for a quotient product walk, repeat its complete sequence of appended coefficients along with the lifted port word. All local equations depend only on that coefficient sequence and the labels of the parent temporal edges, so the repeated lift is valid. Induction through the finite sequence of compressions and column lifts gives a genuine full cycle from any growing joined quotient cycle. A concrete cycle extractor would need to retain/replay partition maps; no candidate requiring this was found. Conversely every genuine cycle projects through all lifts, quotients and SCC trimming. Thus an empty growing graph at width w excludes not just that width but all larger widths for the same bounded cap architecture.

For a lifted joined cycle, let T be its actual period and G=sum g>0. The cap length equation is L_next=L+g-2r; hence sum r=G/2>0. The nonnegative stock reserve can be chosen large enough for all prefix deficits and then grows at each lap. All phases are genuine physical coefficient rows with real true centers. Stock supplies a 9 outside {0,11}; p=1 forces a high coefficient somewhere in the head (a low carry must be generated from exterior carry 0), p=0 forces a high cap coefficient. The original palindrome criterion in the required checkpoint gives nonBad rows. Realize the first symmetric coefficients as decimal digits with a positive first digit and take the first ordinary image as the seed. Uniform stock pumping and induction then give all-time avoidance. This is a conditional constructive argument, not an established existence instance.

## Executed results

K=1: initial 208 vertices, 234 edges; no growing SCC even before the first head lift.

K=2: initial 3970 vertices, 4518 edges; compressed 456/652. Width 1: 8030/11480 raw, 12/16 live, no join. Width 2: 218/304 raw, zero live vertices. Thus every temporal period and every positive fixed exterior width excluded for canonical cap K<=2, within this opposite-nine architecture. Computational census, not Lean-certified.

K=3: initial 75448/85912; compressed 5866/7918. All widths 1 through 9 completed the growing-SCC and stock-join tests.

| head width | raw vertices | raw edges | live vertices | live edges | compressed vertices | stock joins |
|---:|---:|---:|---:|---:|---:|---:|
|1|102802|138714|2190|3364|2072|0|
|2|37600|60458|2608|3962|2596|0|
|3|47170|74974|750|1226|694|0|
|4|12688|21166|1366|2312|1200|0|
|5|22108|37620|1916|3150|1714|0|
|6|31756|52174|4650|7656|4120|0|
|7|76132|125590|10480|17560|9118|0|
|8|169118|282682|37234|62892|32362|0|
|9|602578|1014562|102176|172512|interrupted|0|

Width 9 compression was interrupted after the join test; no wider conclusion. Separate uncompressed controls reached width 8 with no joins. The K=3 result includes all temporal multiples and nonsimple mixed calendars for the examined exterior widths. It does NOT resolve the preceding 168 specific calendars for arbitrary exterior width, nor exclude variable exterior width, other stock words, or larger caps.

Independent whole-integer controls on 100000 sampled inputs (seed 196): 93729 physical head transitions and 22972 full joined stock/true-center transitions checked against actual decimal reverse-and-add, all passed. These checks are finite computational controls, not the all-time proof.

## Reproduction

Python 3, from this directory:

    python search.py 1 16 1500000
    python search.py 2 16 1500000
    python search.py 3 16 1500000
    python controls_new.py

The K=3 execution was interrupted by the runtime limit after width 9. Exact executed source blobs, read back on main:
- search.py: 5e7940d10f345adab41a9506fdbf585b5fa268c0
- controls_new.py: f477aaef0b37e4f616c152037923fbd45b818090

No Lean/Lake binary available locally. Serotine status authenticated but exposed no free registration capacity; no registration attempted and no other agents disturbed.

Next constructive direction: lift the exact temporal graph from both spatial boundaries (or minimize its all-path language via subset construction), retaining cyclic lifts and recovering physical digits from any joined quotient cycle. Increase K beyond 3 rather than restarting fixed-period enumeration. A joined growing cycle would require actual full witness extraction and original Lean verification before claiming existence.
