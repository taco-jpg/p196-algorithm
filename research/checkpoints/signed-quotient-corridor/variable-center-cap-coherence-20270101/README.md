# Variable-center whole-word cap coherence: projected cycles eliminated

2027-01-01 UTC. Scope: exact original decimal reverse-and-add, independent global constructive lane. No existence proof, no new kernel-checked theorem. Read global-binary-carry-nonclosure-20270101.md, global-folded-language-20270101, global-cap-transducer-20270101 and recent main through ea7f12e09d41dca8d1dc588cf63e050dc7888e16. Current public references still describe existence as open.

## 1. Remove the fixed actual center assumption

The preceding global-cap-transducer checkpoint excludes all-length fixed-cap-length renewal with a FIXED center under seven cap-letter relations. This iteration allows the true center digit to change on each eight-clock macro, preserving only parity (four growths). The full cap remains arbitrary finite length. The intended constructive family is original GFGFGFGF, the same verified strict-GF head, a preserved whole prefix extended by two pair sums per macro, and a cap of unchanged length transformed by one of seven relations, which can change each macro. The actual center is part of the state. This is not a local wall or bounded-cap search.

Use the exact previous carry transducer (low carry, backward high carry, delayed physical high digit on growth for each of eight layers), with the same 19,984 reachable prefix subsets, 1,094 cyclic vertices and 1,206 internal two-letter extension paths. For a cap word W, FIFO imposes the two added prefix letters followed by the transformed cap W'. At the terminal, expand actual remaining symmetric sums and the real doubled center, run physical normalization at all eight clocks, check every backwards high carry, append delayed high digit on each growth, refold. Accept any output center of the same parity, rather than requiring equality. Store a 101-bit relation: bit 0 even->even; bit 1+10*i+j odd actual center digit i->j. The terminal FIFO check is unchanged. Backward OR propagation of these masks computes exact existential input/output center pairs for every cap-length language. Every accepted path has genuine finite width and true ends; conversely a genuine renewal yields an accepted path. State keys exact, no hash-only equality. The initial prefix and all eight heads are the same as prior source.

Modes 0 identity, 1 complement 18-x, 2 swap aliases differing by 10 (fix9), 3 swap 0..8 with 9..17 (fix18), 4 swap 1..9 with 10..18 (fix0), 5 double mod9 residue within each of 0..8 and 9..17 (fix18), 6 arbitrary per-position output alias mod9. Mode is fixed for the whole cap in one macro; may change next macro.

## 2. Complete arbitrary-length variable-center traversals

|Mode|Reachable NFA states|Arcs|Terminal states|Coaccessible|Nonempty prefix paths|Center-labelled records|
|---|---:|---:|---:|---:|---:|---:|
|0|6269070|7041090|1038|10830|456|7808|
|1|5334816|5903852|910|6942|412|6450|
|2|5803778|6372894|908|8014|430|22626|
|3|5622145|6245989|887|7577|447|4987|
|4|5622145|6245989|887|7577|447|4987|
|5|5443918|6022498|870|6692|362|12948|
|6|13855624|33010514|8900|297402|870|28082|

Each individual projection has zero sink-deletion survivors even with the changing center. But the union is genuinely different from fixed-center: 54,264 distinct records, 11,184 incident vertices; 200 vertices survive, forming exactly two SCCs of 100 vertices and 497 internal edges each. Each SCC projects to a directed ten-macro prefix cycle, all ten odd center digits present at every prefix vertex. Both consume exactly twenty pair sums of total 180 per cycle. No even-center survivor. This is only a necessary projection, not a genuine finite seed: one cap witness per edge need not be coherent across edges.

## 3. Exact whole-word compatibility kills BOTH mixed-mode projected cycles

For the first SCC the mandatory successive prefix extensions are 2342 -> 2620 -> 2895, adding (3,18) then (1,2). For the second they are 3937 -> 4347 -> 1587, adding (15,0) then (17,16). Within the respective SCCs, the first edge permits only modes 2 and 5; the next permits only 0,1,2,3,4,6. The first edge's output cap is the deterministic letterwise image sigma(W) in either mode 2 or mode 5. Rebuild the complete NFA for these four edges, compute coaccessible states (allowing any genuine terminal), and serialize exact input labels and terminal center pairs. Intersect the first input language with the second input language pulled back by sigma, with the intermediate center matched. Product starts are the Cartesian product of first/second live starts. On first input letter x advance first NFA by x and second by sigma(x); accept only when their terminal pairs share the actual intermediate center. This is exact for arbitrary finite word length, including empty cap.

All 24 products exhausted: 2 cycles x 2 first modes x 6 second modes. Every product has only 1 or 2 reachable states, ZERO arcs and ZERO matching terminal triples. Stronger transparent explanation from the same coaccessible-language results:
- First SCC: the first cap must start with 1 in mode2, or 10 in mode5; in both cases the transformed cap starts 11. The next cap must start in {1,10,14} over all six permitted modes. No intersection.
- Second SCC: first cap starts 17 in mode2, or 8 in mode5; both transformed caps start 7. Next cap must start in {4,8,17}. No intersection.
- Empty cap is excluded at every relevant start by actual terminal checks.

Therefore no infinite coherent cap path can stay in either projected SCC. Every infinite path in the finite projection would eventually remain in one cyclic SCC, visiting its mandatory incompatible pair of extensions. Removing the two first edges from the union projection gives a DAG (verified, longest remaining path 32). This is an all-cap-length exclusion of mixed modes with variable actual center, **not** a bound of 32 on arbitrary finite trajectories (a finite path could take a removed edge then leave the SCC), nor a theorem about other head calendars or arbitrary cap changes.

## 4. Reproduction and receipts

From this directory:
g++ -O3 -std=c++17 variable_center.cpp -o variable_center
g++ -O3 -std=c++17 bottleneck.cpp -o bottleneck
for m in 0 1 2 3 4 5 6; do ./variable_center 18000000 "$m" > "mode$m.log" 2>&1; done
for m in 0 1 2 3 4 5 6; do ./bottleneck 16000000 "$m" > "bottleneck$m.log" 2>&1; done
python compatibility.py
python union_verify.py

The last script uses networkx. All four published source blobs match the executed sources: variable_center.cpp 819ddc3c657d5f42dc35a96a54159898ea64e9a5; bottleneck.cpp a23751ba780f7d744e6dbe290753885b8836b916; compatibility.py 23dac0b62cb6adb5642358e6988d9a9f288eeec1; union_verify.py e1d2c5e9602c90bfd984cd0e057762e9396d209f. Source SHA256s respectively 52850789c1928f21032f9ff7a4c3b775264866ad444ab06e702f7474dad01747, 4f68575ef202061dfcc40efec133291ddcfba3ecb3109b0556a98bf75bad5a05, 343dac7e3eaffb60d488ec31466bd5e9caec2f177eb608633ef650abed1e1482, 0b4230eb36ccfd1b8c7334e7fb24d596d1d9a301599feff8df7148a89a233248.

Completed mode log SHA256s:
0 471f3d877d680b7660e5e950fd0e1018cad2adcca4e357339b1d5e0eb4fa49e4
1 eed112581bacaeba67888f149ade4ead3d4a7939f2eadc675b9930075df72d93
2 a4636ed7d086d30d6956c5fe169fca95de78c728d88ac00d89c5e17e65f1ab6f
3 5a52e9b5c6f2fd39e954e9e01a7d76fe853b8cf9d49f4e980ce17598ae01bca3
4 50a7264dfc6fc9fa9fd21b7230fd5ee6cb559b0dc651a3c760ec8283de611e25
5 c2ca03cd5bcc6d5034d6df9a8b8af9da5c34d039d9d120a2bb6a3c9cffd898c0
6 3badc7faba2349098c21338ad5f3bf7371e56abd98590c94343dd62972df8812
The restricted bottleneck graphs for modes 0..6 had respectively 1,808,600; 404,612; 2,959,704; 1,606,053; 1,606,053; 2,334,462; 4,603,220 states, all complete. Coaccessible counts 4648,458,4374,3165,3165,3060,106522. compatibility.json SHA256 ca5bfc191c8609f17473e7da69396fdc8061b1208b98495aa0ccc64af683b3ad. union_verify.py printed PASS union variable-center obstruction; residual DAG longest path 32.

Mode8 arbitrary high/low class hit the 18,000,000-state cap, no conclusion. Mode7 not retried. Future constructive direction: permit cap-length change (prefix absorbs one or three pairs instead of exactly two), or a genuine position-changing class-word transport. Pairwise language coherence must be enforced rather than trusting a projected cycle. No finite Lychrel seed found, no Lean executable in runtime, no new kernel-accepted result, no Work/Codex or paid credits. The finite-state obstruction is exact in its stated scope but has not been formalized in Lean.
