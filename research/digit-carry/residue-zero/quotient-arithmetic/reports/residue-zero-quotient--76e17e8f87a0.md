# Residue-zero quotient arithmetic

For a positive decimal integer (n=9m), fix its actual decimal width (L). Write the zero-padded quotient digits least significant first as a list of lower digits (d), followed by the top digit (e). The usual subtraction (10m-m) has incoming borrow zero; let (b) be its list of outgoing borrows except the last. The width bound forces that last outgoing borrow to equal (e). Therefore, with reversed lower quotient (R=\operatorname{rev}_{L-1}(m\bmod10^{L-1})) and reversed borrow word (B),

[
\frac{\operatorname{rev}_{L}(n)}{9}=11B+e-R,
\qquad m'=m-R+11B+e.
]

The self-contained Lean proof establishes the digit range, exact generated quotient, and arithmetic identity over all widths. Independently replayed under Lean 4.19.0 and the official kernel checker; only standard axioms. This is an exact reformulation, not a nonpalindrome theorem.

## Pure periodic period-three test

The separate JSON packet contains an executable finite graph experiment for **pure**, uncapped period-three quotient digit pairs obtained from the homogeneous cyclic raw bodies ([a,9,18-a]), with real quotient top digit and actual center conditions. The body generator has 918 reachable states; 588 lie in its live core. Requiring the exact true head and terminal conditions gives 142 initial states, 168 states total, and 142 directed edges. The recurrent core is empty. Every generated full edge additionally checks exact integer reverse-and-add at two repetition lengths.

The graph is an exact arithmetic diagnostic for this specified pure-periodic architecture, not a proof against general periodic collars, nonperiodic quotient words, or all residue-zero seeds. It does not prove decimal Lychrel existence or nonexistence.

To replay the JSON through Node.js, read the packet, concatenate its `bodySource` and `source` and rerun their graph functions; the saved graph contains the roots, all graph edges, and empty live core.

```js
const packet = require('./PurePeriodicGraph.json');
const rebuilt = eval(packet.bodySource + '\n' + packet.source + '\n' +
  'let seeds=Array.from({length:9},(_,a)=>seedFromRaw([a,9,18-a])).flat();' +
  'let body=graph(seeds); fullGraph(body.live.map(i=>body.nodes[i]))');
if(JSON.stringify(rebuilt)!==JSON.stringify(packet.result)) throw Error('replay mismatch');
console.log(rebuilt.nodes.length,rebuilt.roots.length,rebuilt.live.length);
```
Expected output: `168 142 0`.
