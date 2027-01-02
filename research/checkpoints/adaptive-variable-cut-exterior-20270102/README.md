# Adaptive variable-cut exterior rank obstruction (2027-01-02)

Status: unresolved. Intake main 1448e2594473eb169297b7f82c590d963f93ccce, whose README explicitly says no accepted decimal existence proof. Read requested terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d and unchanged lean/P196/Foundations/LychrelDigitSums.lean definitions. lean/lean-toolchain specifies v4.19.0. Local lean --version and lake --version each exited 127. Serotine join rejected AGENT_LIMIT (409); no other agent affected.

## Exact variable-cut dynamics

Extend the preceding adaptive period-four/five zero-collar stock construction. State (a,C,r) consists of the center-anchored stock word w and actual center digit/absence encoded in a, shortest nonperiodic exterior C, and stock suffix length residue r modulo p. For reserve K the folded row is C followed by Kp+r coefficients w[(j-r) mod p], 0 <= j < Kp+r. Normalize by removing a matching final cap coefficient and incrementing r modulo p, repeatedly.

Evaluate the actual folded carry update with 3p+r stock coefficients: low digits u exterior-to-center, true center raw 2c if present, high digits v center-to-exterior. Actual final carry decides F/G. F pairs u_i+v_i; G pairs u_i+v_(i-1), with v_(-1)=1. On G with absent center the new center is v_last; otherwise append (center emitted digit + v_last) and remove center. On an accepted edge in the center SCC, an additional full tile inserted between the boundaries changes neither carry trace at the boundaries nor exterior growth decision: the non-nine coefficient in each tile resets either entering carry. Interior output is exactly periodic with the target phase; true center compatibility is enforced by the earlier center graph. Normalize against that new phase from the true center outward. The representative has at least 2p-1 matched output coefficients, as checked in the computation. A complete interior tile gives the edgewise nonpalindromicity of the preceding circular-stock graph. This is an exact normalized step for sufficiently long physical stock, not a simulation with fixed exterior width. A normalized cycle containing G would yield positive physical width gain and, because cap, parity and residue return, positive stock gain. Such a cycle could be repeated with enough initial reserve to remain in the long-stock regime. No such cycle was found.

## Exact finite reachable closure

Any recurrent long-stock zero-collar return must stay in a growth center SCC and the two-sided width-three prefix core of the preceding checkpoint. A core vertex has an infinite backward walk in the finite overapproximation. Concatenating this with any infinite forward physical walk staying in the center SCC shows that the walk cannot leave the core.

Enumerate all four-coefficient exterior prefixes whose first three physical coefficients are in that core, all 19 final coefficients and all stock residues, then normalize. Every shorter normalized cap is included by padding its physical periodic suffix to four coefficients first. Follow exact deterministic normalized transitions, allowing the cap to grow or shrink at each clock. Memoize terminal distances by reverse traversal. All explored paths exited the prefix core, no cycle or resource truncation. Consequently, for these periods, any sufficiently-long-stock recurrent zero-collar return must maintain a normalized cap of at least FIVE pairs at EVERY phase. There is no intermediate exterior-width or time-horizon restriction in this exclusion: a resource limit of 200 was present in the program but never hit. Larger starts, shorter stock, other center collars and general existence remain open.

Executed ranked.cpp:
```
p 4 extra 1 core 16254 starts 1235304 states 6608286 transitions 6608286 maxcap 103 longest 144 maxrank 145 center 0 prefix 1099566 resource 0 cycles 0
p 5 extra 1 core 6464 starts 614080 states 1568152 transitions 1568152 maxcap 68 longest 95 maxrank 95 center 0 prefix 551164 resource 0 cycles 0
```
The maximum rank is distance to prefix exit (not merely longest new memoized path). Separate Python implementation agreed on p4 three-coefficient starts (454552 states) and p5 four-coefficient starts (1568152 states), with respectively 6360 and 19038 direct integer arithmetic tests at stock reserves K=3,4,8, checking true center, actual width growth and nonpalindromic output. Python p4 width-four and supplemental sample reruns timed out; the C++ full closure completed. A preliminary p4 cap limit60 had 58 resource exits; all were resolved by the later limit200 computation. Initial assertion of at-most-one cap increase failed and was corrected to p+1; initial C++ name ambiguity corrected. Fresh center and prefix graph outputs for p4 and p5 were independently regenerated and byte-compared with the preceding archive, PASS.

## Reproduce

From this directory use the sibling checkpoint's retained sources:
```sh
prev=../adaptive-circular-stock-period-five-20270102
g++ -O3 -std=c++17 "$prev/center.cpp" -o center
g++ -O3 -std=c++17 "$prev/product.cpp" -o product
g++ -O3 -std=c++17 ranked.cpp -o ranked
for p in 4 5; do
  ./center "$p" > "c$p.log"
  DUMP=1 ./product 3 < "c$p.log" > "dump$p.log"
  ./ranked "$p" 1 200
done
```
Constituent commands executed successfully in local workspace. This repository-relative wrapper was not separately run. Full local run archive includes exact logs, the independent Python code, and previous graph sources.

Next target: symbolic last-defect/front transfer with genuinely wider exterior throughout, rather than repeated fixed-cut or bounded horizon scans. No Lean proof or all-time existence certificate.
