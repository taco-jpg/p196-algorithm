# R90 neutral insertion and pumping: bounded existing-API handoff

Status: source/API reuse assessment plus ten fixed-data boundary checks. No new Lean theorem or native acceptance. No width scan was extended; no artifact, cache, native, replay, workflow or ref action occurred.

## Main finding

PaperX07Renewal.pump_run and pump_numeric already prove generic arbitrary-block lifting with the growth delayed digit. A new general neutral insertion, automaton or pumping theorem would duplicate existing work.

Exact full public signatures, twelve proposed Row records, ten proposed Edge records, carry-state mappings and original acceptance metadata are in Git blob 68aa4365017d76e580333b21cef3cd00908c8cd6 (36,931 UTF-8 bytes, exact readback). The records specialize the two previously saved joint-DP base witnesses only. Each fixed edge satisfies the pure-JavaScript analogue of edgeCheck, TAccept and TargetShape. These are not Lean elaboration or acceptance claims.

A prospective specialization uses X=Y=[9,0] in the earliest G row, X=Y=[9,9] in all other row definitions, and bs=List.replicate n false. It composes only the five specified actual edges. This is a spatial-width family of fixed five-edge histories, not a repeatable temporal orbit.

## Source identities

Snapshot: 12dc1755e0a2c2ae3a585de7df88a44a18bb52bf.

| Source | Git blob |
|---|---|
| P196/PaperX07Renewal/Pump.lean | dd950ca40fbbf67d28ca2d0db7566be43f7c591c |
| P196/MultiCounterJunction/Transducer.lean | 4cd21259f4cc63c5324dc020ec58c8704c4263d9 |
| P196/PaperX07Predecessors/DecimalBridge.lean | 9c505aee9476fc1a1a0ac13ca3963c759b3c8fcd |
| registry.d/PaperX07Renewal.json | d5dd8004524e009d4fce98bb3a9aaaeb752a3cee |
| P196/N152CarrySeparation/NeutralRunInverse.lean | 9394114b2aa52e7be3defef1d190c6ed8853aa99 |
| P196/PaperSealFamilies/Insertion.lean | 7324d420e44a79bfbb8b0d79e26c92e012cf5d64 |
| docs/audit/active_integration_binding.json | 32645f0193535b44fa8d30066126dca676f86a0d |
| Foundation | 8a865176625283648a8a20dd2411ed77670eb0a2 |

Pump, Transducer, DecimalBridge and the registry were read at original verifier source55bc77544ec2d0e22f327e8c07747779175149b5 and are byte-identical to the snapshot sources.

The original active-integration record assigns PaperX07Renewal and MultiCounterJunction to full55: run51544169916/job159300110002/artifact17750762295, report SHA256 ec62f8e10642286aa63cb118c1d886b3f408488149d6b85bba559d0a5099a89a. All four verifier phases passed; zero fresh replays and6458 accepted prior keys are recorded. The original job failed only when its postprocessor compared differently ordered equal axiom sets. Data-only collector51547115599/job159309879444/artifact17752491294 succeeded; the audit rechecked exact-set equality and source/endpoint bindings.

The audit explicitly states that its retained reports do not include every original olean and trace. This lookup has not recovered exact per-module replay keys or seven-product custody for these generic APIs. Thus semantic reuse is established, while a future native packet still needs genuine original input custody. No original proof should be silently rebuilt from this source/report. The older NRI missing-cache limitation remains unchanged.

## Exact pumping API

pump_run consumes edgeCheck r r' c=true and any bs:List Bool, then returns:
TRun10 r.gamma (half r bs) (r'.L ++ (blocks r' bs ++ c.tailOut))
  ⟨0,r.gamma,r.gamma,false⟩ c.endState.

pump_numeric adds:
TAccept10 r.gamma r.mid c.centreOut c.endState true;
and complete targetWord shape equality for every inserted middle word.
Its conclusion is nonpalindromicity of val10(word r bs), and the ordinary numeric step equals val10(word r' bs).

targetShape_sound supplies the shape equality from the decidable TargetShape predicate. Here G is even-to-odd and all four NG edges are odd-to-odd; no odd-to-even overflow tail adjustment occurs.

These public declarations already cover the generic induction. Future work should supply literal records and a narrow actual-word adapter, not copy their proofs.

## Shared actual state mapping

TState=(a,h,z,e) means low carry at cut i, reflected high carry at cut W-i, previous reflected digit and witnessed digit-mismatch flag.

The DP uses pair code l+2*h. NRI uses state l h = if l=0 then h else3-h. Thus (1,0) is DP pair1 but NRI state3. Encoding conversion is mandatory.

The DP's stored initial G delay0 is an unused placeholder because its outer column uses a separate formula. TRun must start with z=gamma=1. After that first actual G column, both descriptions agree.

The G loop port is exactly (0,0,0,true). [9,0] preserves both carry bits and changes delayed digit0→9→0. For NG, PortEq ignores z but preserves a,h,e. A table may use z0 even when the literal prefix ends with another digit; that is precisely the accepted no-overflow PortEq case.

All ten saved prefixes already force e=true before insertion. This was checked from the full saved carry arrays, not assumed. Every source prefix and suffix is nonempty, and each prefix has positive first coefficient.

| Family | Base j | Cut | G port | NG pairs in forward order |
|---|---:|---:|---|---|
| mask10 |9|6|(0,0,0,true)|(0,1),(1,0),(0,1),(1,0)|
| mask21 |12|4|(0,0,0,true)|(1,0),(0,1),(0,1),(0,1)|

Each repeat adds two left coefficients and two reflected right coefficients: j rises by2 and full width by4. The candidate targets are j=9+2n,width31+4n and j=12+2n,width37+4n; G source widths are30+4n and36+4n.

At the G centre, a=h and target midpoint=2*z. At an NG centre with source coefficient c, (c+a)/10=h and target midpoint=2*((c+a)%10). These are exactly the accepted TAccept equations and Foundation folded-centre closures.

## Foundation-only route requested by root

The available accepted Foundation products already contain even_folded_trace_sound and odd_folded_trace_sound. They identify the real carry traces from source symmetry, actual low/high quotient recurrences and the centre match. The existing folded emission and delay lemmas then identify complete nextColumns joins. A narrowly supplied trace family can use these lemmas without reproving a general neutral grammar or encoding the862-state DP in Lean.

ReverseAddInverse.symmetric_value_injective is also public: bounded symmetric coefficient words of equal width and value agree at every active coefficient. A value-based adapter should reuse it rather than redo that proof. Existing PaperX07Predecessors.decimal_step_eq and decimal_orbit_eq relate the Agent120 and Lychrel196 ordinary operations. No new decimal-reversal compatibility proof is needed.

A numeric equality by itself is not yet a literal nextColumns equality: actual width, bounds, symmetry and complete finite joins must still be retained. No exact public list-val/DecimalDigits.value conversion was found in the two bounded name searches. If that representation conversion is used, isolate it as a local adapter rather than claim it is a new pumping principle.

## NRI scope

route_nines, route_append and route_to_actual already give arbitrary neutral-nine runs at mixed states1/3, preserving both actual exits and the full emitted word. They explain each NG loop.

replace_routes_in_window explicitly requires equal replacement lengths. Its four-nine variants exchange a same-length neutral block and a four-symbol rotation. They do not by themselves prove length-changing insertion, the G delayed-digit loop or joint five-row assembly.

PaperSealFamilies.neutral_insertion is for its Legal complementary-digit phase; it is less direct for the G period-two coefficient block. AgentN28PairedInsertion is explicitly paper/computed and supplies no accepted Lean endpoint.

## Qualifications and stronger actual-history requirements

The prospective spatial families would obstruct a universal exclusion based only on this five-edge history and the regularr6 target, even at arbitrarily large width. They do not establish actual196 membership, first-hit timing, an earlier all-low row, a temporal cycle or indefinite palindrome avoidance. The target p begins18, so p is not all-low.

ModEleven cc09 has source/API PASS2e64b70518469980726c304fe69a6541dbd0444a; joint-DP boundary semantics have peer PASSc21e0aa35dd7dd1dd2c0833b5c232ba34278e096. Neither is a new native or infinite-family proof. Current_gaps separately owns the actual-history timing/width lookup; its report678fdd99e89b906b53f04545f9af3d477d6688f3 states the accepted t−5 width bound raises j to at least17. This handoff has not independently re-reviewed that report. A larger minimum width alone cannot distinguish a successfully lifted repeat family.

## Execution record

Read-only source/registry/report/history comparisons and ten finite evaluations on two already stored base histories only. No new width sweep, inverse enumeration, theorem invocation, artifact/cache acquisition, workflow or ref mutation. Root's new family authorization is separate; this handoff records reuse before that source authoring.
