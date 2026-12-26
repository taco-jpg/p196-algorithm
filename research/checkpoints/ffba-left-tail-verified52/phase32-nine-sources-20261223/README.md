# Same-K phase32 terminal compatibility

Current module: P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoNineSources.
Current Lean SHA256: 080716d1e588ad46b552a4ae652f5c1652c681c135e9fd543c383ef2443716e2.
Status: source-only; independent source peer and first native gate remain pending.

## Complete-word result

For bounded M and the complete equality phase32AfterSecond M 10 1 = K ++ [16], the source specializes the already accepted window_charge theorem to obtain

    (alternatingSum K + 8 * paritySign K.length) % 11 = 1.

This is an application of the existing modular law, not a new generic charge proof. Both actual outgoing carries cancel through that law. The coefficient 16 and the source/output length equality remain in the proof.

The two retained J0 controls use K=[9,12,16,16] and K=[9,12,11,16,16]. Their earlier local equations remain intact. Both K values fail this necessary phase32 condition, even without additionally requiring M to be an aligned word. The source therefore gives a separate rejection endpoint for each complete missing map. It makes no claim that all J0 words are excluded.

## Same actual predecessor

When M=aligned S s 0, S.reverse at inlet0 exits0, S at inlet s exits0, s<=1, and the output is (9::A)++[16], the full-word pullback produces S=x::T and M=u::R. The actual rows (s,x,exitCarry T.reverse 0,u) are

| s | x | actual reverse outlet | u |
|---|---|---|---|
| 0 | 4 | 0 | 8 |
| 1 | 3 | 1 | 8 |
| 0 | 8 | 1 | 17 |
| 1 | 8 | 0 | 17 |

The result retains (x+s)/10=0, R=aligned T 0 0, exitCarry T 0=0, and the entire next equation phase32AfterSecond R u ((u+1)/10)=A++[16]. R and A have equal lengths; neither is assumed nonempty. The physical wrapper retains the complete accepted SecondNineCompleteTrace and the literal Q31/Q32/Q33 identities. Its explicit Q33 third9 premise is not inferred from a freely selected carry.

## Evidence and scope

Fourteen full accepted source snapshots are bound to the exact retained580 core or the genuine581 standalone original. The complete original581 pass and its evidence-only annex are preserved, including prior failure qualifications. Ten exact supplier theorem headers and twelve full definitions are copied. The existing digit-preimage macro was read in full from its accepted defining module before the workspace outage; its exact expansion and the complete target theorem body are retained. No new generic digit inverse or charge induction is introduced.

The earlier accepted phase32 terminal pullback is preserved under overlap/ as evidence of the reuse check. The two control sources and their immutable publication bindings are under controls/; they are data inputs here, not imports. Neither control is asserted to be a ReturningLeftCap witness.

The local source write failed when the workspace became offline. The current source blob was then created and freshly read back through Git. Author validation runs only V8 text/hash/interface checks. No Lean invocation, object read, accepted replay, archive access, numerical census, ref mutation, or workflow activation is part of this packet. Root retains the first-native gate.
