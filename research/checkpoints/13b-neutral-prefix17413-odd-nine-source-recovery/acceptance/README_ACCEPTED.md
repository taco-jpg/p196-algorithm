# Actual neutral LEFT odd-fourth / fifth-nine incoming-word necessity

For `LeftCaps228 P`, an independent root `k : Fin 3`, `2 <= v <= 8`, 和 arbitrary finite `T`, assume

```lean
P (76*k.val) = [17,4,13,2*v+1,9] ++ T
```

Let `s=(76*k.val+226)%228`. The same incoming padded word necessarily has the form

```lean
P (s+1) ++ [9,9] = [6,8,12,6,v,f] ++ F
```

where `F` is bounded,

```lean
exitCarry F.reverse (1-leftCarry (P (s+1)) (s+1)) = 1
```

和 `f=9` or `f=14 ∧ 6<=v`. This is a necessary relation involving the original incoming word 和 actual suffix carry. It does not exclude fifth coefficient9 or construct a cap.

The proof uses the accepted actual neutral75 prefix cut, neutral74 adjacent upper bound, 和 actual maximal-source impossibility. Both forward carries remain the physical `leftCarry` values. The same suffix is retained, including the final padding when the free tail is empty. Roots0/76/152 are independent, 和 the original226→227→0 closing pair is explicit. Width 和 tail remain arbitrary under the displayed prefix.

## Original verification 和 byte intake

Run51694669380, job159801301187, accepted head81695f60777cc765066c64de350868291e739475 passed all four unchanged official phases in115.337659205seconds. One selected new module received one fresh kernel replay. Both endpoints use exactly `propext`, `Classical.choice`, 和 `Quot.sound`.

Original artifact17812656883 was downloaded once:791,261bytes,146payloads. All original/extracted payloads,129 source pins,128 unchanged accepted parents, the609,632-byte object, its fresh replay key, 和 both report/log inventories were checked. The full original report, source closure 和 object are included. The independent final semantic binding is recorded in `PROOF.json`.

The workflow’s mathematical step 和 tooling regressions succeeded. Later maintenance failed because `tools/audit_checkpoints.py` was missing. The historical prelaunch label is retained separately from this actual acceptance evidence. No original query, accepted gate, control or model was repeated; the publisher made no runtime activation. P196 remains UNRESOLVED.
