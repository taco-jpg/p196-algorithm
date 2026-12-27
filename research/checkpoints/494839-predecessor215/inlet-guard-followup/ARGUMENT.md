# Actual phase53 inlet and temporal carry guards

The fixed21/97 packet is unchanged. This separate source has13 complete declarations and8 prints, with193 passing author source/API checks. It has no numerical result, finite enumeration, original query, native invocation, or claim that a pending supplier is compiled.

## Existing accepted supplier

OuterThird53Ports.caps_high_port_history, exact source b6669be996625336cbc19895cd15823760ab403b, applies to the same capsB width rows, width>=3 and k:Fin3. Its conclusion is CarryHistory z u v w, where z is the actual phase53 third coefficient and u,v,w are the actual depth-three highCarry values at physical53,55,56 plus the same base. Complete declaration/type/body evidence and accepted-original source/object records are retained.

For the relevant families, this existing relation gives:
- z=4: u=1 and v=0.
- z=5: v=u and (u=1 implies w=0).
- z=7: u=0 and v=1.

## Actual depth conversion

For any actual row at t<240 with width>=5, caps_depth3Of5_eq proves
```lean
depth3Of5 ((rows.getD t []).take 5)
  (highCarry t (rows.getD t []) 5) =
  highCarry t (rows.getD t []) 3
```
with
```lean
depth3Of5 q c = (q.getD 3 0 + (q.getD 4 0 + c)/10)/10.
```
The proof uses the accepted normalization identity twice on the same row. It never equates depth-three and depth-five carries.

caps_sourceInlet53B, caps_history55B and caps_history56B require only the same caps/base disjunction and width>=5. The temporal endpoints explicitly retain the phase53 row and its actual depth-five inlet; their current row carries belong separately to phases55 and56.

caps_nine_nine_inlet proves that the SAME actual phase53 prefix [12,10,4,9,9] forces highCarry at depth5 to1. Its upper bound is read from the full actual edge and edge_partial_prefix. No new trajectory is classified.

## Safe preparation interface

A future context-sensitive finite certificate may preserve context(z,u), where z=q53.getD2 and u=depth3Of5(q53,c53). The first edge must bind c53 to the actual phase53 depth-five inlet in its actual consumer.

At phase53, require sourceInlet53B(q53,c53).
At phase55, require history55B(z,u,depth3Of5(q55,c55)).
At phase56, require history56B(z,u,depth3Of5(q56,c56)).

The queried source depth is5 at53,55,56; the moving56 edge crops its destination only after this source guard is applied. Do not apply the phase56 guard to the later cropped phase57 row.

Context(z,u) must remain fixed through the guarded phases. Equal prefixes with different contexts cannot be merged by dropping that context before the required checks. An actual consumer must retain the equations tying z/u to the original53 source. It may use the three new actual theorems after substituting those exact context equations.

Existing physical/head-guard cache records may be reused only for their unchanged physical fields. A cached feasibility result for an unguarded or different-context search is not a proof of the new guarded classification. All new finite implications and the actual graph consumer remain separate obligations.

## Status

All new source is SOURCE_ONLY_NOT_INVOKED. Root must independently review it before it becomes an operative assumption of a released query or finite consumer. No changes were made to the prior21/97 definitions, classification or sources.
