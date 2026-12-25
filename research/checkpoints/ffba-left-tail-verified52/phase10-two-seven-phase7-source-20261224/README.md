# Complete B10 phase7 predecessor

Current source 36ae5c1675f7f66dcee64facfcf76b1b45233f70f3dbc6ddec0bf56b13fe46bb preserves the same original ReturningLeftCap0 Q and B10 R,A,T,D trace. It is outside immutable Completion31. Its own Lean compilation, official kernel replay and both imported endpoint audits are pending.

The full synthetic phase7/8 cut gives Q7=8::U, U reverse inlet0/outlet1, U forward inlet0/outlet0, and Q8=aligned U00++[8]. The earlier B10 phase8 result gives Q8=a::x::E, where a=3/12 and x=1/10/6/15 with the original correlated b/carry relation.

The accepted nonnine_cell_unique theorem recovers U=r::s::F. If a=3 then r=11 and c=exitCarry(s::F).reverse0=1; if a=12 then r=16 and c=0. The complete second-cell source is:

| x | s | exitCarry F.reverse 0 |
|---|---|---|
|1|10*c|0|
|10|4+10*c|1|
|6|2+10*c|1|
|15|7+10*c|0|

The exact remaining word is E=aligned F c0++[8], and the same F has forward inlet c/outlet0. The raw source theorem permits F=[].

The physical B10 endpoint additionally excludes F=[]: E=[8] would force D=[9] for x1/10, or D=[14] for x6/15, via the full existing phase8 residual. Both violate the same actual exitCarry D.reverse1=0. No arbitrary carry or different residual witness is introduced.

The original03d6 draft is retained. The successor36ae adds this physical nonempty conclusion and its direct proof; the raw theorem is unchanged. Independent source review is recorded separately. No P196 decision, returning-cap existence, First228 witness or actual196 bridge is asserted.
