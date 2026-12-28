# Terminal fourth4/13 incoming frontier

For an actual196 canonical digit array with outer column sums `[10,4,6+9b,4+9c]`, `b,c≤1`, the source retains the exact prior clock, canonical witness, width, complete next-column join 和 both carry vectors.

The nongrowing alternative has predecessor `[5,2,3+4b,2+10b+4c]`, low carries `[0,0,0,0,b]` 和 high carries `[0,0,0,b,c]`. The growing alternative forces `b=c=0` 和 has predecessor `[9,14,1+9a,3+9v]`, low carries `[0,0,1,a,v]` 和 high carries `[1,1,a,v,t]`, with `a,v,t≤1`. Its source width is at least7; width7 central parity forces `v=1`.

Width5 is impossible: growing would require source width≥7, while nongrowing would have odd central sum `3+4b`. Width6 is impossible by reflection, since `6+9b` cannot equal `4+9c`. At width7, target central parity forces `c=0`. This establishes the claimed width restriction in the written Lean proof. Native compilation is pending.

The complete family is the terminal port of the earlier low00 four-predecessor return. Both branches remain explicit; the new source supplies an exact continuation port and does not assert a P196 verdict.
