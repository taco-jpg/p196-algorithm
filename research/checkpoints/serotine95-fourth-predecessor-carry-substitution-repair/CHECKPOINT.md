# Explicit carry-equality proof repair

P196 remains UNDECIDED. Pair32b0edda424d43e4df7ed853a8e4d7aaf74e3a80 replaces exactly `subst a` with `rw [ha]` in private ng_nine_with_wrap's z=0 branch. Source remains15576 bytes; full audit4436 bytes is unchanged. Ten author checks pass; genuine current review and native compilation remain pending.

Original608bb failed at line145 during run51973942418. `subst a` selected the earlier equality a=(x+0)/10, leaving a quotient in the goal. The proof already has `ha : a=0`. Rewriting the goal with that exact equality gives x=4+5*0,0<=0,b=1-0; the existing hx,Nat.le_refl0,hb terms have the required definitionally equal types. No mathematical hypothesis, public field, public proof or other private declaration changes.

Original evidence4078b4b1fd7f201e4f17e866ab87f764bcd04a74 preserves gate/evidence/run-51973942418-1. The endpoint is CLOSED1. OneNine and TenSeventeen accepted full3; Fourth remains unaccepted. Failed sorryAx is retained. Incoming owns the current genuine repair review; Root authored this repair. Old genuine full source review7b1f8c is reusable outside the exact private proof delta.
