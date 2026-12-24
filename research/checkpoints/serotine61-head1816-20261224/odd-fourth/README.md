# Odd fourth coefficient: actual adjacent-output bound

Status: UNCOMPILED_SOURCE_ONLY. The10 public theorem sources use the existing coherent ThirdZero record; that dependency still needs its own strict native gate. No new census or local Lean execution occurred.

The main endpoint concerns original First228, every independent k:Fin3, arbitrary finite T:

`Q(76*k.val) = [18,16,0,2*a+1] ++ T`

implies `T=e::f::R` for some actual e,f,R, with `e <= 2*a+1` or `e=9`. Thus physical width is at least6; there is no width premise or width cap. The real227-to0 edge remains present.

## Exact coupled equations

The old coherent record fixes phase74 source prefix10,8,0,0 and phase75 source prefix6,9,8,0, with actual reverse exit0 of its untouched suffix. Let its next source cell be x. An odd returned coefficient2*a+1 gives `2*a+1 = 2*x+k` with the SAME actual suffix carry k in0..1, so x=a and k=1. The remaining source suffix is nonempty.

For adjacent actual phase74 source cells u,v with remaining reverse carry j, the next two phase75 source cells are

`a = u%10 + (u+(v+j)/10)/10`,

`b = (v+u/10)%10 + (u+(v+j)/10)%10`.

Since `(v+j)/10 <= 1`, the second high digit is at most `u%10+1`; the low digit is at most9. Hence `b <= a+10`. This bound is symbolic, using Nat.add_mod and Nat.mod_le, with no finite enumeration.

The next returned coefficient is `e = b%10+(b+r)%10`, with actual `(b+r)/10=1`. If b=9, r=1 gives e=9. Otherwise b>=10, so `e=2*b+r-20 <= 2*a+1`. The actual terminal4 or5 is not substituted for an ordinary source cell: the reverse carry1 forces another source cell, and accepted_length gives two returned cells after the odd fourth.

This argument does not use the withdrawn claim that phase73 output is0 or>=11.

## Consequences after the saved opening-five certificate passes

The following intersections use only the already published saved opening table, not a repeated query. Opening acceptance remains a separate obligation.

| Fourth coefficient | Remaining fifth values after this bound | Removed saved values |
|---|---|---|
|3|2,3|11,12|
|7|3,4,9|8,12,13,17,18|
|9|0|none|
|11|0,3,4,5,8,9|12,13,14,17,18|
|13|0,1,2,3,4,5,9,10,11,12,13|14|
|15|3,4,5,6,8,12,13,14,15|17,18|
|17|2,3,4,5,6,7,8,11,12,13,14,15,16,17|18|

There are16 removed saved five-prefixes in total. No complete fourth-coefficient family is excluded by this bound. Neither P196 nor First228 impossibility has been established by this packet.
