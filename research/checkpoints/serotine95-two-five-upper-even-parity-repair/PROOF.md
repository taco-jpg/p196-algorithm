# TwoFiveUpperEven private parity repair

UNCOMPILED. The actual strict compile at run52064159950 failed only at247:39. The existing premise is hh2mod: carry p (L-2)=(5+b)%2, with hb:b<=1. Splitting b=0 or b=1 reduces the two parity equations to1=1 and0=0. The replacement therefore obtains carry p (L-2)=1-b without asking omega to combine the modular equality and truncated subtraction in one step.

Only the private nongrowing_two_five_upper proof changes. All21 declaration types,20 other declarations,the public2818-byte type,13 explicit callers,and the3294-byte standalone audit are unchanged. The source grows by155 bytes. This is an elaboration repair; there is no new mathematical claim or stronger premise. The completed source must still pass an independent narrow review and actual Lean compilation/replay/full audit.

The already accepted WidthPositiveClock,TwoSixteenEleven andElevenThreeNine results from the same run remain accepted and must not be rerun. FourElevenEvenThird was unattempted. The preserved original terminal/parser are CLOSED1/1; artifact payloads remain UNREAD0.
