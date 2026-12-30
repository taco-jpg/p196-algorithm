# Original head45 four: earlier second cells

Status: SOURCE ONLY. Exact source is complete; canonical compilation, same-object official replay 和 endpoint axiom audit remain pending.

## Statement

For original capsB at any separately retained offset b in {0,80,160}, if actual row(b+45)[0]=4, then actual row(b+43)[1]=10, row(b+44)[1]=1 和 highCarry(b+43,row(b+43),2)=0.

The argument does not assume C5, D5, D14 or a chosen suffix inlet.

## Linked inverse

The actual42-to43 second-coordinate formula bounds the second43 coefficient by14. Actual44-to45 head4 permits second44=1 or10. The actual43-to44 equations then leave exactly:
- second43=10, H43(2)=0, second44=1;
- second43=14, H43(2)=1, second44=10.

In the second branch, the SAME42-to43 edge forces second42=9 和 H42(2)=1. The SAME41-to42 edge forces second41=4 和 H41(2)=1. Moving40-to41 forces second40=0 和 third40=4 or13. The existing source-only Terminal40ZeroThird restriction third40<=7 leaves third40=4.

The moving40 third-output equation now bounds third41<=14. Together with actual H41(2)=1, the stationary41 third-output equation bounds third42<=9. The actual carry recurrence H42(2)=(third42+H42(3))/10=1 forces third42=9 和 H42(3)=1. Actual42 then gives third43=9; the alternate H43(2)=1 forces H43(3)=1.

## Physical endpoint obstruction

The same source42 prefix is [4,9,9]. At the literal original ports42/122/202, clock=1, advance=0 和 exterior low carry=0, so actual L42(3)=0. The same full edge42-to43 therefore has source last prefix coefficient9, L42(3)=0, H42(3)=1 和 destination H43(3)=1. The accepted stationary nine-tail dual theorem contradicts the common finite physical endpoint.

WidthFive gives depth3<=width. No finite-width bound or independent-row replacement is introduced. Unknown scalar inlets keep their actual times; only established literal ports are reduced.

## Review history

Initial source0f1c5b0a48b21b9a06541957120d26d25a429ccd omitted its own caps_edge_at projection; the similarly named imported helper is private. Independent review identified that accessibility gap. Revised sourcecb5566a55ab7d21062172d5829ef3a1c60c7741f adds the exact local capsB projection. Public statement 和 mathematical argument are unchanged.

## Role in the remaining work

This generic restriction supplies the exact earlier seconds used by the C5 source continuation 和 the common head4 part of D5/D14. It does not itself exclude all those alternatives or resolve P196.
