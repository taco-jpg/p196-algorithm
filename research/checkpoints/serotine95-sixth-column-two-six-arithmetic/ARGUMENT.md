# Two/six-to-nine: a symbolic fifth/sixth correlation

Status: complete Lean source and full imported type audit; NOT native accepted.
Original decimal196 remains unresolved.

## Exact physical interpretation

Use the SAME nine-step physical history with clock010100100, seven supplied
heads, initial third support9/17/18, and complete low terminal row. In the
initial-fourth2/6 and row-six-fourth9 branch, the fourth-column trace is
x2=13,x3=7,x4=14,x5=9,x6=9, with actual B2=0,B4=0,B5=1.
Researcher126 owns that physical bridge and the exact common trace derivation.

Let yk and zk be the fifth and sixth columns, Ck the actual high cut immediately
outside the fifth column, and Ek the next actual high cut. Every
(Zk+Ek)/10=Ck is retained. Row-one low-fourth carry a equals0 for initial2
(x1=4), and1 for initial6 (x1=13).

The source theorem states the exact row1..5 fifth and sixth emissions and
necessary shared cuts. It assumes no initial fifth value, finite-table
membership, or extra width. The complete21-natural/29-premise type is in
STATUS.json and is repeated verbatim in the imported audit.

## Symbolic argument

The row-one fifth growth equation is
  y2=(y1+a)%10+(4-a)+(y1+C1)/10.
Since a<=1, y2>=3. B2=0 and the row-two nongrowth equation give y3>=7.

The row-three fifth growth equation is
  y4=y3%10+7+(y3+C3)/10.
Together with y3<=18 and B4=0, this leaves precisely
  (y3,y4)=(10,8) or (11,9).

If y4=9, B4=0 forces C4=0, so y5=9. B5=1 forces C5=1.
The next nongrowth emission is y6=9.

If y4=8, y3=10 forces y2=4,C2=1. The row-one fifth equation then forces
(y1+C1)%10<=1: either y1=0, or a=1,y1=9,C1=1. Its SAME row-one sixth
growth emission therefore gives z2<=10.

C2=1 and the actual row-two sixth nongrowth emission give
z3 in {0,1,9}. The SAME C3=(z3+E3)/10 and row-three growth emission
z4=(z3+1)%10+C3 give z4<=2. Hence C4=0, so y5=17.
The next actual sixth nongrowth emission gives z5<=5; its shared cut C5
must therefore be0. Thus y6=14.

Only five steps of the shared fifth/sixth history are used after the fourth
trace is derived. Future fifth/sixth terminal bounds are unnecessary for this
raw implication. The original terminal premise remains in the intended
physical theorem because it is used to establish the fourth trace.

## Scope and evidence

The result explains the already saved af24 projection for the2/6-to9 branch:
fifth15 and16 are removed, while9 and14 remain. No old search was repeated.
The additional initial-fifth9/initial-fourth6/final-fifth14 exclusion is not
claimed here. This is a necessary local restriction, not a realizability
theorem, an actual196 orbit membership theorem, or a complete P196 proof.

All12 private arithmetic lemmas have small explicit contexts. The public
composition has zero omega calls. No sorry/admit/axiom/finite enumeration is
present. Independent source/API review and strict Lean4.19 compilation,
official same-object replay, and expanded imported audit remain required.
