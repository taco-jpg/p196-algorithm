# Terminal prefix [1,3,8]: fourth label at most 14

Status: SOURCE_ONLY_NOT_RUN. One new module exposes one full7 theorem.
This source is outside the fixed successor27 cohort.

## Statement and authorship

For the SAME supplied TerminalProductPath e L, with 4<=L and
e0=1, e1=3, e2=8, the public endpoint proves e3<=14. Its ordered
inputs are e,L,hL,hpath,h0,h1,h2. It adds no premise, physical-history
claim, canonical row, orbit clock or converse.

Root reserved this direction and supplied the symbolic high-bit
argument. Proof inventory authored the exact Lean source, full audit
and construction record. The earlier OneThreeEightProductFourth source
4a82da6ff45f8b489f20e06cc4ec5fef96da06b3 has completed source review 30
but remains native-pending. Four helper bodies are copied literally:
high_le_one, edge_data, three_forward_lows and eight_forward_lows.
Their mathematical proof credit is retained with that earlier source.
The new module imports only the original FiveGrowingTerminalProduct
path owner; it does not silently treat the pending helper owner as an
accepted native provider.

## Shared prefix edge

The complete supplied path is opened once into its state function s.
The original edge at label1 and accepted one_target theorem give the
three forward low bits 000 at s1. The unchanged three_forward_lows
helper gives low bits 001 at s2.

On the same edge from s2 to s3 with label8, write A,B,C for the three
outgoing high bits. Each lies between 0 and 1. The original output
definitions give, in order,

    firstOutput  = 16+A,
    secondOutput = 12+2*A+B,
    thirdOutput  = 5+4*A+2*B+C.

The first two displayed calculations are literal copies of the reviewed
eight_forward_lows proof. The third calculation uses both original
remainders: the second output is between 12 and 15, and adding either
the incoming third low1 or outgoing high C stays between 12 and 16.
The product edge bounds its last output by 9. Consequently A=1 forces
B=0. This is the only new relation exported by the private prefix helper.

The unchanged eight_forward_lows helper also supplies low(first s3)=0.
Both facts concern the same s3, with no independent bit selection.

## Following edge

Let X be the symbol on the original edge from s3 to s4. Its Symbol type
gives X<=18. The proof explicitly splits X<=14. In the other branch,
15<=X<=18.

Let D and E be the first and second outgoing high bits of s4.
The first backward quotient guard on this same edge is

    (X+D)/10 = A.

Because 15<=X<=18 and 0<=D<=1, this quotient equals 1, so A=1.
Since the incoming first low is0, the first output on the following
edge is

    Y = X%10 + (X+D)%10 = 2*(X-10)+D.

Thus 10<=Y<=17. The second backward quotient guard gives

    (Y+E)/10 = B.

With 0<=E<=1, this quotient is also 1, so B=1. This contradicts the
prefix relation A=1 implies B=0. Therefore X<=14. The original symbol
equality X=e3 transfers the result to e3.

All four edge uses are fitted by 4<=L. The endpoint retains the same
state function and adjacent edges throughout. No state census, new
prefix closure, orbit calculation or finite path realization is used.

## Exact construction and limits

Five unique ordered source operations transform the reviewed earlier
source into this module: documentation, namespace, the replaced private
tail block, the public full7 body, and the namespace end. The full
inverse restores the earlier source byte-for-byte. All 3001 outside
bytes are literal, with SHA256
ab54e95737d80352bd6df089cce6f7ef01d58fdfc4031bbe4e257813c03a13a4.

The source keeps autoImplicit=false and Elab.async=false. It introduces
no runtime, resource option, axiom, native_decide or inaccessible
by_contra tactic. Only the original public quotient/output definitions
and elementary core tactics are used. Compiler performance and native
acceptance remain unmeasured.
