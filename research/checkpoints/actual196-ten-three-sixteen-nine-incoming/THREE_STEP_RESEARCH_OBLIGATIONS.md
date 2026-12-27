# Three-step incoming source checkpoint

Status: SOURCE_ONLY_UNCOMPILED. This source-only extension continues the sealed two-step checkpoint 5cf2e2444319068c5414d9c2fbf1b388f15fdd12. No Lean execution or native acceptance is asserted.

## Reserved lane and exact scope

This is Root's v0/u0=0 lane. The existing two public proofs and fourteen private declarations remain literal. The new private profile uses four nongrowing paired cells and a direct contradiction for the growing alternative. There is no new finite enumeration or census.

The new public endpoints are:

- `P196.Actual196NongrowthAdjacency.TenThreeSixteenNineIncoming.actual196_two_ten_eighteen_eleven_plus_three_incoming`
- `P196.Actual196NongrowthAdjacency.TenThreeSixteenNineIncoming.actual196_ten_three_sixteen_nine_three_step_frontier`

The generic endpoint assumes a canonical actual row [2,10,18,11+3*j], j <= 1 and W >= 5. It returns the same immediately preceding actual witness at width W, with row [1,5,9,5+2*j], low carries [0,0,0,0,0] and high carries [0,0,0,0,1-j].

The composed endpoint starts from a canonical actual row [10,3,16,9] and returns the same three witnesses at clocks k-1, k-2 and k-3, all at width W. One common j controls all rows and carry ports. Each transition includes Canonical, Admissible, zero final carry, exact nextWidth, and the equality of every next column to the same following witness. All three adjacent clock inequalities are explicit.

## Direct growing contradiction

The first output 2 forces input 11 and low carry 1. The second output 10 and its high transition force the second input to be 8 or 17. Input 17 bounds the third output by 17, contradicting 18. Input 8 forces the third input to be 9, high carry 1 and next low carry 0; the fourth output then has the form p(3) mod 10 and cannot equal 11+3*j.

These are symbolic consequences of carry equations and bounds. The two values arise from a disjunction proved by omega, not a newly enumerated table.

## Remaining obligations

1. Independent source review of the one added private proof and the two added full public lifts.
2. Future native compilation and the four full imported audit examples under the established strict flags.
3. Attach this actual row to the same reserved parent history, preserving the witnesses, width accounting, common j and every join. The intended parent clock/width is k-10 and W-3 only after that composition is supplied.
4. Any common finite cover, uniform return bound or proof about the 196 orbit remains a separate open obligation.

The current seven-module native cohort, runtime controls, branches and workflows are outside this checkpoint.
