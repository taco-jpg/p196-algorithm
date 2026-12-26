# Selected growth port for the actual [10,12,11,9] branch

## Statement and scope

The new third endpoint retains the ten-argument actual196 caller frame. It requires k >= 5 and W >= 5, with a canonical representation of orbit 196 k and the four target coefficients [10,12,11,9]. It derives W >= 6 and returns the same two canonical predecessors as the reviewed d929 endpoint, including both complete next-column joins.

The first predecessor remains [5,6,5,9]. The second predecessor is now selected as [14,10,4,5]. Its lower cuts are [0,1,1,0,0], its reflected cuts are [1,1,0,0,f], and f is the actual fourth reflected carry, bounded by one. This is a necessary condition. The theorem neither asserts occurrence nor excludes the entire branch.

The two earlier public declarations and all 44 earlier private declaration bodies are unchanged. The full 3827-byte previous audit is an exact prefix. The new source is uncompiled; the accepted providers are reused rather than re-executed.

## Actual history and two nongrowing edges

The reviewed second endpoint gives R at time k-2, width W-1, with prefix [14,1+9b,4+9c,5+9e] and actual bits b,c,e. Width four would force the second and third coefficients equal by reflection, giving 1+9b=4+9c, impossible. Thus R has width at least five.

A growing image has outer coefficient at most ten. This bound uses its actual lower carry transition; it is not inferred from the older GrowingHead abstraction alone. Therefore the predecessor S of R is nongrowing. Its exact local profile is:

- coefficients [7,5b,12-10b+4c,2+10c+(4+b)e];
- lower cuts [0,0,0,1-b,c];
- reflected cuts [0,0,1-b,c,(b+e)%2].

A growing image headed seven has input outer sixteen, so its second output is at least six. The second coefficient 5b is at most five. Hence the predecessor T of S is also nongrowing, with:

- coefficients [3,10+2b,5+5b+2c,11-b+5c+(2+b)e];
- lower cuts [0,0,1,b,1];
- reflected cuts [0,1,b,1,b(1-e)].

Both edges are obtained using the exact existing actual_predecessor and actual_nongrowing_pullback interfaces. Canonical time, width, admissibility, and complete column equality are preserved.

## The actual outer-one obstruction

If the predecessor U of T were nongrowing, its first two coefficients would be [1,15+b]. The accepted public theorem Actual196OuterOneGlobal.actual196_outer_one_tail gives second coefficient at most ten for that exact canonical U on the orbit of 196. The theorem also covers time zero, so no additional positive-time premise for U is introduced.

Thus U grows. This use of the accepted actual196 theorem is essential: the proof does not silently replace an actual predecessor by an arbitrary admissible word.

## Growing edge and the retained first high cut

The growing outer equation gives U0=12 and low1=1. It does not fix high1. Write h for that actual reflected cut. The second output 10+2b gives

U1 = 7+2b+9h, low2=h, and b<=h.

For b=0, both possible values of h are retained. The third output forces c=1 and bounds the delayed contribution to the fourth output by one. The remaining output digit is at most nine, while the required fourth coefficient is at least sixteen, a contradiction.

For b=1, b<=h and the binary bound force h=1, so U1=18. The third equation bounds the next delayed contribution by 2+2c. Consequently

10+5c+3e <= 11+2c.

Nonnegative integral c,e then force c=e=0. The only surviving affine choice is b=1,c=0,e=0.

## Remaining work and a retained carry corner

The new theorem does not eliminate the selected [14,10,4,5] branch. Its next growing local ports include [12,18,1,9], [12,18,1,18], and [12,18,10,18], with the correlated cuts recorded in OPEN_PORTS.json.

A preliminary deeper calculation must retain the fourth-nine corner: [6,9,0,9] has a nongrowing local preimage [3,4,10,9] with lower fourth carry one. The shorter list [3,4,10,4] alone is false. No published Lean endpoint in this packet asserts the shorter list or a resulting exclusion. OPEN_PORTS.json records the complete locally enumerated ports and their limited scope.

## Verification status

The complete source and full3 imported audit are paired at the immutable source commit. Four exact source substitutions and the audit append have full inverses. Existing declarations, all full types, caller frames, namespace axiom-command positions, and dependency source identities are checked statically. Small bounded scalar diagnostics supplement the symbolic argument; they are not Lean acceptance.

The Boundary object is located through the previously saved genuine intake. The newly used Global and its OuterOne provider are likewise located in the existing 41cec original carrier and the genuine 8c471c intake. No binary, original job/artifact endpoint, archive validator, native proof, or ref operation was used here.
