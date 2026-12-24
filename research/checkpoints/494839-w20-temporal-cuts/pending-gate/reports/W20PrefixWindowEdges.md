# Actual temporal prefix tuples

Status: PENDING CANONICAL VERIFICATION. Source-only reviews passed; no new endpoint is accepted before compilation, official replay 和 axiom audits.

# Necessary retained temporal prefix edges

Status: SOURCE-COMPLETE DRAFT; canonical compilation, official replay, 和 axiom audit pending. Parent owns the hosted gate. No local compiler, new source-state census, finite edge replay, solver, or producer mutation was run.

Module:P196.W20ScalarT240.PrefixWindowEdges.
Namespace:W20ScalarT240.PrefixWindow45.

## Derived table 和 generic endpoint

retainedEdgeTable s has type List (List Nat × Nat × List Nat). Products are right-associated: (Q,c,Z) means (Q,(c,Z)).

The definition traverses only the existing forwardDomain s 和 List.range2. It keeps carry c when the original partialEdgeB accepts Q with computed target observedNext s Q c 和 that target belongs to forwardDomain(s+1). It then records that same Q,c,target triple.

retained_edge_mem_of_partial proves membership from retained source membership, retained target membership, 和 the original accepted partial edge. The original checker supplies c<=1 和 observedNext=the actual target. The proof uses standard flatMap/filter/map membership; no concrete table is evaluated.

## Actual-cap endpoint

caps_retained_edge_mem takes original capsB width rows=true, width>=4, offset b∈{0,80,160}, 和45<=s<=52.

Set t=b+s 和 k=profileWidth s. Its tuple is exactly:

    Q = (rows.getD t []).take k
    c = JointChargeSupport.highCarry t (rows.getD t []) k
    Z = (rows.getD (b+(s+1)) []).take (k-advance s)

The existing highCarry definition is:

    (norm ((rows.getD t []).drop k).reverse (scalarCarry t)).2

The same actual suffix-normalization carry appears in the accepted edge 和 the table tuple. The source bound comes from the existing forward profile; the target uses that profile at s+1 和 elementary retained-width arithmetic. Existing Caps/Forward sources remain unchanged.

Only the moving phases48 和52 shorten the observed prefix. All24 actual source times remain independent; the latest source is212 和 latest target213.

## Exact flattening 和 constructor coordinates

flattenRetainedEdge maps (Q,c,Z) to Q++[c]++Z. retainedFlatTable maps this function over retainedEdgeTable. caps_retained_flat_mem proves membership of the same actual flattened tuple.

For the frozen width23 constructor:

    source coordinates = X[t][0..k-1]
    carry coordinate   = H[t][k]
    target coordinates = X[t+1][0..k-advance(s)-1]

Original semantic IDs are X[t][j]=23*t+j 和 H[t][k]=22320+24*t+k. These are semantic variable IDs, not SAT literal IDs. At moving phase48 the source carry is H[t][4]; at moving phase52 it is H[t][3]. Scalar inlet time remains actual t, including offsets80 和160.

No binary assignment, CNF serialization, propagation completeness, or cap-existence theorem is asserted. The separate Boolean carry-assignment adapter remains parent-owned.

## Provenance 和 limits

Unchanged inputs:
- PrefixWindowForward SHA2567cc1176d0fabc81bfc671b90a2ac09800d837ae1b5faa8c94f809a397417a777.
- PrefixWindowCaps SHA256e62378862d01e2cebc26ce0e2755ceb46a14cd5fe92c9046d5432ea64c72ed7f.
- Existing JointPhysical Git blob436c24b761df9842ae6ac4484adfcc4eb3599bd6.

Motivating computational control:6c6b931eeda04d97c9195586ec882d576fb1cd01, research/checkpoints/494839-forward-edge-control. Its27 extra removals on each explicit strong snapshot are computational, mask-dependent results. They are not universal per-variable exclusions.

This module defines the semantic retained table directly from Lean relations. It does not claim a proved equality with a serialized JSON table or a particular exporter.

Coordination:https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8027730792.


## Same-assignment Boolean binding

PrefixWindowEdgeTable uses coefficientId(t,j)=23*t+j 和 inwardId(t,k)=22320+24*t+k. AssignmentAgrees 和 InwardAssignmentAgrees remain explicit. The single witness contains the actual source, highCarry of that same source at k, 和 actual target cropped by k-advance. All24 edges keep independent rows; no binary/CNF/GAC implementation theorem is asserted.

## Exact saved application result

Control6c6b931eeda04d97c9195586ec882d576fb1cd01, research/checkpoints/494839-forward-edge-control, retains1614 saved tuple records over24 relations. Both strongest snapshots lose27 values/15variables, including3 new carry singletons. At t=50,130,210 direct tables remove X[t][2]={1,5}; original propagation additionally removes X[t-1][2]={2,10}, U[t-1][2]={0,2}, V[t-1][2]={1,3}, 和 C[t-1][3]=1. Final counts193930/182826. These are snapshot-specific computational consequences; there is no contradiction, cursor movement or solver call.

Receipt2089c324cfd8fc4fcce71a7ff0149f7ffefa12a102ac247511a312c849b06644. Archive435554ceddb979f1efd757b79b1fcd8eb7fb49fa49a2e340bb895d938e691456. No cap witness or P196 decision.
