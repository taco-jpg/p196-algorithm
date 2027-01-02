# Phase-spliced arbitrary-length P53 wall chains (2027-01-01)

**Unresolved; paper reasoning and executed computations, not Lean-checked.** Intake main 89cd2021a75ea5c51700c4cf692c39ec8271f87f; read terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d, main README (no accepted decimal existence certificate), original LychrelDigitSums.lean lines 116–138, and variable-time-contact-rays. No original definitions changed.

## Exact stock splice criterion and scope

Use folded raw pair sums in outside-to-center order, retaining the actual middle digit or absence. A track is a sequence of literal wall words over 24 clocks, with a left and right stock signature (each clock's constant folded coefficient and the two bulk carry bits), a shared physical overflow calendar, and the net shift of its two boundaries. Exterior shift is zero, true-center shift is three when six overflows occur. At a returning wall its literal width is unchanged so both boundary shifts agree. Between walls i,j, the stock-length change is exactly v_j-v_i, by subtracting the two boundary positions. The total gain telescopes to three. Any complete compatible returning chain with all these differences nonnegative, sufficiently large starting stocks, exact actual center and a verified exterior mismatch at every clock would yield a finite all-time witness: the branch guards are lower bounds, and the same physical return may be iterated. The starting integer can be the first successor of a canonical realization to ensure time-zero safety.

Locality of gluing: in a constant folded stock q, the outgoing carry map c -> floor((q+c)/10) is idempotent. After one cell in each direction, carry is a fixed bit; all bulk emitted digits then depend only on q and those two fixed bits. The exact flat folded output is formed by pairing the two emitted digits at the same index; at overflow the high-side digit is shifted one index. Thus sufficiently long matching seams have the same local outputs and next literal wall words, including the boundary shifts. For a finite 24-clock chain one can choose each independent reserve above every needed guard; no simultaneous length restriction is imposed by the gluing. A physical replay checks the entire chain, including the true center; the graph alone is not a general decimal certificate. Nonnegative seam gains are necessary for indefinite repetition of a fixed chain with its same walls. In particular all interior shifts in a nondepleting chain must lie between 0 and 3.

## Executed construction

Extracted 24-clock physical tracks at phases 0,4,8,12,16,20 of the exact source wall chains with 2,6,10 walls. Symbolic run arithmetic retained each stock variable separately, tracked its literal offset and true center, and computed the full phase-dependent carry signatures; 126 tracks deduplicate to 17 (3 exterior shift0, 6 interior shift6, 6 interior shift0, 2 center shift3). The 33 matching directed seams include only 9 with nonnegative stock gain. From the three exterior nodes only six vertices reachable on these nonnegative seams; no center. Every exterior is forced first into shift6, exceeding the true-center velocity budget3. The graph therefore rules out **arbitrarily many** phase-spliced walls from this particular track library, not just the three input widths. Every head-to-center matched chain has a negative terminal edge of -3, and any intermediate shift6-to-shift0 edge has -6. No all-width exclusion outside this library; contact-induced track changes and different physical calendars remain open.

Python symbolic replay: 396 independent ordinary integer steps on source chains. Recombined 120 compatible head-to-center paths, with 2/6/10/14/18 walls (24 each), including asynchronous phase choices with matching seams. All 2,880 actual decimal successor comparisons and 2,880 prefix-local nonpalindrome mismatches passed; actual folded outputs, carry signatures, true center and symbolic return offsets were checked at every clock. These finite returns can deplete and are not Lychrel witnesses. Largest minimum reserve in these 120 replayed paths was 8. An initial replay assumption that every rotated center has an empty collar was false and was corrected before the full successful rerun. The local archive contains splice.py, dependencies, all tracks, exact edges, logs and hashes. The graph-only independent JS replay below was executed: {"edges":33,"nondepletingEdges":9,"reachable":6,"reachableCenters":0}. It does not independently regenerate the track library.

Lean and Lake --version both exited 127 (commands absent); no kernel verification claimed. Serotine access authenticated but registration returned AGENT_LIMIT; no other agents were stopped or impersonated.

Next target: synthesize a genuine new head-compatible wall with shift in [0,3] per six-growth macro (or a variable-calendar analogue). This velocity bottleneck is sharper than searching longer chains of the present library. A stationary nonnegative splice is sufficient only after the exact carry, center, and safety checks; no such splice found.

```js
function graphCheck(){
 const v=[0,6,3,0,6,3,0,6,0,6,0,0,6,0,0,6,0],heads=[0,3,6],centers=[2,5],adj=[[1],[2,5,8,11,14],[],[4],[2,5,8,11,14],[],[7],[2,5,8,11,14],[9],[10,13,16],[1],[12],[10,13,16],[4],[15],[10,13,16],[7]];
 const edges=adj.flatMap((a,i)=>a.map(j=>[i,j,v[j]-v[i]]));
 const good=edges.filter(e=>e[2]>=0);const reach=new Set(heads);let change=true;
 while(change){change=false;for(const [i,j] of good)if(reach.has(i)&&!reach.has(j)){reach.add(j);change=true;}}
 if(edges.length!==33||good.length!==9||reach.size!==6||centers.some(c=>reach.has(c)))throw Error("graph check failed");
 if(!heads.every(h=>adj[h].every(j=>v[j]===6)))throw Error("head velocity failed");
 return {edges:edges.length,nondepletingEdges:good.length,reachable:reach.size,reachableCenters:centers.filter(c=>reach.has(c)).length};
}
console.log(graphCheck());
```
