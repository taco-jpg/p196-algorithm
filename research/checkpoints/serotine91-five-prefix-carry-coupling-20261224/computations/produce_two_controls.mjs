// Exactly two analytically constructed controls on one saved incoming path.
// No predecessor enumeration, graph expansion, or future-column search.
const seeds = [10013099434n, 10013299434n];
const expectedTrace = [[5,3,4,10,12],[10,6,9,1,5],[1,7,15,10,6]];
function digits(n) { return [...n.toString()].reverse().map(Number); }
function reverse(n) { return BigInt([...n.toString()].reverse().join("")); }
function row(n) {
  const ds=digits(n), pairs=ds.map((d,i)=>d+ds[ds.length-1-i]), carry=[0];
  for (const q of pairs) carry.push(Math.floor((q+carry[carry.length-1])/10));
  return {number:n.toString(),width:ds.length,digits_little_endian:ds,
    paired_columns:pairs,actual_carries:carry,prefix5:pairs.slice(0,5),
    low_boundary_carry:carry[5],high_inner_boundary_index:ds.length-5,
    high_inner_boundary_carry:carry[ds.length-5]};
}
const records=seeds.map(seed=>{
  let n=seed;const rows=[];
  for(let t=0;t<3;t++) { rows.push(row(n)); if(t<2)n=n+reverse(n); }
  if(JSON.stringify(rows.map(r=>r.prefix5))!==JSON.stringify(expectedTrace))
    throw new Error("saved incoming prefix path mismatch");
  if(JSON.stringify(rows.map(r=>r.width))!=="[11,11,12]")
    throw new Error("actual widths");
  return {seed:seed.toString(),rows};
});
const boundary=records.map(r=>r.rows.slice(0,2).map(s=>s.high_inner_boundary_carry));
if(JSON.stringify(boundary)!=="[[0,0],[0,1]]") throw new Error("actual high boundary bits");
const result={schema:"p196-two-actual-incoming-histories-v1",status:"COMPUTATIONAL_ONLY_UNTIL_LEAN",
  selected_seed_count:2,inverse_queries:0,graph_expansions:0,expected_trace:expectedTrace,
  high_boundary_carries:boundary,records};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
