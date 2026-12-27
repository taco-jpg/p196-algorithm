"use strict";
function assess(input,data){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const unique=xs=>Array.from(new Map(xs.map(x=>[JSON.stringify(x),x])).values()).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
 const groups=input.groups.map(([f7,q7])=>{
  const rows=data.all_surviving_carry_windows.filter(x=>x.exit===f7&&x.column7[6]===q7);
  return {F7:f7,Q7:q7,count:rows.length,
   low8:unique(rows.map(x=>x.low8)),back8:unique(rows.map(x=>x.back8)),
   column8_patterns:unique(rows.map(x=>({F8:x.F8,A8:x.column8[1],E8:x.column8[2],D8:x.column8[3],U8:x.column8[4],R8:x.column8[5],Q8:x.column8[6],S8:x.column8[7],T8:x.column8[8]}))),
   S8_set:unique(rows.map(x=>x.column8[7])),
   actual_eighth_guard_only:true,reflected9_bits_not_further_realized:true};
 });
 if(!same(groups.map(x=>[x.F7,x.Q7]),input.groups))throw Error("group selection");
 return {schema:"p196-ten-eleven-remaining-fixed-column8-assessment-v1",status:"DATA_ONLY_NO_REALIZATION",
  input_source:input.data,groups,
  scope:"Only projections of the already-frozen column8 records. No producer, census, graph, native or actual orbit computation is executed.",
  qualification:"These windows satisfy the stored guards through8. Actual deeper carry and finite-width constraints remain additional obligations."};
}