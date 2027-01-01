"use strict";
function secondReturns(first,rows,halfOfDigits,subsequence){
 const checked=[];
 for(const h of first.hits){
  const start=h.n+h.p,end=h.n+2*h.p;
  if(!rows[start]||!rows[end]||rows[start].n!==start||rows[end].n!==end)throw Error("saved second-return rows");
  const a=halfOfDigits(rows[start].digitsMSF),b=halfOfDigits(rows[end].digitsMSF),sub=subsequence(a.half,b.half);
  checked.push({...h,second_start:start,second_end:end,second_same_center:a.center===b.center,second_subsequence:sub!==null,second_match:a.center===b.center&&sub!==null,
   second_source_half:Array.from(a.half,c=>c.charCodeAt(0)-65),second_target_half:Array.from(b.half,c=>c.charCodeAt(0)-65)});
 }
 return{schema:"P196_EARLY_TWO_RETURN_SUBSEQUENCE_CHECK_V1",status:"COMPLETE_SECOND_RETURN_CHECK_OF_ALL_FIRST_MATCHES",proof_status:"CLOUD_FINITE_TEST_NOT_KERNEL_EVALUATION",first_pairs:first.counts.pairs,first_matches:first.hits.length,second_matches:checked.filter(x=>x.second_match).length,all_second_subsequence_fail:checked.every(x=>!x.second_subsequence),checked,scope:"Only saved rows are used. Any indefinitely returning fixed-order family with nonnegative motif-power increments must preserve the ordered half-row subsequence at both returns. The reported finite tests do not prove kernel evaluation, all-time impossibility, or exclusion of layouts that delete/reorder blocks."};
}
