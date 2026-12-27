return function refineGroupThreeFifteen(data) {
 const eligible=data.column7.rows.map((row,index)=>({index,row})).filter(x=>x.row.six.M6===8||x.row.six.M6===17);
 const checks=eligible.map(({index,row:r})=>({index,passed:
  r.six.M6===8&&r.six.X6===12&&r.six.W6===2&&r.six.V6===6&&r.six.S6===13&&
  r.W7===9&&r.V7===9&&r.S7===9&&r.M7===0&&
  r.X7===6+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&
  r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&
  r.back8.W===1&&r.back8.V===1&&r.back8.S===1}));
 if(checks.some(x=>!x.passed))throw Error("Proposed conditional group3 refinement fails");
 return {schema:"p196-group3-forward-fifteen-local-refinement-data-v1",status:"DATA_ONLY_LEAN_CONSTRUCTION_ACTIVE",assumed_forward_necessity:"M6=8 or17, to be supplied by Direct's shared actual forward-port lemma under F5=15",original_data:"82e8b7435855b453290ac086300f1a5c221cb0bf",original_column7_rows:data.column7.rows.length,eligible_rows:eligible.length,checks_passed:checks.length,checks,rows:eligible,conclusion:"All eligible local rows have M6=8; X6/W6/V6/S6=12/2/6/13; W7=V7=S7=9, M7=0, X7=6+9*backX7, with the exact continued low/back frame.",qualification:"Conditional local DATA only. This neither establishes the forward necessity nor proves a whole-word completion or actual196 occurrence. No new inverse graph, native execution or admission."};
};