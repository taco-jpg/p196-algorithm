"use strict";
// Bounded scalar sanity for the exact outer-fourteen implication only.
// No graph, ancestry enumeration, or native proof execution.
function checkOuterFourteenScalar(){
  const rows=[];
  for(let x=0;x<=18;x++)for(let h=0;h<=1;h++){
    const terminal=Math.floor((x+h)/10),low=Math.floor(x/10);
    const ng=terminal===0 && x%10+(x+h)%10===14;
    const g=terminal===1 && x%10+1===14;
    if(g || (ng && !(x===7 && h===0 && low===0)))throw new Error("Counterexample");
    rows.push({coefficient:x,reflected_carry:h,terminal,nongrowing_emission:x%10+(x+h)%10,growing_emission:x%10+1,ng_qualifies:ng,g_qualifies:g,pass:true});
  }
  return rows;
}
