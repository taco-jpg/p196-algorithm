"use strict";
function checkInsertionPredicate(insertion){
 const words=n=>Array.from({length:2**n},(_,mask)=>Array.from({length:n},(_,i)=>(mask>>i)&1).join(""));
 const all=n=>Array.from({length:n+1},(_,k)=>words(k)).flat();
 let checks=0;const findings=[];
 for(const a of all(5))for(const b of all(7)){
  let expected=false;
  if(a.length<=b.length)for(let k=0;k<=a.length;k++){
   const d=b.length-a.length;if(a.slice(0,k)===b.slice(0,k)&&a.slice(k)===b.slice(k+d))expected=true;
  }
  const got=insertion(a,b)!==null;checks++;
  if(got!==expected)findings.push({a,b,got,expected});
 }
 return{schema:"P196_MOTIF_INSERTION_PREDICATE_FINITE_TEST_V1",cases:checks,findings,scope:"All binary strings of source length<=5 and target length<=7. Direct all-cut predicate compared to optimized prefix/suffix test; no Lean or all-length equivalence claimed."};
}
