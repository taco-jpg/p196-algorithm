"use strict";
// Prepared recovery helper. Not executed after the runtime reset.
// Pass the functions exported from central_completion_criterion.js as K.
function prepareFixedCollar(K,input){
 const prefixes=input.prefixes,g=input.growth,n=prefixes[0].length;
 let choices=[[]];
 for(const r of input.initial_pair_carry_cut11)
  choices=choices.flatMap(a=>r.b.map(b=>[...a,b]));
 const initials=[];
 for(const parity of[0,1])for(let j=0;j<choices.length;j++){
  const paths=choices[j].map((last,t)=>{
   const b=Array(n+1);b[n]=last;
   for(let i=n-1;i>=0;i--)b[i]=Math.floor((prefixes[t][i]+b[i+1])/10);
   return b;
  });
  let s=K.initialState(g,parity);
  for(let i=0;i<n;i++){
   s=K.advanceColumn(g,s,prefixes.map(r=>r[i]),paths.map(p=>p[i+1]));
   if(!s)throw Error("Fixed collar failed at parity "+parity+", choice "+j+", column "+i);
  }
  initials.push({state:s,boundary_choice:j});
 }
 return initials;
}
