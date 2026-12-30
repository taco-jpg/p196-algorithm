return function originalScalarPredecessors(head) {
 const carry=(x,c)=>Math.floor((x+c)/10),digit=(x,c)=>(x+c)%10;
 const ng=[];
 function N(i,lo,hi,q,l,h){
  if(i===head.length){ng.push({mode:"NG",head:q,low:l,far:h});return;}
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
   if(i===0&&x===0)continue;
   if(a!==carry(x,lo)||hi!==carry(x,b)||head[i]+10*(a+hi)!==2*x+lo+b)continue;
   N(i+1,a,b,[...q,x],[...l,a],[...h,b]);
  }
 }
 N(0,0,0,[],[],[]);
 const g=[];
 function G(i,prev,lo,hi,q,l,h){
  if(i===head.length){g.push({mode:"G",head:q,low:l,far:h});return;}
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){
   if(carry(x,b)!==hi||head[i]!==digit(x,lo)+digit(prev,hi))continue;
   const a=carry(x,lo);G(i+1,x,a,b,[...q,x],[...l,a],[...h,b]);
  }
 }
 for(let q0=1;q0<=18;q0++)for(let a=0;a<=1;a++){
  if(digit(q0,0)+1!==head[0]||carry(q0,a)!==1)continue;
  G(1,q0,carry(q0,0),a,[q0],[carry(q0,0)],[a]);
 }
 return [...ng,...g];
};