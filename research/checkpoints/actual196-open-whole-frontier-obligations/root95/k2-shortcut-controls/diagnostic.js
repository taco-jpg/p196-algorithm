function findHundredFirstHitControl() {
 function reverse(n) { let r=0; while(n>0){r=10*r+n%10;n=Math.floor(n/10);} return r; }
 function width(n) { return String(n).length; }
 for(let seed=1;seed<=100000;seed++){
  if(reverse(seed)===seed)continue;
  const values=[seed],clocks=[];
  for(let step=0;step<15;step++){
   const n=values[values.length-1],m=n+reverse(n);
   if(!Number.isSafeInteger(m))break;
   clocks.push(width(m)>width(n)?1:0);values.push(m);
   if(reverse(m)===m){
    if(clocks.length>=4&&clocks.slice(-3).join("")==="100")return {seed,values,clocks,first_hit:step+1,preceding_time:step-3,source_time:step-2,source:values[values.length-4]};
    break;
   }
  }
 }
 return {status:"NO_CONTROL_IN_THIS_BOUNDED_SEARCH"};
}

function findHundredUnitFirstHitControl() {
 function reverse(n) { let r=0; while(n>0){r=10*r+n%10;n=Math.floor(n/10);} return r; }
 function width(n) { return String(n).length; }
 for(let seed=1;seed<=100000;seed++){
  if(seed%3===0||reverse(seed)===seed)continue;
  const values=[seed],clocks=[];
  for(let step=0;step<15;step++){
   const n=values[values.length-1],m=n+reverse(n);
   if(!Number.isSafeInteger(m))break;
   clocks.push(width(m)>width(n)?1:0);values.push(m);
   if(reverse(m)===m){
    if(clocks.length>=4&&clocks.slice(-3).join("")==="100")return {seed,values,clocks,first_hit:step+1,preceding_time:step-3,source_time:step-2,source:values[values.length-4]};
    break;
   }
  }
 }
 return {status:"NO_CONTROL_IN_THIS_BOUNDED_SEARCH"};
}

function findHundredUnitElevenFirstHitControl() {
 function reverse(n) { let r=0; while(n>0){r=10*r+n%10;n=Math.floor(n/10);} return r; }
 function width(n) { return String(n).length; }
 for(let seed=1;seed<=100000;seed++){
  if(seed%11!==0||seed%3===0||reverse(seed)===seed)continue;
  const values=[seed],clocks=[];
  for(let step=0;step<15;step++){
   const n=values[values.length-1],m=n+reverse(n);
   if(!Number.isSafeInteger(m))break;
   clocks.push(width(m)>width(n)?1:0);values.push(m);
   if(reverse(m)===m){
    if(clocks.length>=4&&clocks.slice(-3).join("")==="100")return {seed,values,clocks,first_hit:step+1,preceding_time:step-3,source_time:step-2,source:values[values.length-4]};
    break;
   }
  }
 }
 return {status:"NO_CONTROL_IN_THIS_BOUNDED_SEARCH"};
}
