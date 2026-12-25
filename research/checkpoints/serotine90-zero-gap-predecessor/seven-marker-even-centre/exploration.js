"use strict";
// Exploratory exact small-integer folded columns; no original196 reachability claim.
const step = q=>{let c=0;const digits=[];const carries=[0];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);carries.push(c);}if(c)digits.push(c);return{row:digits.map((x,i)=>x+digits[digits.length-1-i]),carry:c,carries,output:digits};};
const results=[];
for(const j of [6,7,8,9,10,11,12]){
 for(let x=0;x<=18;x++){
  const q=Array(2*j+4).fill(9);q[2]=q[q.length-3]=10;q[j]=q[q.length-1-j]=7;q[j+1]=q[j+2]=x;
  let row=q; const history=[q], flags=[];
  for(let t=0;t<5;t++){const a=step(row);flags.push(a.carry);row=a.row;history.push(row);}
  results.push({j,x,flags,history,finalMax:Math.max(...row),good:flags.join("")==="11000"&&row.every(a=>a<=9),value_mod3:q.reduce((a,b)=>(a+b)%3,0)});
 }
}
console.log(JSON.stringify(results,null,2));
