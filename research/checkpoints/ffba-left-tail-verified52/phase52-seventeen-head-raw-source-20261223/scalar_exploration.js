// Preliminary finite scalar exploration; the Lean theorem is the proof obligation.
const rows=[];
for(let a=0;a<=18;a++)for(let t=0;t<=1;t++)for(let v=0;v<=1;v++){
  if(Math.floor((a+t)/10)!==1)continue;
  const b=a%10+(a+t)%10,r=Math.floor((b+v)/10),p=(b+1)%10+5+r;
  if((p===5||p===7)&&b<=18)rows.push({p,a,b,t,r,v});
}
console.log(JSON.stringify(rows,null,2));
