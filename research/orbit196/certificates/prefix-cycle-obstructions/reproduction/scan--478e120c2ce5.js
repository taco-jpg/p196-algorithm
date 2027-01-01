// Independent source-level arithmetic diagnostic only; not Lean proof evidence.
function advance(a,b,c,e) {
  let l1=Math.floor(a/10),l2=Math.floor((b+l1)/10);
  let d0=a%10,d1=(b+l1)%10,d2=(c+l2)%10;
  let r2=Math.floor((c+e)/10),r1=Math.floor((b+r2)/10);
  let g=Math.floor((a+r1)/10),h0=(a+r1)%10,h1=(b+r2)%10,h2=(c+e)%10;
  return g===0 ? [d0+h0,d1+h1,d2+h2] : [d0+1,d1+h0,d2+h1];
}
let starts=0,endpoints=0,closed=0,bad=0;
for(let a=1;a<=18;a++)for(let b=0;b<19;b++)for(let c=0;c<19;c++){
  starts++;
  let p=[[a,b,c]];
  for(let j=0;j<6;j++)p=p.flatMap(([x,y,z])=>[0,1].map(e=>advance(x,y,z,e)));
  endpoints+=p.length;
  closed+=p.filter(([x,y,z])=>x===a&&y===b&&z===c).length;
  bad+=p.filter(([x,y,z])=>x<1||x>18||y>18||z>18).length;
}
const result={starts,endpoints,closed,bad};
