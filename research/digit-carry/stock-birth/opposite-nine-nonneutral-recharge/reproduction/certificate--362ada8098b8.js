// Exact arithmetic audit; not a Lean certificate.
function audit(){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(x)=>{if(!x)throw Error("audit failed")};
 const cal=[1,0,1,0], cap=[[17,18,5],[8,17,14],[17,15,9],[8,14,6],[17,8,13]];
 const tile=[[4,4,5,9,9,5],[4,13,5,9,9,5],[4,4,5,18,18,5],[4,13,5,18,18,5],[4,4,14,18,18,5],[4,13,14,18,18,5]];
 const body=[tile[0],[9,8,9,14,18,14],[9,18,9,9,18,9],[0,9,9,0,9,9],[0,18,18,0,18,18]];
 const cut=[[0,0,5],[1,0,0],[1,1,0],[0,0,0]];
 function edge(port,q,qout){
  let paths=[[]];
  for(let t=0;t<4;t++){
   const [l,h,d]=port[t],g=cal[t], L=Math.floor((q[t]+l)/10), a=(q[t]+l)%10;
   let opts=[];
   for(const H of [0,1]){
    let b=(q[t]+H)%10;
    if(Math.floor((q[t]+H)/10)===h && a+(g?d:b)===qout[t])opts.push([L,H,g?b:0]);
   }
   paths=paths.flatMap(p=>opts.map(v=>p.concat([v])));
  }
  return paths;
 }
 function walk(start,rows){
  let paths=[start];
  for(let i=0;i<rows[0].length;i++)paths=paths.flatMap(p=>edge(p,rows.slice(0,4).map(r=>r[i]),rows.slice(1).map(r=>r[i])));
  return paths;
 }
 for(const w of tile)ck(walk(cut,[w,...body.slice(1)]).some(p=>eq(p,cut)));
 ck(walk(cal.map(g=>[0,g,g]),cap).some(p=>eq(p,cut)));
 function cyc(q,g){
  const n=q.length; let l=Number([...q].reverse().find(x=>x!==9)>9),h=Number(q.find(x=>x!==9)>9),A=[],B=Array(n),ls=[],hs=Array(n);
  const l0=l,h0=h;
  for(let i=0;i<n;i++){ls.push(l);A.push((q[i]+l)%10);l=Math.floor((q[i]+l)/10);}
  for(let i=n-1;i>=0;i--){B[i]=(q[i]+h)%10;h=Math.floor((q[i]+h)/10);hs[i]=h;}
  ck(l===l0&&h===h0);
  return [A.map((a,i)=>a+B[(i+n-g)%n]),A.map((a,i)=>[ls[i],hs[i],g?B[(i+n-1)%n]:0])];
 }
 let m=7,c=null;
 for(let t=0;t<4;t++){
  let [z,p]=cyc(body[t],cal[t]);ck(eq(z,body[t+1])&&eq(p[0],cut[t]));
  let [l,h,d]=p[m%6];
  if(c===null){ck(l===h);if(cal[t])c=2*d;}
  else {let C=(c+l)%10;ck(Math.floor((c+l)/10)===h);if(cal[t]){ck(C+d===z[m%6]);m++;c=null;}else c=2*C;}
  ck(eq([m,c],[[7,8],[7,18],[8,null],[8,null]][t]));
 }
 function realize(q){
  let hi=q.map(x=>Math.max(0,x-9)),lo=q.map((x,i)=>x-hi[i]);
  return BigInt(hi.concat(lo.reverse()).join(""));
 }
 function fold(s){let a=[...s].map(Number),m=Math.floor(a.length/2);return [a.slice(0,m).map((x,i)=>x+a[a.length-1-i]),a.length%2?2*a[m]:null];}
 let count=0;
 function run(w){
  let n=realize(cap[0].concat(w,[4])),m=w.length+1;
  for(let t=0;t<=4;t++){
   const s=n.toString(),rev=[...s].reverse().join("");
   let len=m+(t>=3?1:0),q=t===0?w.concat([4]):Array.from({length:len},(_,i)=>body[t][i%6]);
   ck(eq(fold(s),[cap[t].concat(q),[null,8,18,null,null][t]]));ck(s!==rev);
   if(t<4){const z=n+BigInt(rev);ck(z.toString().length-s.length===cal[t]);n=z;}
  }
  count++;
 }
 function words(k,w){if(k===0){run(w);return;}for(const v of tile)words(k-1,w.concat(v));}
 for(let k=1;k<=4;k++)words(k,[]);
 ck(count===1554);
 // No genuine flat predecessor of prefix 17,18.
 let candidates=[[0,0]];
 for(const y of [17,18]){
  let next=[];
  for(const [l,h] of candidates)for(let q=0;q<=18;q++)for(const H of [0,1]){
   let L=Math.floor((q+l)/10),a=(q+l)%10,b=(q+H)%10;
   if(Math.floor((q+H)/10)===h&&a+b===y)next.push([L,H]);
  }
  candidates=next;
 }
 ck(candidates.length===0);
 return {tileLoops:6,concreteSeeds:count,exactDecimalTransitions:4*count,nonpalindromicRows:5*count,flatPrefixPredecessors:0};
}
console.log(audit());
