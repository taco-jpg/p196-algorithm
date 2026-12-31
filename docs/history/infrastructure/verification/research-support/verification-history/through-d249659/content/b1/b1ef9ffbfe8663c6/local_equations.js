
function nongrowing(head){
 let rows=[{q:[],low:[0],far:[0]}];
 for(let i=0;i<head.length;i++){
  const out=[];
  for(const r of rows)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
   const lo=r.low[i],hi=r.far[i],next=Math.floor((x+lo)/10);
   if(Math.floor((x+z)/10)!==hi)continue;
   if((x+lo)%10+(x+z)%10!==head[i])continue;
   out.push({q:[...r.q,x],low:[...r.low,next],far:[...r.far,z]});
  }rows=out;
 }return rows;
}
function growing(head){
 let rows=[];
 for(let x=1;x<=18;x++)for(let z=0;z<2;z++){
  if(1+x%10!==head[0]||Math.floor((x+z)/10)!==1)continue;
  rows.push({q:[x],low:[0,Math.floor(x/10)],far:[1,z]});
 }
 for(let i=1;i<head.length;i++){
  const out=[];
  for(const r of rows)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
   const lo=r.low[i],hi=r.far[i],next=Math.floor((x+lo)/10);
   if(Math.floor((x+z)/10)!==hi)continue;
   if((x+lo)%10+(r.q[i-1]+hi)%10!==head[i])continue;
   out.push({q:[...r.q,x],low:[...r.low,next],far:[...r.far,z]});
  }rows=out;
 }return rows;
}
const probes=[[3,9,18],[7,9,17],[7,10,7,1],[7,14,17,8]];
const local=probes.map(head=>({head,ng:nongrowing(head),g:growing(head)}));
const bounds=[];
for(const head of [[7,14,17,8],[7,10,2,14],[7,10,2,16]]){
 const all=[];
 for(let fifth=0;fifth<=18;fifth++)for(const r of growing([...head,fifth]))all.push({fifth,...r});
 bounds.push({head,count:all.length,minimum:Math.min(...all.map(x=>x.fifth)),maximum:Math.max(...all.map(x=>x.fifth)),profiles:all});
}
const cuts=[];
for(let p=0;p<2;p++)for(let j=p;j<2;j++)for(let b=0;b<2;b++)for(let u=0;u<2;u++)for(let c=0;c<2;c++)for(let f=0;f<2;f++){
 const head=[15,9*p,6+9*j,3+5*b+9*c,7+u-5*b+9*f];
 const pred=nongrowing(head);
 const selected=pred.filter(r=>JSON.stringify(r.q.slice(0,3))!==JSON.stringify([7,9,17]));
 const next=selected.flatMap(r=>growing(r.q).map(x=>({first:r,second:x})));
 const proposed=(p===0&&j===1&&b===0&&c===0)||(p===1&&b===1&&c===1)||(p===0&&j===0&&b!==c&&f===0);
 cuts.push({p,j,b,u,c,f,head,pred,selected,next_count:next.length,proposed_cut:proposed});
}
const violating=cuts.filter(r=>r.proposed_cut&&r.next_count!==0);
return{schema:"p196-g15-targeted-incoming-equations.v1",status:"ACTUAL_BOUNDED_JAVASCRIPT_LOCAL_EQUATIONS_SOURCE_ONLY",local,bounds,cuts,proposed_count:cuts.filter(r=>r.proposed_cut).length,violating,qualification:"Original low-digit/carry equations only. No actual occurrence or generic branch exclusion follows from local surviving rows. The removal of the 7,9,17 first predecessor and rejection of all second incoming NG modes require the separate actual-history Lean arguments. No accepted certificate, orbit, or inverse closure is rerun."};
