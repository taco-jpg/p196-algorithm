function thirdPlacementFourColumnScalar() {
const div=x=>Math.floor(x/10),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function inversePrefix(target,head,grow){
 const initial=[];for(let h1=0;h1<=1;h1++)if(div(head+h1)===grow&&((grow?head+1-10*div(head):2*head+h1)===target[0]))initial.push({row:[head],low:[0,div(head)],high:[grow,h1]});
 let states=initial;const sizes=[states.length];
 for(let i=1;i<4;i++){const next=[];for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
  const lo=s.low[i],hi=s.high[i],ln=div(x+lo);if(div(x+z)!==hi)continue;
  const out=(x+lo)%10+(grow?(s.row[i-1]+hi)%10:(x+z)%10);
  if(out!==target[i])continue;next.push({row:[...s.row,x],low:[...s.low,ln],high:[...s.high,z]});}
 states=next;sizes.push(states.length);
 }return{target,head,grow,sizes,states};
}
const a=inversePrefix([2,4,17,14],1,0);if(a.states.length!==1)throw Error("a");
const q=a.states.flatMap(a=>inversePrefix(a.row,10,1).states.map(q=>({a,q})));
const r=q.flatMap(p=>inversePrefix(p.q.row,5,0).states.map(r=>({...p,r})));
const s=r.flatMap(p=>inversePrefix(p.r.row,2,0).states.map(s=>({...p,s})));
const t=s.flatMap(p=>inversePrefix(p.s.row,1,0).states.map(t=>({...p,t})));
const u=t.flatMap(p=>inversePrefix(p.t.row,10,1).states.map(u=>({...p,u})));
const exact={a:[1,2,8,17],q:[10,10,7,9],r:[5,5,3,9],s:[2,12,11,9],t:[1,6,5,9]};
if(u.length!==8||!u.every(p=>Object.entries(exact).every(([k,v])=>eq(p[k].row,v))))throw Error("prefix claim");
return{schema:"p196-third-placement-four-column-scalar-v1",status:"COMPUTATIONAL_LOCAL_NECESSARY_CONSTRAINTS_NOT_LEAN_VERIFIED",scope:"Only columns0..3 with supplied uG/tNG/sNG/rNG/qG/aNG clocks, heads10/1/2/5/10/1 and b prefix2/4/17/14. No row width/centre completion, occurrence or full target search.",layerCounts:{a:a.states.length,q:q.length,r:r.length,s:s.length,t:t.length,u:u.length},a:a.states,q,r,s,t,u,necessaryPrefix:exact,sourceHeads:{u:10,t:1,s:2,r:5,q:10,a:1,b:2},bPrefix:[2,4,17,14],actions:{census:false,native:false,accepted_proof_replay:false}};
}