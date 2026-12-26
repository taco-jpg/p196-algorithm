function inverseFoldedRows(q,limit=20000) {
 const key=x=>x.join(",");
 if(!q.length||q.some((v,i)=>!Number.isInteger(v)||v<0||v>18||v!==q[q.length-1-i]))throw Error("invalid target row");
 const found=[],seen=new Set();let truncated=false,examined=0;
 const forward=p=>{let c=0;const d=[];for(const x of p){const y=x+c;d.push(y%10);c=Math.floor(y/10);}if(c)d.push(c);return d.map((v,i)=>v+d[d.length-1-i]);};
 const add=(half,mid,L,growth)=>{const p=mid===null?[...half,...half.slice().reverse()]:[...half,mid,...half.slice().reverse()];if(p.length!==L||p[0]<1||L%2&&p[Math.floor(L/2)]%2)throw Error("bad admissible inverse");if(key(forward(p))!==key(q))throw Error("inverse forward mismatch");const k=key(p);if(!seen.has(k)){seen.add(k);found.push({row:p,growth});if(found.length>=limit)truncated=true;}};
 const L=q.length,m=Math.floor(L/2);
 function ng(i,a,b,half) {
  if(truncated)return;examined++;
  if(i===m){if(L%2===0){if(a===b)add(half,null,L,0);}else for(let x=0;x<=18;x+=2){if(i===0&&x===0)continue;if(Math.floor((x+a)/10)===b&&2*((x+a)%10)===q[i])add(half,x,L,0);}return;}
  for(let x=i===0?1:0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(x+y)%10===q[i])ng(i+1,Math.floor((x+a)/10),y,[...half,x]);
 }
 ng(0,0,0,[]);
 const G=q.length-1,gm=Math.floor(G/2);
 function grow(i,a,b,half){
  if(truncated)return;examined++;
  if(i===gm){
   if(G%2===0){if(a===b&&2*((half[half.length-1]+a)%10)===q[i])add(half,null,G,1);}
   else for(let x=0;x<=18;x+=2)if(Math.floor((x+a)/10)===b&&(x+a)%10+(half[half.length-1]+b)%10===q[i])add(half,x,G,1);
   return;
  }
  const prev=half[half.length-1];
  for(let x=0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(prev+b)%10===q[i])grow(i+1,Math.floor((x+a)/10),y,[...half,x]);
 }
 if(G===1){for(let x=2;x<=18;x+=2)if(Math.floor(x/10)===1&&x%10+1===q[0])add([],x,G,1);}
 else if(G>=2)for(let x=1;x<=18;x++)for(let b=0;b<=1;b++)if(Math.floor((x+b)/10)===1&&x%10+1===q[0])grow(1,Math.floor(x/10),b,[x]);
 return{rows:found,truncated,examined};
}

function buildFixedDepthCertificate(target, depth=9, candidateLimit=20000) {
  const nodes=[], seen=new Map(); let local_recursion_states=0, edge_count=0;
  function add(row,d) { const key=d+":"+row.join(","); if(seen.has(key))return seen.get(key); const id=nodes.length; seen.set(key,id); nodes.push({id,remaining_depth:d,row:[...row],predecessors:[]}); return id; }
  add(target,depth);
  for(let i=0;i<nodes.length;i++) { const n=nodes[i]; if(n.remaining_depth===0)continue; const r=inverseFoldedRows(n.row,candidateLimit); if(r.truncated)throw Error("inverse enumeration truncated"); local_recursion_states+=r.examined; for(const p of r.rows){n.predecessors.push({node:add(p.row,n.remaining_depth-1),growth:p.growth});edge_count++;} }
  const statistics=[]; for(let d=depth;d>=0;d--){const x=nodes.filter(n=>n.remaining_depth===d);if(x.length)statistics.push({remaining_depth:d,states:x.length,edges:x.reduce((s,n)=>s+n.predecessors.length,0),dead_ends:x.filter(n=>!n.predecessors.length).length,min_width:Math.min(...x.map(n=>n.row.length)),max_width:Math.max(...x.map(n=>n.row.length))});}
  return {nodes,state_count:nodes.length,edge_count,local_recursion_states,depth_zero_states:nodes.filter(n=>n.remaining_depth===0).length,statistics,truncated:false};
}

const fixedTarget=[7,4,9,9,9,1,9,9,9,17,9,6,1,10,4,4,10,1,6,9,17,9,9,9,1,9,9,9,4,7];
// Reproduction entry point: buildFixedDepthCertificate(fixedTarget,9).
// Exact finite enumeration is computational evidence until completeness and
// certificate replay are proved in Lean. This file asserts no actual196 occurrence.
