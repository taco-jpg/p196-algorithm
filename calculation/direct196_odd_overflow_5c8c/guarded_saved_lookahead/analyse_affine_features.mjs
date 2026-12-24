// Saved feature vectors and exact saved-edge witnesses only. No outgoing enumeration.
function affineCarryCounterexample(cases,target){
 const growth=[1,1,0,0,0,0,1,0,1,0];
 const point=(s)=>{const p=JSON.parse(s);return[p.reduce((a,[l,h,d],j)=>a+2**(9-j)*(10*l-h+(growth[j]?d:0)),0),4*(p[7][0]+p[7][1])+2*(p[8][0]+p[8][1])+p[9][0]+p[9][1]];};
 const nodes=[],seen=new Set();
 for(const c of cases)for(const n of c.frontier)if(n.masks.includes(7)){const p=point(n.state),key=JSON.stringify(p);if(!seen.has(key)){seen.add(key);nodes.push({p,state:n.state,m:c.m,b:c.b,depth:c.depth});}}
 nodes.sort((a,b)=>a.p[0]-b.p[0]||a.p[1]-b.p[1]);
 const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
 const lower=[],upper=[];for(const n of nodes){while(lower.length>=2&&cross(lower.at(-2).p,lower.at(-1).p,n.p)<=0)lower.pop();lower.push(n);}for(let i=nodes.length-1;i>=0;i--){const n=nodes[i];while(upper.length>=2&&cross(upper.at(-2).p,upper.at(-1).p,n.p)<=0)upper.pop();upper.push(n);}
 const hull=lower.slice(0,-1).concat(upper.slice(0,-1));let witness=null;
 for(let i=1;i+1<hull.length;i++){const a=hull[0],b=hull[i],c=hull[i+1],den=cross(a.p,b.p,c.p),wa=cross(target,b.p,c.p),wb=cross(a.p,target,c.p),wc=cross(a.p,b.p,target);if(wa>=0&&wb>=0&&wc>=0&&wa+wb+wc===den){witness={points:[a,b,c],numerators:[wa,wb,wc],denominator:den};break;}}
 return{status:"EXACT_RATIONAL_AFFINE_FEATURE_COUNTEREXAMPLE",features:["Phi","C_G"],original_queries:0,target,distinct_full_mask_points:nodes.length,hull,witness};
}

function recoverAffinePaths(points,caseData,originalData,maskedResult,extensions,completeCache){
 const growth=[1,1,0,0,0,0,1,0,1,0],known=new Map(completeCache);
 const advanceIndex=caseData.stages.findIndex(s=>s.mode==="advance"&&s.width===19&&s.complete),ad=caseData.stages[advanceIndex],prev=caseData.stages[advanceIndex-1].frontier;
 const rawStages=originalData.stages.concat(extensions.filter(s=>s.complete)),ms=maskedResult.masked_stages.concat(caseData.extension_masks);
 const reports=[];
 for(const p of points){
  const end=ad.frontier.find(x=>x.state===p.state);if(!end)throw Error("Missing final state");
  const w19=end.witnesses.find(x=>x.mask===7),from18=prev[w19.from_index],edge19=known.get(from18.state)[w19.edge_index];
  if(edge19.to!==p.state)throw Error("Wrong final edge");
  const wseed=from18.witnesses.find(x=>x.mask===w19.from_mask);
  let idx=wseed.source_index,mask=w19.from_mask;
  const backwards=[{column:18,source:JSON.parse(from18.state),target:JSON.parse(edge19.to),coefficients:edge19.coefficients,route_source:wseed.route,route_target:wseed.route,provenance:{kind:"guarded_cached_advance",source_state:from18.state,cached_edge_index:w19.edge_index}}];
  for(let k=18;k>=1;k--){
   const stage=rawStages.find(s=>s.width===k),mstage=ms.find(s=>s.width===k),w=mstage.witness_predecessors.find(x=>x[0]===idx&&x[1]===mask);
   if(!w)throw Error("Missing mask predecessor at"+k);
   const e=stage.edges[w[4]],a=JSON.parse(e.from),b=JSON.parse(e.to),expected=stage.states[idx];
   if(JSON.stringify(b)!==JSON.stringify(expected))throw Error("Wrong target at"+k);
   backwards.push({column:k-1,source:a.states,target:b.states,coefficients:e.coefficients,route_source:a.route,route_target:b.route,provenance:{kind:k<=16?"original_retained_layer":"root_complete_extension",width:k,edge_index:w[4],source_index:w[2],target_index:idx,source_mask:w[3],target_mask:mask}});
   idx=w[2];mask=w[3];
  }
  const path=backwards.reverse();let acc=0,checks=0;
  for(let i=0;i<path.length;i++){
   const e=path[i];if(e.column!==i)throw Error("Column gap");if(i&&JSON.stringify(path[i-1].target)!==JSON.stringify(e.source))throw Error("State splice");
   for(let j=0;j<10;j++){const [lo,hi,de]=e.source[j],[nl,nh,nd]=e.target[j],x=e.coefficients[j],y=e.coefficients[j+1];
    if(x<0||x>18||nh<0||nh>1||Math.floor((x+nh)/10)!==hi||nl!==Math.floor((x+lo)/10)||nd!==(growth[j]?(x+nh)%10:0)||y!==(x+lo)%10+(growth[j]?de:(x+nh)%10))throw Error("Original local transition mismatch");
    if(i===0&&x===0)throw Error("Initial positivity mismatch");checks++;
   }
   if(e.coefficients[10]!==0&&e.coefficients[10]!==11)throw Error("Nonbinary D");
   for(let j=0;j<11;j++)if(i<originalData.fixed[j].length&&e.coefficients[j]!==originalData.fixed[j][i])throw Error("Fixed prefix mismatch");
   const active=2<=i&&i<originalData.m+3,targets=[];
   if((e.route_source===1||e.route_source===3)&&e.coefficients[5]===9)targets.push(e.route_source);
   if(e.coefficients[5]===((e.route_source===1||e.route_source===2)?14:4))targets.push((e.route_source+1)%4);
   if(active?!targets.includes(e.route_target):e.route_source!==e.route_target)throw Error("Route mismatch");
   acc|=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);e.mask_after=acc;
  }
  if(acc!==7||JSON.stringify(path.at(-1).target)!==p.state)throw Error("Wrong mask or destination");
  const initial=growth.map(g=>[0,g,g?1:0]);if(JSON.stringify(path[0].source)!==JSON.stringify(initial))throw Error("Wrong initial states");
  reports.push({m:6,b:0,depth:19,feature_point:p.p,final_mask:acc,initial_state:initial,final_state:JSON.parse(p.state),path,original_local_checks:checks,route_checks:path.length,row_words:Array.from({length:11},(_,j)=>path.map(e=>e.coefficients[j])),first_high_indices:[3,5,7].map(j=>path.findIndex(e=>e.coefficients[j]>=10)),ordinary_history_claim:false});
 }
 return{status:"EXACT_SAVED_PREFIX_PATHS_COMPUTATIONAL_NOT_NATIVE_ACCEPTANCE",original_transition_queries:0,paths:reports};
}

export { affineCarryCounterexample, recoverAffinePaths };
