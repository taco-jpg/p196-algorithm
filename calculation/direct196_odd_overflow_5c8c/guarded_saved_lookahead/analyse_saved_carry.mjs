// Existing complete edge records only. Unknown outgoing rows are never queried.
function savedReachableCarryRange(knownPairs,seeds){
 const known=new Map(knownPairs),Cg=s=>{const p=JSON.parse(s);return 4*(p[7][0]+p[7][1])+2*(p[8][0]+p[8][1])+p[9][0]+p[9][1];};
 const reports=[];
 for(const seed of seeds){
  const q=[],seen=new Set();function add(s,m,parent,e,si){const k=s+"|"+m;if(seen.has(k))return;seen.add(k);q.push({state:s,mask:m,parent,edge:e,seed_index:si});}
  seed.states.forEach((x,i)=>add(x.state,x.mask,null,null,i));let mn=Infinity,mx=-Infinity,arg=null,count=0;
  for(let h=0;h<q.length;h++){const s=q[h];if(s.mask===7){const c=Cg(s.state);count++;if(c<mn){mn=c;arg=h;}mx=Math.max(mx,c);}for(let i=0;i<(known.get(s.state)||[]).length;i++){const e=known.get(s.state)[i],b=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);add(e.to,s.mask|b,h,{...e,index:i},s.seed_index);}}
  let witness=null;if(arg!==null){const path=[];for(let h=arg;q[h].parent!==null;h=q[h].parent)path.push({from:q[q[h].parent].state,...q[h].edge});path.reverse();witness={seed:seed.states[q[arg].seed_index],seed_depth:seed.depth,path,final:q[arg].state,C_G:mn,final_outgoing_complete:known.has(q[arg].state)};}
  reports.push({m:seed.m,b:seed.b,visited:q.length,unknown_endpoints:q.filter(x=>!known.has(x.state)).length,full_mask_nodes:count,min_C_G:count?mn:null,max_C_G:count?mx:null,witness});
 }
 return{status:"SAVED_EXACT_RELATION_ONLY_NOT_ALL_WIDTH",original_queries:0,reports};
}

export { savedReachableCarryRange };
