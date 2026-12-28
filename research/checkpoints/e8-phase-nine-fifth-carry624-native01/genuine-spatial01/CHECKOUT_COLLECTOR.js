async function collectFifthCheckout(packet,F,candidate,parent,baseline,getTree){
 const inflight=new Map(),nodes=new Map();
 async function tree(id){if(!inflight.has(id))inflight.set(id,getTree(id).then(v=>{nodes.set(id,v);return v;}));return inflight.get(id);}
 async function resolve(root,path){let sha=root;const chain=[];const ps=path.split("/");for(let i=0;i<ps.length;i++){const t=await tree(sha),e=t.tree.find(x=>x.path===ps[i]);if(!e)throw Error("Missing exact path "+path+" at "+ps[i]);chain.push({tree:sha,component:ps[i],entry:e});if(i===ps.length-1)return{path,entry:e,chain};if(e.type!=="tree")throw Error("Non-directory "+path);sha=e.sha;}throw Error("Empty path");}
 const runtime=F.runtime_consumers.value.entries;
 const observations=await Promise.allSettled(runtime.map(async r=>({expected:r,current:await resolve(candidate.tree.sha,r.path),...(r.kind==="FRESH_CANONICAL_FIXED_ROOT149_LEAF"?{parent:await resolve(parent.tree.sha,r.path),baseline:await resolve(baseline.tree.sha,r.path)}:{})})));
 const current=[];for(const r of observations){if(r.status==="rejected")throw r.reason;current.push(r.value);}
 const controls=[];for(const [role,c] of Object.entries(F.baseline_packet.value.controls)){if(c.path)controls.push({role,expected:c,actual:await resolve(baseline.tree.sha,c.path)});}
 return{schema:"e8-fifth-native01-genuine-checkout-metadata-v1",candidate:candidate.sha,parent:parent.sha,baseline:baseline.sha,current,baseline_controls:controls,nodes:[...nodes.values()],opaque_body_reads:0,original_archive_requests:0,local_source_gets:0,refs:0};
}
