return async function(H,R,P,store,load,limit=6){
 const order=load("Main32:chronological-order"),published=load("Main32:history:published-stage-ids")||[],pending=order.filter(x=>!published.includes(x)).slice(0,limit),stages=[];
 for(let i=0;i<pending.length;i+=2){const rs=await Promise.allSettled(pending.slice(i,i+2).map(async sha=>{const d=load("Main32:commit:"+sha).parsed,p=await R.get("commit",d.parents[0].sha),delta=await R.diff(p.parsed.tree.sha,d.tree.sha);return{commit:sha,tree:d.tree.sha,ordered_parents:d.parents.map(x=>x.sha),first_parent_tree:p.parsed.tree.sha,delta};}));for(const r of rs){if(r.status!=="fulfilled")throw r.reason;stages.push(r.value);}}
 if(!stages.length)return{complete:true,stageCount:published.length};
 const groups=[];let buf=[],bytes=0;for(const s of stages){const n=H.utf8(JSON.stringify(s)).length;if(buf.length&&bytes+n>2500000){groups.push(buf);buf=[];bytes=0;}buf.push(s);bytes+=n;}if(buf.length)groups.push(buf);
 for(const group of groups){const idx=(load("Main32:history:part-locators")||[]).length,key="Main32:history:hosted:part-"+idx;
 const value={schema:"p196-main32-complete-original-history-part-v2",part_index:idx,graph:load("Main32:original:hosted:graph").identity,unknown_pre_reset_whole_publication:load("Main32:recovery:unknown-publication").identity,complete_stages:group,qualification:"Complete fixed chronological typed before/after entries and operations, recovered after runtime reset. This is a distinct split handoff; the prior unknown whole-blob publication is not repeated. Whole raw-tree identities are checked, with exact accepted typed entries reused where available."},text=JSON.stringify(value)+"\n",pin=H.pin(text);
 store(key+":author-intent",{identity:pin,stage_ids:group.map(s=>s.commit)});notify({immutable_history_part_intent:pin,part:idx,stages:group.length});
 if(!load(key))await P.publish(text,key);
 const locs=load("Main32:history:part-locators")||[];locs.push({part_index:idx,identity:load(key).identity,stage_ids:group.map(s=>s.commit),operations:group.reduce((n,s)=>n+s.delta.operations.length,0),raw_pairs:group.reduce((n,s)=>n+s.delta.raw_pairs.length,0)});store("Main32:history:part-locators",locs);
 const versions=load("Main32:history:typed-versions")||[];for(const s of group)for(const o of s.delta.operations)versions.push({commit:s.commit,tree:s.tree,first_parent:s.ordered_parents[0],path:o.path,kind:o.kind,before:o.before,after:o.after});store("Main32:history:typed-versions",versions);
 published.push(...group.map(s=>s.commit));store("Main32:history:published-stage-ids",published);
 }
 return{complete:published.length===order.length,stageCount:published.length,total:order.length,parts:load("Main32:history:part-locators"),operationRows:load("Main32:history:typed-versions").length};
}