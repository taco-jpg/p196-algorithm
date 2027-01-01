return async function(H,coreRaw,stageIndexRaw,endpointRaw,get){
const E=JSON.stringify,checks=[];function ok(name,v){checks.push({name,pass:!!v});if(!v)throw Error("HISTORY_VERSION:"+name);}
const core=JSON.parse(coreRaw),I=JSON.parse(stageIndexRaw),endpoint=JSON.parse(endpointRaw);
ok("fixed-before",core.before==="7ef6c9c8360672fd8058a93b540b408f06e7dc3a"||core.before.commit==="7ef6c9c8360672fd8058a93b540b408f06e7dc3a");
ok("fixed-after",core.after==="54da205c5da1f573e5b4916d997c5ef56d7c4ddd"||core.after.commit==="54da205c5da1f573e5b4916d997c5ef56d7c4ddd");
ok("exact-99-stages",I.stages.length===99&&core.ordered_commit_providers.length===100);
const commits=core.ordered_commit_providers.map((x,i)=>{ok("commit-provider:"+i,E(H.pin(x.complete_provider_utf8))===E(x.identity));return JSON.parse(x.complete_provider_utf8);});
for(let i=1;i<commits.length;i++)ok("sole-parent-chain:"+i,commits[i].parents.length===1&&commits[i].parents[0].sha===commits[i-1].sha);
const tuple=x=>x===null?null:[x.mode,x.type,x.sha,x.size],seen=new Map(),initial=new Map(),current=new Map(),stageSummaries=[],counts={A:0,M:0,D:0};
function safe(p){return typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===""||x==="."||x==="..");}
function record(path,t,occ){if(t===null)return;ok("typed-tuple:"+occ.stage+":"+occ.side+":"+path,/^(100644|100755|120000)$/.test(t[0])&&t[1]==="blob"&&/^[0-9a-f]{40}$/.test(t[2])&&Number.isSafeInteger(t[3])&&t[3]>=0);const k=E([path,t]);let r=seen.get(k);if(!r){r={path,tuple:t,occurrences:[]};seen.set(k,r);}r.occurrences.push(occ);}
for(let i=0;i<I.stages.length;i++){
 const s=I.stages[i],raw=await get(s.delta.role,s.delta.identity);ok("whole-stage:"+s.label,E(H.pin(raw))===E(s.delta.identity));const D=JSON.parse(raw);
 ok("stage-order:"+s.label,s.label===String(i+1).padStart(3,"0")&&D.label===s.label);
 ok("stage-input:"+s.label,D.before.commit===commits[i].sha&&D.before.tree===commits[i].tree.sha&&D.after.commit===commits[i+1].sha&&D.after.tree===commits[i+1].tree.sha);
 const paths=new Set(),eventCounts={A:0,M:0,D:0};
 for(const c of D.changes){
  ok("safe-unique-path:"+s.label+":"+c.path,safe(c.path)&&!paths.has(c.path));paths.add(c.path);
  const a=tuple(c.before),b=tuple(c.after),kind=a===null?"A":b===null?"D":"M";
  ok("actual-change-kind:"+s.label+":"+c.path,c.kind===kind&&E(a)!==E(b));
  if(!initial.has(c.path)){initial.set(c.path,a);current.set(c.path,a);}
  ok("ordered-before-image:"+s.label+":"+c.path,E(current.get(c.path))===E(a));
  record(c.path,a,{stage:s.label,commit:D.before.commit,side:"before",kind});
  record(c.path,b,{stage:s.label,commit:D.after.commit,side:"after",kind});
  current.set(c.path,b);counts[kind]++;eventCounts[kind]++;
 }
 ok("stage-counts:"+s.label,E(eventCounts)===E(s.counts));stageSummaries.push({label:s.label,before:D.before,after:D.after,delta:s.delta,result:s.result,counts:eventCounts});
}
const computed=[...current].filter(([p,t])=>E(t)!==E(initial.get(p))).map(([path,t])=>({path,before:initial.get(path),after:t})).sort((a,b)=>a.path.localeCompare(b.path));
const expected=endpoint.changes.map(c=>({path:c.path,before:tuple(c.before),after:tuple(c.after)})).sort((a,b)=>a.path.localeCompare(b.path));
ok("complete-endpoint-domain",E(computed)===E(expected));
ok("endpoint-commits",endpoint.before.commit===commits[0].sha&&endpoint.after.commit===commits.at(-1).sha);
const versions=[...seen.values()].sort((a,b)=>a.path.localeCompare(b.path)||E(a.tuple).localeCompare(E(b.tuple))).map((r,index)=>({...r,index}));
const result={schema:"p196.fixed7ef6c9-54da20.complete-original-versions.v1",before:commits[0].sha,after:commits.at(-1).sha,ordered_commit_count:99,counts:{events:counts,unique_paths:current.size,unique_path_versions:versions.length,unique_typed_contents:new Set(versions.map(r=>E(r.tuple))).size,beforeimage_versions:versions.filter(r=>r.occurrences.some(x=>x.side==="before")).length,endpoint_changes:expected.length},versions,stage_summaries:stageSummaries,qualification:"Complete original path/version and intermediate before-image domain. Typed Git identity preservation only for opaque bodies; status/native acceptance is separate.",original_Actions_requests:0};
return{result,proof:{schema:"p196.fixed7ef6c9-54da20.complete-original-versions-proof.v1",status:"PASS",inputs:{core:H.pin(coreRaw),stage_index:H.pin(stageIndexRaw),endpoint:H.pin(endpointRaw)},output:H.pin(JSON.stringify(result,null,2)+"\n"),conditions:checks.length,checks}};
};
