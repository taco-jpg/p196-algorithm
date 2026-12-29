async function recoverCurrentCompositionBodies(scope,limit=24){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),idx=load("root"+scope+"_control_member_index"),cf=load("root"+scope+"_controller_files")||{},cache=load("root797_whole_text_by_git")||{},checks=load("root"+scope+"_whole_origin_recovery_checks")||[];
for(const m of idx.members)if(typeof cache[m.git_blob_sha1]==="string")cf[m.path]=cache[m.git_blob_sha1];
const missing=idx.members.filter(m=>cf[m.path]===undefined),todo=[...new Map(missing.map(m=>[m.git_blob_sha1,m])).values()].slice(0,limit);
const rs=await Promise.allSettled(todo.map(async m=>{let response,origin;const o=m.origin||{};
if(scope==="237"&&o.kind==="literal_carrier_member"&&o.carrier?.publication==="05532f34057475b0847f69692bf93e7abd03905b"){origin={commit:o.carrier.publication,path:"research/checkpoints/thirteen-complete-successor-pending-preparation237-history/"+o.selector[1]};response=u(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path:origin.path,ref:origin.commit,encoding:"utf-8"}));}
else{origin={blob_sha:m.git_blob_sha1};response=u(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:m.git_blob_sha1}));}
if(typeof response.content!=="string")throw Error("Missing whole body "+m.path);const p=H.fingerprint(response.content);if(["bytes","sha256","git_blob_sha1"].some(k=>p[k]!==m[k]))throw Error("Whole identity mismatch "+m.path);return{sha:m.git_blob_sha1,body:response.content,check:{path:m.path,origin,pass:true,...p,no_prior_proof_suite_repeated:true}};}));
rs.forEach((r,i)=>{if(r.status==="fulfilled"){cache[r.value.sha]=r.value.body;checks.push(r.value.check);}else checks.push({path:todo[i].path,pass:false,error:String(r.reason)});});
for(const m of idx.members)if(typeof cache[m.git_blob_sha1]==="string")cf[m.path]=cache[m.git_blob_sha1];
store("root"+scope+"_controller_files",cf);store("root797_whole_text_by_git",cache);store("root"+scope+"_whole_origin_recovery_checks",checks);
return{scope,total:idx.members.length,materialized:Object.keys(cf).length,new_reads:rs.filter(r=>r.status==="fulfilled").length,failures:checks.filter(c=>!c.pass)};
}
