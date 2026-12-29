async function recoverControlMembers(scope,limit=30){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
const idx=load("root"+scope+"_control_member_index"), fresh=load("root"+scope+"_control_current_carrier").files,files=load("root"+scope+"_controller_files")||{},rows=load("root"+scope+"_recovery_member_checks")||[];
for(const m of idx.members){if(fresh[m.path]!==undefined&&!Object.hasOwn(files,m.path)){const p=H.fingerprint(fresh[m.path]);if(["bytes","sha256","git_blob_sha1"].some(k=>p[k]!==m[k]))throw Error("Fresh body mismatch "+m.path);files[m.path]=fresh[m.path];}}
const todo=idx.members.filter(m=>!Object.hasOwn(files,m.path)).slice(0,limit),results=await Promise.allSettled(todo.map(async m=>{
const o=m.origin,repo="taco-jpg/p196-algorithm";let r;if(o.commit&&o.path)r=u(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:o.path,ref:o.commit,encoding:"utf-8"}));else r=u(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:o.blob_sha||m.git_blob_sha1}));
if(typeof r.content!=="string")throw Error("Missing content "+m.path);const p=H.fingerprint(r.content);if(["bytes","sha256","git_blob_sha1"].some(k=>p[k]!==m[k]))throw Error("Whole mismatch "+m.path);return{path:m.path,body:r.content,check:{path:m.path,pass:true,...p,origin:o,reason:"exact runtime-cache recovery; old suite not rerun"}};}));
results.forEach((r,i)=>{if(r.status==="fulfilled"){files[r.value.path]=r.value.body;rows.push(r.value.check);}else rows.push({path:todo[i].path,pass:false,error:String(r.reason)});});
store("root"+scope+"_controller_files",files);store("root"+scope+"_recovery_member_checks",rows);return{materialized:Object.keys(files).length,total:idx.members.length,newRead:results.filter(r=>r.status==="fulfilled").length,failures:rows.filter(r=>!r.pass)};
}
