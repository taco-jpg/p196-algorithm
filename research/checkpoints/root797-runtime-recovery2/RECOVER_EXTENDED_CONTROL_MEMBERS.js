async function recoverExtendedControlMembers(scope,limit=40){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
const idx=load("root"+scope+"_control_member_index"),cf=load("root"+scope+"_controller_files")||{},cache=load("root797_whole_text_by_git")||{},rows=load("root"+scope+"_whole_origin_recovery_checks")||[];
for(const m of idx.members)if(cache[m.git_blob_sha1]!==undefined)cf[m.path]=cache[m.git_blob_sha1];
const unique=[...new Map(idx.members.filter(m=>cf[m.path]===undefined).map(m=>[m.git_blob_sha1,m])).values()];
unique.sort((a,b)=>Number(!!(a.original_baseline_path||a.retained_original_path))-Number(!!(b.original_baseline_path||b.retained_original_path)));
const todo=unique.slice(0,limit),rs=await Promise.allSettled(todo.map(async m=>{
const o=m.origin||{},repo="taco-jpg/p196-algorithm";let r,origin;
if(m.original_baseline_path){origin={commit:"522131d5e1c61b73e6e1d1d7a03116da4988c0e4",path:"research/checkpoints/thirteen-seven-contraction-core-hosted236-repair01/"+m.original_baseline_path};}
else if(m.retained_original_path){origin={commit:"9d28b9891a70c1eedd7d64d0fa43e40ec05f590d",path:"research/checkpoints/twelve-middle-successor-core-hosted238/"+m.retained_original_path};}
else if(o.kind==="standalone_git_blob"||o.kind==="standalone_blob"){origin={blob_sha:o.blob_sha||o.blob||m.git_blob_sha1};}
else if(o.commit&&o.path)origin={commit:o.commit,path:o.path};
else throw Error("Unresolved actual origin "+m.path+" "+o.kind);
if(origin.path)r=u(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:repo,path:origin.path,ref:origin.commit,encoding:"utf-8"}));
else r=u(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:origin.blob_sha}));
if(typeof r.content!=="string")throw Error("Missing body "+m.path);
const p=H.fingerprint(r.content);if(["bytes","sha256","git_blob_sha1"].some(k=>p[k]!==m[k]))throw Error("Whole origin mismatch "+m.path);
return{sha:m.git_blob_sha1,body:r.content,check:{path:m.path,origin,pass:true,...p,old_suite_repeated:false}};
}));
rs.forEach((r,i)=>{if(r.status==="fulfilled"){cache[r.value.sha]=r.value.body;rows.push(r.value.check);}else rows.push({path:todo[i].path,pass:false,error:String(r.reason)});});
for(const m of idx.members)if(cache[m.git_blob_sha1]!==undefined)cf[m.path]=cache[m.git_blob_sha1];
store("root"+scope+"_controller_files",cf);store("root797_whole_text_by_git",cache);store("root"+scope+"_whole_origin_recovery_checks",rows);
return{scope,materialized:Object.keys(cf).length,total:idx.members.length,uniqueReads:rs.filter(x=>x.status==="fulfilled").length,failures:rows.filter(x=>!x.pass)};
}
