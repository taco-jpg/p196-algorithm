async function publishReviewedFiles(key,files,message,knownPins={},existingPaths=[]){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
if(load(key+"_published"))throw Error("Already published "+key);
const parent=load("root198_latest_ref").object.sha,base=load("root198_latest_tree"),paths=Object.keys(files),pins={};
for(const p of paths){if(typeof files[p]!=="string")throw Error("Nontext body "+p);pins[p]=knownPins[p]||H.fingerprint(files[p]);}
store(key+"_files",files);store(key+"_pins",pins);
const tree=u(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:base,tree_elements:paths.map(path=>({path,mode:"100644",type:"blob",...(existingPaths.includes(path)?{sha:pins[path].git_blob_sha1}:{content:files[path]})}))}));
store(key+"_tree_create_response",tree);if(typeof tree.sha!=="string")throw Error("Tree creation failed");
const commit=u(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:parent,tree_sha:tree.sha,message}));
store(key+"_commit_create_response",commit);if(typeof commit.sha!=="string")throw Error("Commit creation failed");
const candidate={parent,tree:tree.sha,commit:commit.sha};store(key+"_candidate",candidate);
const rows=[];
for(let i=0;i<paths.length;i+=8){
const group=paths.slice(i,i+8),rs=await Promise.allSettled(group.map(async path=>{
const v=u(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path,ref:commit.sha,encoding:"utf-8"}));
return{path,pass:v.content===files[path]&&v.sha===pins[path].git_blob_sha1,git_blob_sha1:v.sha,expected_git_blob_sha1:pins[path].git_blob_sha1};}));
for(let j=0;j<rs.length;j++)rows.push(rs[j].status==="fulfilled"?rs[j].value:{path:group[j],pass:false,error:String(rs[j].reason)});
store(key+"_readback",rows);}
if(rows.some(x=>!x.pass))throw Error("Whole readback incomplete:"+rows.filter(x=>!x.pass).map(x=>x.path).join(","));
const moved=u(await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"p196-custody/f86-v163-recovery",expected_sha:parent,force:false,sha:commit.sha}));
store(key+"_ref_update_response",moved);if(moved.success!==true)throw Error("CAS ref update failed");
const out={...candidate,whole_readbacks:rows.length};store(key+"_published",out);
store("root198_latest_ref",{ref:"refs/heads/p196-custody/f86-v163-recovery",object:{sha:commit.sha,type:"commit"}});store("root198_latest_tree",tree.sha);return out;
}
