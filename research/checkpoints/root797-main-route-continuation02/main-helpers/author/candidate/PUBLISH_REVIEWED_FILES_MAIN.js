async function publishMainReviewedFiles(key,files,message,knownPins={},existingPaths=[]){
const u=eval("("+load("root198_unwrap_code")+")"),H=eval("(function(){"+load("root198_hash_helpers_code")+"})()");
if(typeof key!=="string"||!key.startsWith("root797_main_"))throw Error("Main publication requires an isolated cache key");
const mainRoute=load("root797_main_route_state");
if(!mainRoute||mainRoute.schema!=="p196-root797-main-cas-route-state-v1"||mainRoute.enabled!==true||mainRoute.repository!=="taco-jpg/p196-algorithm"||mainRoute.branch!=="main"||mainRoute.ref!=="refs/heads/main"||typeof mainRoute.expected_sha!=="string"||!/^[0-9a-f]{40}$/.test(mainRoute.expected_sha)||typeof mainRoute.base_tree_sha!=="string"||!/^[0-9a-f]{40}$/.test(mainRoute.base_tree_sha))throw Error("Missing explicit reviewed main route binding");
if(load(key+"_published"))throw Error("Already published "+key);
const parent=mainRoute.expected_sha,base=mainRoute.base_tree_sha,paths=Object.keys(files),pins={};
for(const p of paths){if(typeof files[p]!=="string")throw Error("Nontext body "+p);pins[p]=knownPins[p]||H.fingerprint(files[p]);}
store(key+"_files",files);store(key+"_pins",pins);
const tree=u(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:base,tree_elements:paths.map(path=>({path,mode:"100644",type:"blob",...(existingPaths.includes(path)?{sha:pins[path].git_blob_sha1}:{content:files[path]})}))}));
store(key+"_tree_create_response",tree);if(typeof tree.sha!=="string")throw Error("Tree creation failed");
const commit=u(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:parent,tree_sha:tree.sha,message}));
store(key+"_commit_create_response",commit);if(typeof commit.sha!=="string")throw Error("Commit creation failed");
const candidate={parent,base_tree:base,route_ref:"refs/heads/main",tree:tree.sha,commit:commit.sha};store(key+"_candidate",candidate);
const rows=[];
for(let i=0;i<paths.length;i+=8){
const group=paths.slice(i,i+8),rs=await Promise.allSettled(group.map(async path=>{
const v=u(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path,ref:commit.sha,encoding:"utf-8"}));
return{path,pass:v.content===files[path]&&v.sha===pins[path].git_blob_sha1,git_blob_sha1:v.sha,expected_git_blob_sha1:pins[path].git_blob_sha1};}));
for(let j=0;j<rs.length;j++)rows.push(rs[j].status==="fulfilled"?rs[j].value:{path:group[j],pass:false,error:String(rs[j].reason)});
store(key+"_readback",rows);}
if(rows.some(x=>!x.pass))throw Error("Whole readback incomplete:"+rows.filter(x=>!x.pass).map(x=>x.path).join(","));
const moved=u(await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"main",expected_sha:parent,force:false,sha:commit.sha}));
store(key+"_ref_update_response",moved);if(moved.success!==true)throw Error("CAS ref update failed");
const out={...candidate,branch:"main",whole_readbacks:rows.length};store(key+"_published",out);
store("root797_main_route_state",{...mainRoute,expected_sha:commit.sha,base_tree_sha:tree.sha,last_successful_publication:out});return out;
}
