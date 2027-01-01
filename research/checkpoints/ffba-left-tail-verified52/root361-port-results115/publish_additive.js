async function publishAdditive(label,entries,message){
 const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo,cache=load("publish_tree_cache")||{};
 async function get(suffix){const r=await tools.mcp__codex_apps__github_fetch({url:base+suffix});if(r.isError)throw Error("GET failed "+suffix+" "+JSON.stringify(r));return JSON.parse(r.structuredContent.content);}
 async function tree(sha){if(!sha)return{tree:[]};if(cache[sha])return cache[sha];const v=await get("/git/trees/"+sha);if(v.truncated)throw Error("Truncated tree");cache[sha]=v;store("publish_tree_cache",cache);return v;}
 const trie={children:{}};for(const e of entries){let n=trie;const xs=e.path.split("/");for(const p of xs){n.children[p]??={children:{}};n=n.children[p];}if(n.entry)throw Error("duplicate path");n.entry=e;}
 let unchanged=0,trees=0,files=0;
 async function verify(oldSha,newSha,node,prefix){const rs=await Promise.allSettled([tree(oldSha),tree(newSha)]);for(const r of rs)if(r.status!=="fulfilled")throw r.reason;const old=new Map(rs[0].value.tree.map(e=>[e.path,e])),cur=new Map(rs[1].value.tree.map(e=>[e.path,e]));trees++;
 for(const[k,e]of old){if(!node.children[k]){const z=cur.get(k);if(!z||e.sha!==z.sha||e.type!==z.type||e.mode!==z.mode)throw Error("Changed sibling "+prefix+k);unchanged++;}}
 for(const[k,e]of cur){const n=node.children[k],o=old.get(k);if(!n){if(!o)throw Error("Unexpected added sibling "+prefix+k);continue;}if(n.entry){if(o)throw Error("Target already exists "+prefix+k);if(e.sha!==n.entry.sha||e.mode!==n.entry.mode||e.type!==n.entry.type)throw Error("Added leaf mismatch "+prefix+k);files++;}else{if(e.type!=="tree"||(o&&o.type!=="tree"))throw Error("Directory type");await verify(o?.sha,e.sha,n,prefix+k+"/");}}
 for(const k of Object.keys(node.children))if(!cur.has(k))throw Error("Missing target "+prefix+k);
 }
 for(let attempt=1;attempt<=3;attempt++){
  const head=(await get("/git/ref/heads/main")).object.sha,commit=await get("/git/commits/"+head);store(label+"_parent",head);
  const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:commit.tree.sha,tree_elements:entries});store(label+"_tree_response_"+attempt,tr);if(tr.isError)throw Error("Tree create failed "+JSON.stringify(tr));const tsha=tr.structuredContent.sha;
  unchanged=0;trees=0;files=0;await verify(commit.tree.sha,tsha,trie,"");if(files!==entries.length)throw Error("Leaf count");
  const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:head,tree_sha:tsha,message});store(label+"_commit_response_"+attempt,cr);if(cr.isError)throw Error("Commit create failed "+JSON.stringify(cr));const sha=cr.structuredContent.sha,actual=await get("/git/commits/"+sha);
  if(actual.tree.sha!==tsha||actual.parents.length!==1||actual.parents[0].sha!==head)throw Error("Commit parent/tree");
  store(label+"_pending_publication",{sha,parent:head,tree:tsha,entries,attempt});
  const ur=await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:head,sha,force:false});store(label+"_ref_response_"+attempt,ur);
  if(ur.isError||ur.structuredContent?.success!==true){const msg=JSON.stringify(ur);if(/401|403|429|permission|rate limit|forbidden/i.test(msg))throw Error("Ref denied "+msg);const now=(await get("/git/ref/heads/main")).object.sha;if(now===head)throw Error("Ref failed without race "+msg);if(now===sha)throw Error("Ambiguous original ref result; inspect saved response");continue;}
  const out={sha,parent:head,tree:tsha,entries:entries.length,attempt,unchanged_siblings:unchanged,trees,normal_fast_forward:true,repository:repo};
  store(label+"_publication",out);store(label+"_commit_sha",sha);return out;
 }throw Error("Main moved three times; preserve exact prepared tree before next attempt");
}