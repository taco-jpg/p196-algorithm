(async function planExactTree(baseTree,rows){
 const H=eval(load("i16:hash_helpers_source"))(),un=eval("("+load("p196_unwrap_helper")+")");
 const cache=load("p196_git_tree_cache")||{},plan=[],checks=[],trie={children:{}};
 function bytesCmp(a,b){const x=H.utf8(a),y=H.utf8(b);for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;}
 function canonical(entries){
  const sorted=entries.slice().sort((a,b)=>bytesCmp(a.path+(a.type==="tree"?"/":""),b.path+(b.type==="tree"?"/":"")));
  const body=[];for(const e of sorted){const mode=e.mode==="040000"?"40000":e.mode;body.push(...H.utf8(mode+" "+e.path+"\0"));for(let i=0;i<40;i+=2)body.push(parseInt(e.sha.slice(i,i+2),16));}
  const h=H.utf8("tree "+body.length+"\0"),all=new Uint8Array(h.length+body.length);all.set(h);all.set(body,h.length);return {sha:H.sha1Bytes(all),entries:sorted};
 }
 async function get(sha){
  if(!sha)return{sha:null,tree:[]};let v=cache[sha];if(!v){const raw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha});const x=un(raw);v=typeof x.content==="string"?JSON.parse(x.content):x;if(v.truncated||!Array.isArray(v.tree))throw Error("Incomplete Git tree "+sha);cache[sha]=v;store("p196_git_tree_cache",cache);}
  const canon=canonical(v.tree);if(canon.sha!==sha)throw Error("Canonical Git tree identity mismatch "+sha+" != "+canon.sha);checks.push({kind:"canonical_parent",sha,entries:v.tree.length});return v;
 }
 for(const r of rows){if(!r.path||r.path.startsWith("/")||r.path.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe path");let n=trie;for(const q of r.path.split("/"))n=n.children[q]||(n.children[q]={children:{}});if(n.row&&n.row.blob!==r.blob)throw Error("Conflicting row");n.row=r;}
 async function walk(sha,node,prefix){
  const old=await get(sha),map=new Map(old.tree.map(e=>[e.path,{...e}])),before=new Map(old.tree.map(e=>[e.path,e]));
  for(const name of Object.keys(node.children).sort()){
   const n=node.children[name],path=prefix+name,e=map.get(name);
   if(n.row){if(Object.keys(n.children).length)throw Error("File-directory collision "+path);const r=n.row;if(e&&(e.type!=="blob"||e.sha!==r.blob||(e.size!==undefined&&e.size!==r.bytes)))throw Error("Refusing inherited file change "+path);map.set(name,{path:name,mode:r.mode||"100644",type:"blob",sha:r.blob,size:r.bytes});}
   else {if(e&&e.type!=="tree")throw Error("Inherited type conflict "+path);const child=await walk(e?.sha||null,n,path+"/");map.set(name,{path:name,mode:"040000",type:"tree",sha:child});}
  }
  const result=canonical([...map.values()]),changed=result.sha!==sha;
  if(changed)plan.push({path:prefix?prefix.slice(0,-1):"",old_tree:sha,new_tree:result.sha,entries:result.entries,old_entries:old.tree.length,new_entries:result.entries.length,unchanged_direct_entries:[...before.values()].filter(e=>map.get(e.path)?.sha===e.sha).length});
  checks.push({kind:"planned_directory",path:prefix,old_tree:sha,new_tree:result.sha,changed,all_old_names_retained:[...before.keys()].every(k=>map.has(k))});return result.sha;
 }
 const tree=await walk(baseTree,trie,"");store("p196_git_tree_cache",cache);
 return{schema:"p196.exact-inert-candidate-tree-plan.v1",status:"CANONICAL_PLAN_NO_WRITE",base_tree:baseTree,tree,rows:rows.length,changed_directories:plan.length,directories:plan,checks,ref_actions:0,original_actions:0,qualification:"Canonical Git metadata only. Existing leaf identities cannot change; unvisited subtrees remain exact by their retained tree identities."};
})