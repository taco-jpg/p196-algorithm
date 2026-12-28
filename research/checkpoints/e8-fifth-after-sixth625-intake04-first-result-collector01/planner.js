(function planAdditiveNativeCandidate(i,G){
 const ns=i.parent_nodes,trie={children:{}},writes=i.writes,changed=[];
 for(const[sha,node]of Object.entries(ns))if(node.sha!==sha||node.truncated||G.treeHash(node.tree)!==sha)throw Error("Parent canonical metadata");
 const seen=new Set();
 for(const w of writes){if(!w.path||w.path.startsWith("/")||w.path.split("/").some(x=>!x||x==="."||x==="..")||seen.has(w.path))throw Error("Unsafe or duplicate addition");seen.add(w.path);let n=trie;const ps=w.path.split("/");for(const s of ps){if(n.leaf)throw Error("File-directory conflict");n.children[s]??={children:{}};n=n.children[s];}if(Object.keys(n.children).length)throw Error("Tree-file conflict");n.leaf=w;}
 function build(sha,n,path){const before=sha?ns[sha]:null;if(sha&&!before)throw Error("Missing complete parent node "+path);const entries=(before?before.tree:[]).map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})})),by=new Map(entries.map(e=>[e.path,e]));
  for(const[name,k]of Object.entries(n.children)){const old=by.get(name);if(k.leaf){if(old)throw Error("Addition overwrites existing path "+(path?path+"/":"")+name);const w=k.leaf;by.set(name,{path:name,mode:w.mode,type:w.type,sha:w.sha,...(w.bytes===undefined?{}:{size:w.bytes})});}
   else{if(old&&old.type!=="tree")throw Error("Ancestor is not tree");const c=build(old?.sha||null,k,(path?path+"/":"")+name);by.set(name,{path:name,mode:"040000",type:"tree",sha:c});}}
  const after=[...by.values()].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;}),result=G.treeHash(after);changed.push({path,before_sha:sha,after_sha:result,entries:after,before_entries:before?.tree||[]});return result;
 }
 const tree=build(i.parent.tree,trie,"");
 return{schema:"p196.e8.heads-after-seam625-intake01-complete-additive-plan.v1",parent:i.parent,tree,writes,ordinary_additions:writes.filter(w=>w.type==="blob"&&!w.opaque).length,opaque_aliases:writes.filter(w=>w.type==="blob"&&w.opaque).length,grafts:writes.filter(w=>w.type==="tree"),changed_nodes:changed,node_count:changed.length,parent_nodes:ns,algorithm:"Full canonical Git tree hashes computed from complete parent entries and exact additive leaves; no existing leaf is overwritten.",refs:0,opaque_body_reads:0,original_requests:0};
})
