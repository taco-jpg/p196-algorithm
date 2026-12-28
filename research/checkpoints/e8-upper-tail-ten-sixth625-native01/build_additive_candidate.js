async function exactAdditiveNativeUnit(a) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),repo="taco-jpg/p196-algorithm";
 const get=async p=>H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+p}));
 const cs=[],ck=(id,pass,evidence={})=>{cs.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);},same=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
 const parent=await get("/git/commits/"+a.parent);ck("parent_binding",parent.sha===a.parent&&parent.tree.sha===a.parent_tree);
 const trie={};for(const f of a.files){let n=trie,p=f.path.split("/");for(let i=0;i<p.length-1;i++)n=n[p[i]]??=( {} );ck("unique:"+f.path,!n[p.at(-1)]);n[p.at(-1)]={file:f};}
 const nodes=[];
 async function walk(t,sha,path){
  let old=[];if(sha){const r=await get("/git/trees/"+sha);ck("old_tree:"+path,r.sha===sha&&!r.truncated&&G.treeHash(r.tree)===sha);old=r.tree.map(({path,mode,type,sha})=>({path,mode,type,sha}));}
  const m=new Map(old.map(e=>[e.path,e]));
  for(const [name,v] of Object.entries(t)){const p=(path?path+"/":"")+name,b=m.get(name);if(v.file){ck("no_overwrite:"+p,!b);m.set(name,{path:name,mode:v.file.type==="tree"?"040000":"100644",type:v.file.type==="tree"?"tree":"blob",sha:v.file.type==="tree"?v.file.tree:v.file.pin.git_blob});}else{ck("directory:"+p,!b||b.type==="tree");m.set(name,{path:name,mode:"040000",type:"tree",sha:await walk(v,b?.sha??null,p)});}}
  const after=[...m.values()],next=G.treeHash(after);nodes.push({path,before_sha:sha,before_entries:old,after_sha:next,expected_after_entries:after});return next;
 }
 const tree=await walk(trie,a.parent_tree,"");store(a.key+"_plan",{parent,parent_tree:a.parent_tree,tree,nodes,files:a.files,checks:cs});
 store(a.key+"_mutation",{status:"PREPARED_CREATE_TREE",tree});
 const tr=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:a.parent_tree,tree_elements:a.files.map(f=>({path:f.path,mode:f.type==="tree"?"040000":"100644",type:f.type==="tree"?"tree":"blob",sha:f.type==="tree"?f.tree:f.pin.git_blob}))}));
 store(a.key+"_tree_response",tr);ck("created_tree",tr.sha===tree);
 store(a.key+"_mutation",{status:"PREPARED_CREATE_COMMIT",tree,parent:a.parent});
 const co=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:a.parent,tree_sha:tree,message:a.message}));
 store(a.key+"_commit_response",co);store(a.key+"_mutation",{status:"PENDING_READBACK",candidate:co.sha,tree});
 const commit=await get("/git/commits/"+co.sha);ck("candidate_commit",commit.sha===co.sha&&commit.tree.sha===tree&&commit.parents.length===1&&commit.parents[0].sha===a.parent,{candidate:co.sha,tree,parents:commit.parents.map(x=>x.sha)});
 const fresh=[];
 for(const n of nodes){const r=await get("/git/trees/"+n.after_sha);ck("fresh_tree:"+n.path,r.sha===n.after_sha&&!r.truncated&&G.treeHash(r.tree)===n.after_sha);const actual=r.tree.map(({path,mode,type,sha})=>({path,mode,type,sha})),expected=new Map(n.expected_after_entries.map(e=>[e.path,e])),before=new Map(n.before_entries.map(e=>[e.path,e]));ck("complete_count:"+n.path,actual.length===expected.size);for(const e of actual){ck("entry:"+n.path+"/"+e.path,same(e,expected.get(e.path)),e);if(before.has(e.path)&&!nodes.some(x=>x.path===(n.path?n.path+"/":"")+e.path))ck("unlisted_unchanged:"+n.path+"/"+e.path,same(e,before.get(e.path)),e);}fresh.push({...n,actual_after:r});}
 const grafts=[];for(const f of a.files.filter(f=>f.type==="tree")){const r=await get("/git/trees/"+f.tree);ck("exact_audited_graft:"+f.path,r.sha===f.tree&&!r.truncated&&G.treeHash(r.tree)===f.tree,{path:f.path,tree:f.tree,audit:f.audit,files:f.original_file_count});grafts.push({path:f.path,tree:f.tree,original_file_count:f.original_file_count,audit:f.audit,complete_root:r,internal_original_audit_reused:true,opaque_body_reads:0});}
 const out={schema:"p196.additive-native-unit-complete-canonical-review.v1",status:"PASS_EXACT_SOLE_PARENT_ADDITIVE_CANDIDATE",repository:repo,candidate:co.sha,tree,parent:a.parent,parent_tree:a.parent_tree,complete_parent_commit:parent,complete_candidate_commit:commit,file_additions:a.files.filter(f=>f.type!=="tree").length,ordinary_file_additions:a.files.filter(f=>f.type!=="tree"&&!f.opaque).length,opaque_alias_additions:a.files.filter(f=>f.opaque).length,exact_graft_additions:grafts,changed_nodes:nodes.length,overwrites:0,deletions:0,unlisted_changes:0,files:a.files.map(({cache_key,...f})=>f),nodes:fresh,check_count:cs.length,checks:cs,ref_mutations:0,runtime_actions:0,original_requests:0};
 store(a.key+"_whole",out);store(a.key+"_wholeText",JSON.stringify(out,null,2)+"\n");store(a.key+"_candidate",{commit:co.sha,tree,parent:a.parent,parent_tree:a.parent_tree});store(a.key+"_mutation",{status:"COMPLETE_READBACK",candidate:co.sha,tree});return {candidate:co.sha,tree,files:a.files.length,nodes:nodes.length,checks:cs.length};
}
