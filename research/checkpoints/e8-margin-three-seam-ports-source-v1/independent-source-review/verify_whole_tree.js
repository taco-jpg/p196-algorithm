async function verifyMarginThreeWhole(q){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
const cfg=load(q+"config"),P=load(q+"packet").json,checks=[],nodes=[],commits=[],bindings=[];
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
const treeCache=new Map();
async function tree(sha){if(treeCache.has(sha))return treeCache.get(sha);const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+cfg.repository+"/git/trees/"+sha});if(r.isError)throw Error(JSON.stringify(r));const j=H.unwrap(r);ck("tree:"+sha+":complete",j.sha===sha&&j.truncated===false&&Array.isArray(j.tree));ck("tree:"+sha+":canonical",G.treeHash(j.tree)===sha);if(j.sha!==sha||j.truncated!==false||G.treeHash(j.tree)!==sha)throw Error("Tree invalid "+sha);treeCache.set(sha,j);nodes.push(j);return j;}
async function commit(sha,expectedTree,expectedParent){const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+cfg.repository+"/git/commits/"+sha});if(r.isError)throw Error(JSON.stringify(r));const j=H.unwrap(r);ck("commit:"+sha+":identity",j.sha===sha&&j.tree.sha===expectedTree);if(expectedParent)ck("commit:"+sha+":sole-parent",j.parents.length===1&&j.parents[0].sha===expectedParent);commits.push(j);return j;}
const expected=[...P.ordinary_payloads.flatMap(x=>[x.path,...x.additional_paths].map(path=>({path,...x.pin,mode:"100644",type:"blob",role:x.role}))),{path:P.checkpoint+"/SOURCE_PACKET.json",...load(q+"packet").pin,mode:"100644",type:"blob",role:"PACKET"}],emap=new Map(expected.map(x=>[x.path,x])),found=[],changes=[];
ck("expected:33-unique-additions",expected.length===33&&emap.size===33);
await commit(cfg.parent,cfg.parent_tree);await commit(cfg.candidate,cfg.tree,cfg.parent);
async function walk(before,after,path){
 const [B,A]=await Promise.all([before?tree(before):Promise.resolve({tree:[]}),tree(after)]);
 const bm=new Map(B.tree.map(x=>[x.path,x])),am=new Map(A.tree.map(x=>[x.path,x]));changes.push({path,before,after,before_entries:B.tree,after_entries:A.tree});
 for(const [name,b]of bm){const a=am.get(name);ck("preserve:"+path+"/"+name,!!a&&(b.sha===a.sha&&b.mode===a.mode&&b.type===a.type||b.type==="tree"&&a.type==="tree"&&b.mode===a.mode));}
 for(const a of A.tree){const full=path?path+"/"+a.path:a.path,b=bm.get(a.path);if(b&&b.sha===a.sha&&b.mode===a.mode&&b.type===a.type)continue;
  if(a.type==="tree"){ck("directory:"+full+":no-file-replacement",!b||b.type==="tree");await walk(b?.sha||null,a.sha,full);}
  else{const x=emap.get(full);ck("leaf:"+full+":listed-addition",!b&&!!x);ck("leaf:"+full+":exact",!!x&&a.sha===x.git_blob&&a.mode===x.mode&&a.type===x.type&&a.size===x.bytes);found.push({path:full,entry:a,expected:x||null});}
 }
}
await walk(cfg.parent_tree,cfg.tree,"");
ck("overlay:exact-count",found.length===33&&changes.length===10);
ck("overlay:all-listed",expected.every(x=>found.some(y=>y.path===x.path)));
async function bind(root,path,expectedBlob,expectedSize){let sha=root,chain=[];const cs=path.split("/");for(let i=0;i<cs.length;i++){const t=await tree(sha),e=t.tree.find(e=>e.path===cs[i]);if(!e){ck("path:"+path+":exists",false,{at:cs[i],root});return null;}chain.push({tree:sha,component:cs[i],entry:e});if(i+1<cs.length){if(e.type!=="tree")throw Error("Path is not tree");sha=e.sha;}else{ck("path:"+path+":exact",e.type==="blob"&&e.mode==="100644"&&e.sha===expectedBlob&&(expectedSize===undefined||e.size===expectedSize),{root,blob:e.sha,bytes:e.size});const row={root,path,entry:e,chain};bindings.push(row);return row;}}}
const sourceLeaf=expected.find(x=>x.git_blob===load(q+"source").pin.git_blob);if(!sourceLeaf)throw Error("Missing source leaf");
await bind(cfg.tree,sourceLeaf.path,load(q+"source").pin.git_blob,load(q+"source").pin.bytes);
await bind(cfg.tree,P.checkpoint+"/SOURCE_PACKET.json",load(q+"packet").pin.git_blob,load(q+"packet").pin.bytes);
return{schema:"p196.margin-three-seam-ports-independent-whole-tree.v1",subject:cfg,expected_leaves:expected,changed_directories:changes,observed_additions:found,commits,complete_fresh_nodes:nodes,path_bindings:bindings,counts:{additions:found.length,changed_nodes:changes.length,complete_fresh_tree_reads:nodes.length,source_leaf_bindings:1},checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,actions:{originals:0,opaque_reads:0,runtime:0,ref_writes:0}};
}
