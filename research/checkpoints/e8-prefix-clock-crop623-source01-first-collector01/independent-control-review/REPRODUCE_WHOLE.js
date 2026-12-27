async function verifyCollectorWhole(q){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
const cfg=load(q+"config"),P=load(q+"packet").json,checks=[],nodes=[],commits=[],bindings=[];
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
const treeCache=new Map();
async function tree(sha){if(treeCache.has(sha))return treeCache.get(sha);const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+cfg.repository+"/git/trees/"+sha});if(r.isError)throw Error(JSON.stringify(r));const j=H.unwrap(r);ck("tree:"+sha+":complete",j.sha===sha&&j.truncated===false&&Array.isArray(j.tree));ck("tree:"+sha+":canonical",G.treeHash(j.tree)===sha);if(j.sha!==sha||j.truncated!==false||G.treeHash(j.tree)!==sha)throw Error("Tree invalid "+sha);treeCache.set(sha,j);nodes.push(j);return j;}
async function commit(sha,expectedTree,expectedParent){const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+cfg.repository+"/git/commits/"+sha});if(r.isError)throw Error(JSON.stringify(r));const j=H.unwrap(r);ck("commit:"+sha+":identity",j.sha===sha&&j.tree.sha===expectedTree);if(expectedParent)ck("commit:"+sha+":sole-parent",j.parents.length===1&&j.parents[0].sha===expectedParent);commits.push(j);return j;}
const expected=[...P.complete_payload_inventory_before_packet,{path:P.checkpoint+"/SOURCE_PACKET.json",...load(q+"packet").pin,mode:"100644",type:"blob",role:"PACKET"}],emap=new Map(expected.map(x=>[x.path,x])),found=[],changes=[];
ck("expected:30-unique-additions",expected.length===30&&emap.size===30);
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
ck("overlay:exact-count",found.length===30&&changes.length===10);
ck("overlay:all-listed",expected.every(x=>found.some(y=>y.path===x.path)));
async function bind(root,path,expectedBlob,expectedSize){let sha=root,chain=[];const cs=path.split("/");for(let i=0;i<cs.length;i++){const t=await tree(sha),e=t.tree.find(e=>e.path===cs[i]);if(!e){ck("path:"+path+":exists",false,{at:cs[i],root});return null;}chain.push({tree:sha,component:cs[i],entry:e});if(i+1<cs.length){if(e.type!=="tree")throw Error("Path is not tree");sha=e.sha;}else{ck("path:"+path+":exact",e.type==="blob"&&e.mode==="100644"&&e.sha===expectedBlob&&(expectedSize===undefined||e.size===expectedSize),{root,blob:e.sha,bytes:e.size});const row={root,path,entry:e,chain};bindings.push(row);return row;}}}
await bind(cfg.tree,P.runtime_checkout.paths[0],load(q+"publisher").pin.git_blob,load(q+"publisher").pin.bytes);
await bind(cfg.tree,P.workflow_path,load(q+"workflow").pin.git_blob,load(q+"workflow").pin.bytes);
await commit(P.baseline.execution,P.baseline.tree);
const BP=load(q+"baseline_packet").json;
const bp=BP.current_publisher?.path||BP.runtime_checkout?.paths?.[0]||BP.runtime_checkout_paths?.[0]||BP.publisher?.path;
const bw=BP.workflow_path||BP.workflow?.path;
if(!bp||!bw)throw Error("Missing exact baseline paths");
await bind(P.baseline.tree,bp,P.baseline.publisher.git_blob,P.baseline.publisher.bytes);
await bind(P.baseline.tree,bw,P.baseline.workflow.git_blob,P.baseline.workflow.bytes);
await commit(P.producer.head,P.producer.tree);
await bind(P.producer.tree,P.producer.workflow_binding.path,P.producer.workflow_binding.entry.sha,P.producer.workflow_binding.entry.size);
await bind(P.producer.tree,P.producer.driver_binding.path,P.producer.driver_binding.entry.sha,P.producer.driver_binding.entry.size);
return{schema:"p196.prefixclock-first-collector-independent-whole-tree.v1",subject:cfg,expected_leaves:expected,changed_directories:changes,observed_additions:found,commits,complete_fresh_nodes:nodes,path_bindings:bindings,counts:{additions:found.length,changed_nodes:changes.length,complete_fresh_tree_reads:nodes.length,checkout_leaves:P.runtime_checkout.paths.length},checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,actions:{originals:0,opaque_reads:0,runtime:0,ref_writes:0}};
}
