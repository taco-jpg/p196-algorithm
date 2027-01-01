return function boundaryProjection(H,T,proposalRaw,baseLeanRaw,baseRootRaw,mode="check"){
 const P=JSON.parse(proposalRaw),B=JSON.parse(baseLeanRaw),R=JSON.parse(baseRootRaw),checks=[];
 function ck(code,v,detail){checks.push({code,pass:!!v,...(detail===undefined?{}:{detail})});if(!v)throw Error(code);}
 const copy=x=>JSON.parse(JSON.stringify(x));
 ck("BASE_BOUND",B.sha===P.base.lean_tree&&B.truncated===false&&R.sha===P.base.tree);
 ck("ROOT_NATIVE",T(H,R.tree).sha===P.base.tree);
 ck("ROOT_LEAN_ENTRY",R.tree.filter(x=>x.path==="lean"&&x.type==="tree"&&x.sha===B.sha).length===1);
 const nodes=new Map([["",{type:"tree",mode:"040000",sha:B.sha}]]),oldDirs=new Set([""]),before=new Map([["",[]]]);
 for(const e of B.tree){
  ck("UNIQUE_INPUT_PATH:"+e.path,!nodes.has(e.path));nodes.set(e.path,copy(e));
  if(e.type==="tree"){oldDirs.add(e.path);before.set(e.path,[]);}
 }
 for(const [path,e]of nodes){if(path==="")continue;const at=path.lastIndexOf("/"),parent=at<0?"":path.slice(0,at),name=path.slice(at+1);
  ck("COMPLETE_PARENT:"+path,before.has(parent));before.get(parent).push({path:name,mode:e.mode,type:e.type,sha:e.sha});
 }
 let beforeHashes=0;for(const [path,entries]of before){const actual=T(H,entries).sha;ck("BEFORE_NATIVE:"+path,actual===nodes.get(path).sha);beforeHashes++;}
 const after=new Map([...before].map(([k,v])=>[k,copy(v)])),createdDirs=[],added=[];
 function ensure(dir){if(after.has(dir))return;const at=dir.lastIndexOf("/"),parent=at<0?"":dir.slice(0,at),name=dir.slice(at+1);ensure(parent);ck("NEW_DIRECTORY_ENTRY:"+dir,!after.get(parent).some(e=>e.path===name));after.get(parent).push({path:name,mode:"040000",type:"tree",sha:"0".repeat(40)});after.set(dir,[]);createdDirs.push(dir);}
 ck("EXACT_OPERATION_DOMAIN",P.operations.length===36&&P.operations.every(o=>o.operation==="A"&&o.before===null&&o.path.startsWith("lean/")));
 for(const o of P.operations){
  const path=o.path.slice(5),at=path.lastIndexOf("/"),dir=at<0?"":path.slice(0,at),name=path.slice(at+1);ensure(dir);
  ck("NO_PREDECESSOR_OVERWRITE:"+path,!nodes.has(path)&&!after.get(dir).some(e=>e.path===name));
  ck("TYPED_ADDITION:"+path,o.after.type==="blob"&&o.after.mode==="100644"&&/^[0-9a-f]{40}$/.test(o.after.git_blob)&&Number.isSafeInteger(o.after.bytes)&&o.after.bytes>=0);
  after.get(dir).push({path:name,mode:o.after.mode,type:"blob",sha:o.after.git_blob});added.push(path);
 }
 function close(forest){const hashes=new Map,order=[...forest.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length);for(const dir of order){for(const e of forest.get(dir))if(e.type==="tree"){const child=dir?dir+"/"+e.path:e.path;ck("AFTER_CHILD:"+child,hashes.has(child));e.sha=hashes.get(child);}hashes.set(dir,T(H,forest.get(dir)).sha);}return hashes;}
 const hashes=close(after),changed=[];
 for(const [dir,entries]of after){const old=before.get(dir),beforeSha=nodes.get(dir)?.sha??null,afterSha=hashes.get(dir);if(beforeSha!==afterSha)changed.push({path:dir,before:beforeSha?{git_tree:beforeSha,entries:old}:null,after:{git_tree:afterSha,entries}});}
 let unchangedLeaves=0,unchangedLean=0;const oldLeanRows=[],afterLeanRows=[],newLeanRows=[];
 for(const [path,e]of nodes){if(e.type!=="blob")continue;const at=path.lastIndexOf("/"),dir=at<0?"":path.slice(0,at),name=path.slice(at+1),actual=after.get(dir).find(x=>x.path===name);
  ck("LITERAL_OLD_LEAF:"+path,actual?.sha===e.sha&&actual.mode===e.mode&&actual.type===e.type);unchangedLeaves++;
  if(path.startsWith("P196/")&&path.endsWith(".lean")){unchangedLean++;oldLeanRows.push([path,e.mode,e.type,e.sha,e.size]);afterLeanRows.push([path,actual.mode,actual.type,actual.sha,e.size]);}
 }
 for(const o of P.operations)if(o.path.startsWith("lean/P196/")&&o.path.endsWith(".lean"))newLeanRows.push([o.path.slice(5),o.after.mode,o.after.type,o.after.git_blob,o.after.bytes]);
 oldLeanRows.sort((a,b)=>a[0].localeCompare(b[0]));afterLeanRows.sort((a,b)=>a[0].localeCompare(b[0]));newLeanRows.sort((a,b)=>a[0].localeCompare(b[0]));
 ck("EXACT_7492_BOUNDARY",unchangedLean===7492&&JSON.stringify(oldLeanRows)===JSON.stringify(afterLeanRows));
 ck("EXACT_8182_OLD_LEAVES",unchangedLeaves===8182);
 ck("NEW_33_DOMAIN",newLeanRows.length===33);
 const inverse=new Map([...after].map(([k,v])=>[k,copy(v)]));
 for(const path of added){const at=path.lastIndexOf("/"),dir=at<0?"":path.slice(0,at),name=path.slice(at+1);inverse.set(dir,inverse.get(dir).filter(e=>e.path!==name));}
 for(const dir of createdDirs.slice().sort((a,b)=>b.length-a.length)){ck("INVERSE_EMPTY_NEW_DIRECTORY:"+dir,inverse.get(dir).length===0);inverse.delete(dir);const at=dir.lastIndexOf("/"),parent=at<0?"":dir.slice(0,at),name=dir.slice(at+1);inverse.set(parent,inverse.get(parent).filter(e=>e.path!==name));}
 const inverseHashes=close(inverse);
 ck("WHOLE_LEAN_NATIVE_INVERSE",inverseHashes.get("")===B.sha&&inverse.size===before.size);
 for(const dir of oldDirs)ck("EVERY_OLD_DIRECTORY_INVERSE:"+dir,inverseHashes.get(dir)===nodes.get(dir).sha);
 const afterRoot=copy(R.tree);afterRoot.find(e=>e.path==="lean").sha=hashes.get("");const afterRootHash=T(H,afterRoot).sha,rootInverse=copy(afterRoot);rootInverse.find(e=>e.path==="lean").sha=B.sha;
 ck("WHOLE_REPOSITORY_ROOT_INVERSE",T(H,rootInverse).sha===P.base.tree);
 ck("UNSELECTED_TOP_LEVEL_LITERAL",R.tree.filter(e=>e.path!=="lean").every(e=>JSON.stringify(e)===JSON.stringify(afterRoot.find(a=>a.path===e.path))));
 const proof={schema:"p196.six-active-canonical-proposal.boundary.v1",status:"PASS_COMPUTED_NATIVE_PROJECTION_ONLY",base:P.base,proposal:H.pin(proposalRaw),before_lean_provider:H.pin(baseLeanRaw),before_root_provider:H.pin(baseRootRaw),counts:{old_immediate_trees:beforeHashes,new_immediate_trees:after.size,new_directories:createdDirs.length,changed_directories:changed.length,old_lean_modules_preserved:unchangedLean,new_lean_modules:newLeanRows.length,projected_lean_modules:unchangedLean+newLeanRows.length,old_all_lean_subtree_leaves_preserved:unchangedLeaves,new_leaves:added.length,projected_lean_subtree_leaves:unchangedLeaves+added.length,projected_repository_leaves:P.base.files+added.length},old_7492_matrix:{identity:H.pin(JSON.stringify(oldLeanRows)+"\n"),delivery:"computed from the complete authenticated base provider; not separately hosted"},new_33_matrix:newLeanRows,expected_lean_tree:hashes.get(""),expected_repository_tree:afterRootHash,changed_directory_pairs:changed,root_pair:{before_native_entries:R.tree.map(({path,mode,type,sha})=>({path,mode,type,sha})),after_native_entries:afterRoot.map(({path,mode,type,sha})=>({path,mode,type,sha})),provider_metadata_not_synthesized:true},whole_inverse_lean_tree:inverseHashes.get(""),whole_inverse_repository_tree:T(H,rootInverse).sha,actual_tree_created:false,actual_commit_created:false,source_import_identity_boundary:"All 7,492 preexisting module path/mode/type/blob/size tuples are identical. Their source bytes and literal imports therefore remain identical under this exact additive proposal. No old source can begin importing a newly added module unless the preexisting closed-graph check was false.",reuse_obligations:["Root must join each reused object to the exact unchanged source, compiler/toolchain/options, dependency objects, original same-object official replay and actual receipt; this source projection supplies no runtime credit.","All 33 new module identities and their complete private declarations require fresh compilation and same-object official replay.","The complete current registry, import graph, public types, allowed axioms, source policy and target-tree gates remain required; no old whole-tree or registry result is inherited.","The currently running 7,492-module native job is unchanged. The expected trees here are calculations, not hosted Git trees or activation."],check_count:checks.length,checks,all_pass:checks.every(x=>x.pass)};
 if(mode==="check")return JSON.stringify(proof,null,2)+"\n";if(mode==="matrices")return{old:oldLeanRows,added:newLeanRows};throw Error("MODE");
};
