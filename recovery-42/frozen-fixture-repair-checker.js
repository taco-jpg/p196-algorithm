return async function(H,T,sourceRaw,external,mode="check"){
 const S=JSON.parse(sourceRaw),checks=[],raws={};
 function need(v,k,d){checks.push({condition:k,pass:!!v,...(d===undefined?{}:{detail:d})});if(!v)throw Error(k);}
 const samePin=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const canonical=v=>{if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;};
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function replaceOne(raw,before,after){const at=raw.indexOf(before);need(at>=0&&raw.indexOf(before,at+before.length)<0,"ONE_EXACT_SPAN:"+checks.length);return raw.slice(0,at)+after+raw.slice(at+before.length);}
 for(const r of S.records){
  need(typeof r.role==="string"&&!Object.hasOwn(raws,r.role),"UNIQUE_COMPLETE_ROLE:"+r.role);
  const raw=Object.hasOwn(r,"complete_utf8")?r.complete_utf8:(typeof external==="function"?await external(r.role,r.identity):external[r.role]);
  need(typeof raw==="string"&&samePin(H.pin(raw),r.identity),"WHOLE_INPUT:"+r.role);raws[r.role]=raw;
 }
 const O=JSON.parse(raws["overlay/SOURCE.json"]),oldPlan=JSON.parse(raws["before/frozen_test_inputs.json"]),newPlan=JSON.parse(raws["after/frozen_test_inputs.json"]);
 const C=S.exact_changes;let p=raws["before/frozen_test_inputs.json"];
 for(const x of C.plan_changes)p=replaceOne(p,x.before,x.after);
 need(p===raws["after/frozen_test_inputs.json"],"COMPLETE_PLAN_FORWARD");
 for(const x of C.plan_changes.slice().reverse())p=replaceOne(p,x.after,x.before);
 need(p===raws["before/frozen_test_inputs.json"],"COMPLETE_PLAN_INVERSE");
 let h=raws["before/frozen_test_inputs.py"];for(const x of C.helper_changes)h=replaceOne(h,x.before,x.after);
 need(h===raws["after/frozen_test_inputs.py"],"COMPLETE_HELPER_FORWARD");
 for(const x of C.helper_changes.slice().reverse())h=replaceOne(h,x.after,x.before);
 need(h===raws["before/frozen_test_inputs.py"],"COMPLETE_HELPER_INVERSE");
 const oldFunctions=raws["before/frozen_test_inputs.py"].slice(raws["before/frozen_test_inputs.py"].indexOf("def require(value"));
 const newFunctions=raws["after/frozen_test_inputs.py"].slice(raws["after/frozen_test_inputs.py"].indexOf("def require(value"));
 need(oldFunctions===newFunctions,"ALL_RECONSTRUCTION_REJECTION_RESOURCE_FUNCTIONS_LITERAL");
 need(raws["after/frozen_test_inputs.py"].includes('PLAN_SHA256 = "'+H.pin(raws["after/frozen_test_inputs.json"]).sha256+'"'),"CURRENT_WHOLE_PLAN_SHA");
 need(eq(oldPlan.embedded,newPlan.embedded),"ALL_EMBEDDED_ORIGINAL_BODIES_LITERAL");
 need(eq(oldPlan.original_snapshot,newPlan.original_snapshot)&&newPlan.data_only===true&&newPlan.native_execution===false,"ORIGINAL_SNAPSHOT_DATA_ONLY_LITERAL");
 need(Object.keys(newPlan.scopes).length===13&&eq(Object.keys(oldPlan.scopes),Object.keys(newPlan.scopes)),"THIRTEEN_SCOPE_DOMAIN_LITERAL");
 need(C.plan_changes.length===13&&C.helper_changes.length===3,"EXACT_THIRTEEN_ROUTE_THREE_HELPER_SPANS");
 const changed=[];
 for(const [scope,old]of Object.entries(oldPlan.scopes)){
  const cur=newPlan.scopes[scope];need(eq(old.trees,cur.trees)&&eq(old.embedded,cur.embedded),"TREE_PINS_EMBEDDED_KEYS_LITERAL:"+scope);
  need(old.files.length===cur.files.length,"FILE_DOMAIN_LITERAL:"+scope);
  for(let i=0;i<old.files.length;i++){
   const a=old.files[i],b=cur.files[i];need(eq({...a,current:null},{...b,current:null}),"ALL_ORIGINAL_PATH_MODE_IDENTITY_FIELDS_LITERAL:"+scope+":"+i);
   if(a.current!==b.current)changed.push({scope,index:i,before:a,after:b});
  }
 }
 need(changed.length===13&&changed.every(x=>x.scope==="catalogue-cp431"),"ONLY_THIRTEEN_CP431_CURRENT_FIELDS");
 const moves=O.plan.operations.filter(x=>x.op==="R");const dirs=O.plan.after;
 function native(p){const r=dirs[p];need(r&&r.sha&&T(H,r.entries).sha===r.sha,"WHOLE_CURRENT_NATIVE_DIRECTORY:"+p);return r;}
 function chain(path){let p=path;while(p!==""){const parent=p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",name=p.slice(parent?parent.length+1:0),a=native(p),b=native(parent);need(b.entries.some(x=>x.path===name&&x.mode==="040000"&&x.type==="tree"&&x.sha===a.sha),"ROOT_MEMBERSHIP:"+p);p=parent;}}
 need(O.plan.root_after==="ba26844a8f4accf6c8e9c3dbc26e75fbb4110d18"&&O.final_counts.files===107261,"EXACT_DB30_REVIEW_TARGET");
 const commit=JSON.parse(raws["actual/commit-provider.json"]);need(commit.sha==="db30c70e24ee37d7d373272199fc3a30a187146a"&&commit.tree.sha===O.plan.root_after,"FRESH_DB30_COMMIT_TREE");
 need(eq(commit.parents.map(x=>x.sha),["204a72c10ad0113409cc6101313368a4db71d7f7","2887edc6d45503a3f21b3405fc1b796bd5f34a7e","012e41c729fff648f3c922a527fa4a77b5ccb566"]),"EXACT_ORDERED_PARENTS");
 const checkedDirs=new Set();
 for(const x of changed){
  const op=moves.find(m=>m.path===x.before.current);need(op&&op.destination===x.after.current&&op.mode===x.after.mode&&op.after.git_blob===x.after.identity.git_blob&&op.after.bytes===x.after.identity.bytes,"EXACT_LITERAL_MOVE:"+x.after.original);
  const parent=x.after.current.slice(0,x.after.current.lastIndexOf("/")),name=x.after.current.slice(parent.length+1);
  const role=S.provider_roles[parent],provider=JSON.parse(raws[role]);
  need(provider.truncated===false&&provider.sha===native(parent).sha&&T(H,provider.tree).sha===provider.sha,"FRESH_COMPLETE_SELECTED_PARENT:"+parent);
  need(provider.tree.some(r=>r.path===name&&r.type==="blob"&&r.mode===x.after.mode&&r.sha===x.after.identity.git_blob&&r.size===x.after.identity.bytes),"FRESH_SELECTED_FILE:"+x.after.current);
  need(samePin(H.pin(raws["leaf/"+x.after.identity.git_blob]),op.after),"COMPLETE_SELECTED_FILE_BYTES:"+x.after.current);
  if(!checkedDirs.has(parent)){chain(parent);checkedDirs.add(parent);}
 }
 const b=C.tree_binding,rec=JSON.parse(raws["actual/earlier000-recursive.json"]);need(rec.truncated===false&&rec.sha===b.current_git_tree,"COMPLETE_EARLIER000_PROVIDER");
 const treeMap={"":[]},directoryPins={"":rec.sha};for(const e of rec.tree){const parent=e.path.includes("/")?e.path.slice(0,e.path.lastIndexOf("/")):"";(treeMap[parent]??=[]).push({...e,path:e.path.slice(parent?parent.length+1:0)});if(e.type==="tree"){treeMap[e.path]??=[];directoryPins[e.path]=e.sha;}}
 for(const [path,entries]of Object.entries(treeMap))need(T(H,entries).sha===directoryPins[path],"RECURSIVE_COMPLETE_NATIVE_HASH:"+path);
 need(rec.tree.filter(x=>x.type==="blob").length===29&&b.files===29,"EXACT_TWENTY_NINE_FILE_DOMAIN");
 need(b.git_tree==="be66a3af0c77727e46769233f6c0eb7fdd08c590"&&b.current_git_tree==="7c81039306395e5ddb7e94458fe8f6eb02725b11","EXACT_BOTH_TREE_PINS");
 need(b.renames.length===1,"EXACT_SINGLE_RENAME");
 const rn=b.renames[0],current=treeMap[""].find(x=>x.path===rn.new);
 need(current&&current.mode===rn.mode&&current.type==="blob"&&current.sha===rn.identity.git_blob&&current.size===rn.identity.bytes&&!treeMap[""].some(x=>x.path===rn.old),"EXACT_RENAMED_LEAF_DOMAIN");
 need(samePin(H.pin(raws["leaf/"+rn.identity.git_blob]),rn.identity),"RENAMED_LEAF_COMPLETE_BYTES");
 need(T(H,treeMap[""].map(x=>x.path===rn.new?{...x,path:rn.old}:x)).sha===b.git_tree,"HISTORICAL_WHOLE_TREE_INVERSE");
 need(T(H,treeMap[""]).sha===b.current_git_tree,"CURRENT_WHOLE_TREE_FORWARD");
 chain(b.current);
 const affectedTrees=Object.entries(newPlan.scopes).flatMap(([scope,s])=>s.trees.filter(t=>t.original===C.original_tree_original_path).map(t=>({scope,...t})));
 need(eq(affectedTrees.map(x=>x.scope),["earlier000-second-native","historical-empty-start-markers"])&&affectedTrees.every(x=>x.current===b.current&&x.git_tree===b.git_tree),"BOTH_EXACT_HISTORICAL_SCOPES_REUSE_BINDING");
 const treeLiteral=JSON.stringify(b,null,4).split("\n").map((x,i)=>i===0?x:"    "+x).join("\n");
 need(raws["after/frozen_test_inputs.py"].includes("    "+JSON.stringify(C.original_tree_original_path)+": "+treeLiteral+","),"EXACT_GENERATED_BINDING_LITERAL");
 const domains=[["tests/test_frozen_test_inputs.py",11],["tests/test_audit_earlier000_second_native.py",4],["tests/test_audit_historical_empty_start_markers.py",6],["tests/test_catalog_archived_lean_cp431.py",10]];
 const methods={};for(const [role,count]of domains){methods[role]=[...raws[role].matchAll(/^    def (test_\w+)\(/gm)].map(x=>x[1]);need(methods[role].length===count&&new Set(methods[role]).size===count,"UNCHANGED_METHOD_DOMAIN:"+role);}
 const err=raws["failure/stderr.txt"],headers=err.split("\n").filter(x=>x.startsWith("ERROR: "));
 need(headers.length===20&&headers.filter(x=>x.includes("Earlier000NativeTests")).length===4&&headers.filter(x=>x.includes("HistoricalEmptyStartTests")).length===6&&headers.filter(x=>x.includes("CP431ArchiveTests")).length===10,"EXACT_OBSERVED_TWENTY_ERRORS");
 need(err.includes("Ran 1282 tests in 34.730s")&&err.includes("FAILED (errors=20)"),"ORIGINAL_FULL_SUITE_REMAINS_FAILED");
 const identityOnlyBinary=rec.tree.filter(x=>x.path.endsWith(".gz")).map(x=>({path:x.path,mode:x.mode,git_blob:x.sha,bytes:x.size}));
 const out={schema:"p196.frozen-fixture-84R.source-proof.v1",status:"PASS_SOURCE_AND_EXACT_NATIVE_IDENTITY_MODEL_ONLY",source:H.pin(sourceRaw),conditions:checks.length,checks,
 original_target:{commit:commit.sha,tree:commit.tree.sha},operations:S.operations,changed_fixture_routes:13,new_single_tree_binding:b,all_function_bodies_literal:true,unchanged_owned_methods:methods,affected_original_methods:20,
 original_suite:{run:53024201514,tests:1282,errors:20,failures:0,status:"FAILED"},binary_scope:{native_tree_identity_only:identityOnlyBinary,original_binary_decompression:false},current_python_execution:false,root_adoption:null,refs_updated:false,native_acceptance:false};
 return mode==="check"?out:JSON.stringify(out,null,2)+"\n";
};