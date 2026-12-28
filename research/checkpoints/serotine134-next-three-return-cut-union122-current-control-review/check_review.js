function canonical(value) {
 if (Array.isArray(value)) return "["+value.map(canonical).join(",")+"]";
 if (value && typeof value==="object") return "{"+Object.keys(value).sort().map(k=>JSON.stringify(k)+":"+canonical(value[k])).join(",")+"}";
 return JSON.stringify(value);
}
function equal(a,b){return canonical(a)===canonical(b);}
function clone(v){return JSON.parse(JSON.stringify(v));}
function applyText(body,frames,reverse=false){
 let out=body;
 for(const f of reverse?[...frames].reverse():frames){
  const a=reverse?f.after:f.before,b=reverse?f.before:f.after;
  if(!a || out.split(a).length-1!==f.count) throw Error("Text frame multiplicity: "+a.slice(0,80));
  out=out.split(a).join(b);
 }
 return out;
}
function assignOrdered(parent,key,value,index){
 if(index===undefined){parent[key]=clone(value);return;}
 const rows=Object.entries(parent);rows.splice(index,0,[key,clone(value)]);
 for(const k of Object.keys(parent))delete parent[k];for(const [k,v]of rows)parent[k]=v;
}
function applyEdits(input,edits,reverse=false){
 let root=clone(input);
 for(const e of reverse?[...edits].reverse():edits){
  const path=e.path,where=path.reduce((p,k)=>p[k],root);
  let p=root;for(const k of path.slice(0,-1))p=p[k];const key=path.at(-1);
  const a=reverse?e.after:e.before,b=reverse?e.before:e.after;
  if(e.op==="replace"){if(!equal(where,a))throw Error("JSON replace "+path.join("."));p[key]=clone(b);}
  else if(e.op==="splice"){if(!Array.isArray(where)||!equal(where.slice(e.index,e.index+a.length),a))throw Error("JSON splice");where.splice(e.index,a.length,...clone(b));}
  else if(e.op==="order"){if(!equal(Object.keys(where),a))throw Error("JSON order");const vals=b.map(k=>[k,where[k]]);for(const k of Object.keys(where))delete where[k];for(const [k,v]of vals)where[k]=v;}
  else if((e.op==="add"&&!reverse)||(e.op==="remove"&&reverse)){if(Object.prototype.hasOwnProperty.call(p,key))throw Error("JSON add exists");assignOrdered(p,key,b,reverse?e.index:undefined);}
  else if((e.op==="remove"&&!reverse)||(e.op==="add"&&reverse)){if(!equal(where,a))throw Error("JSON remove");delete p[key];}
  else throw Error("Unknown JSON edit");
 }
 return root;
}
function jsonText(v){return JSON.stringify(v,null,2)+"\n";}
function splitBlocks(s,indent=""){
 const re=new RegExp("^"+indent+"(?:def|class)\\s+([A-Za-z_][A-Za-z_0-9]*)[^\\n]*\\n","gm"),ms=[...s.matchAll(re)],out={};
 for(let i=0;i<ms.length;i++)out[ms[i][1]]=s.slice(ms[i].index,ms[i+1]?.index??s.length);
 return out;
}
function pythonLiteral(s,name){
 const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("No constant "+name);
 const start=m.index+m[0].length,ch=s[start];
 if(ch==="["||ch==="{"){
  let depth=0,quoted=false,escaped=false;for(let i=start;i<s.length;i++){const c=s[i];if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c==="["||c==="{")depth++;else if(c==="]"||c==="}"){depth--;if(depth===0)return JSON.parse(s.slice(start,i+1));}}
 }
 const end=s.indexOf("\n",start),expr=s.slice(start,end<0?s.length:end).trim();
 if(/^[A-Z_0-9]+(?:\+[A-Z_0-9]+)+$/.test(expr))return expr.split("+").flatMap(n=>pythonLiteral(s,n));
 return JSON.parse(expr);
}
function pinEqual(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}


function leafFrameTransform(input,frames,keyOrders,reverse=false){
 let root=clone(input);
 const at=(path)=>path.reduce((o,k)=>o[k],root);
 for(const f of reverse?[...frames].reverse():frames){
  const expected=reverse?f.after:f.before,desired=reverse?f.before:f.after;
  const expectedExists=reverse?f.after_exists:f.before_exists,desiredExists=reverse?f.before_exists:f.after_exists;
  const parent=at(f.path.slice(0,-1)),key=f.path.at(-1),exists=Object.prototype.hasOwnProperty.call(parent,key);
  if(exists!==expectedExists||(exists&&!equal(parent[key],expected)))throw Error("leaf-frame precondition:"+JSON.stringify(f.path));
  if(desiredExists)parent[key]=clone(desired);else delete parent[key];
 }
 for(const k of reverse?[...keyOrders].reverse():keyOrders){
  const desired=reverse?k.before:k.after,value=at(k.path);
  if(!equal(Object.keys(value).sort(),[...desired].sort()))throw Error("key-order membership:"+JSON.stringify(k.path));
  const result=Object.fromEntries(desired.map(n=>[n,value[n]]));
  if(k.path.length)at(k.path.slice(0,-1))[k.path.at(-1)]=result;else root=result;
 }
 return root;
}
function cacheTransform(input,delta,reverse=false){
 let out=clone(input);
 const from=reverse?delta.new_cache_prefix:delta.old_cache_prefix,to=reverse?delta.old_cache_prefix:delta.new_cache_prefix;
 if(reverse){
  if(!equal(out.entries.slice(delta.old_count),delta.appended_entries))throw Error("cache appended inverse");
  out.entries=out.entries.slice(0,delta.old_count);
  for(const key of Object.keys(delta.added_original_api_commits)){
   if(!equal(out.original_api_commits[key],delta.added_original_api_commits[key]))throw Error("cache original inverse");
   delete out.original_api_commits[key];
  }
 }
 for(const row of out.entries){if(!row.cache_path.startsWith(from+"/"))throw Error("cache prefix");row.cache_path=to+row.cache_path.slice(from.length);}
 if(!reverse){out.entries.push(...clone(delta.appended_entries));Object.assign(out.original_api_commits,clone(delta.added_original_api_commits));}
 out=leafFrameTransform(out,delta.metadata_frames,delta.metadata_key_orders,reverse);
 const originKeys=reverse?delta.origin_keys_before:delta.origin_keys_after,rootKeys=reverse?delta.root_keys_before:delta.root_keys_after;
 if(!equal(Object.keys(out.original_api_commits).sort(),[...originKeys].sort()))throw Error("cache origin order membership");
 out.original_api_commits=Object.fromEntries(originKeys.map(k=>[k,out.original_api_commits[k]]));
 if(!equal(Object.keys(out).sort(),[...rootKeys].sort()))throw Error("cache root order membership");
 return Object.fromEntries(rootKeys.map(k=>[k,out[k]]));
}

function checkNextThreeControl(I,B,H){
 const checks=[],ok=(id,v,detail)=>checks.push({id,pass:!!v,...(detail===undefined?{}:{detail})});
 const current=p=>B[I.current_files[p]],baseline=p=>B[I.baseline_files[p]],J=p=>JSON.parse(current(p)),P=(a,b)=>pinEqual(a,b);
 const C=JSON.parse(B.bound_contract),D=J("CONTROL_DELTA.json"),scope=J("scope.json"),controller=current("prepare_next_history_gate.py"),oldController=baseline("prepare_next_history_gate.py");
 const lists={pins:pythonLiteral(controller,"INPUT_PINS"),controls:pythonLiteral(controller,"CONTROL_FILES"),exec:pythonLiteral(controller,"EXECUTABLE_INPUT_FILES"),modules:pythonLiteral(controller,"EXPECTED_MODULES"),endpoints:pythonLiteral(controller,"EXPECTED_ENDPOINTS")};
 const oldPins=pythonLiteral(oldController,"INPUT_PINS"),M=I.metadata,tree=M.core_tree,leaves=Object.fromEntries(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const relative=p=>p.startsWith(I.prefix+"/")?p.slice(I.prefix.length+1):p;
 for(const[k,r]of Object.entries(I.references))ok("full-reference:"+k,P(H(B[k]),r));
 ok("actual-core",M.core.sha===I.core&&M.core.tree.sha==="9d597ad9b12a460473f6622570ec2a7ecd4bfb00");
 ok("sole-DATA-parent",equal(M.core.parents.map(x=>x.sha),[M.data.sha])&&M.data.sha==="03daaf059c0a7f7659485d3fca8b7fced66320b6");
 ok("sole-approved-DATA-parent",equal(M.data.parents.map(x=>x.sha),["7b7b86f432be608abbe6e964b0de723dd9fac333"]));
 ok("actual-binding",M.binding.sha===I.binding&&equal(M.binding.parents.map(x=>x.sha),[I.core]));
 ok("author-chain",equal(M.author_meta.parents.map(x=>x.sha),[I.binding])&&equal(M.final_meta.parents.map(x=>x.sha),[M.author_meta.sha])&&M.final_meta.sha===I.author_final);
 ok("author-only-additions",M.author_delta.files.length===9&&M.author_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(I.prefix+"/author_checks/")));
 ok("receipt-only-final",M.final_delta.files.length===1&&M.final_delta.files[0].status==="added"&&M.final_delta.files[0].filename===I.prefix+"/author_checks/PUBLICATION_READBACK.json");
 ok("complete-preparation-tree",tree.truncated===false&&tree.sha==="096aaf68990d9da56d06d1a61037441d3a640fa4");
 const roots=[M.core_root_tree,M.core_research_tree,M.core_checkpoints_tree],parts=["research","checkpoints",I.prefix.split("/").at(-1)];
 ok("actual-core-root",roots[0].sha===M.core.tree.sha);
 for(let i=0;i<roots.length;i++){const leaf=roots[i].tree.find(x=>x.path===parts[i]);ok("actual-path-tree:"+parts[i],leaf?.type==="tree"&&leaf.mode==="040000"&&leaf.sha===(roots[i+1]?.sha??tree.sha));}
 for(const[rel,key]of Object.entries(I.current_files)){const l=leaves[rel],r=I.references[key];ok("actual-current-file:"+rel,l?.type==="blob"&&l.mode==="100644"&&l.sha===r.git_blob&&l.size===r.bytes);}
 ok("current-contract-identity",C.reviewed_commit===I.core&&C.source_identity_binding_pending===false&&C.required_report_schema==="p196-next-three-union122-control-review-v1");
 const cc=J("CONTROL_REVIEW_CONTRACT.json"),cn=clone(C);cn.reviewed_commit=cc.reviewed_commit;cn.source_identity_binding_pending=cc.source_identity_binding_pending;
 ok("contract-two-fields-only",cc.reviewed_commit===null&&cc.source_identity_binding_pending===true&&equal(cn,cc));
 const ready=JSON.parse(B.bound_readiness),oldReady=J("READINESS.json"),rn=clone(ready);rn.source_core=oldReady.source_core;rn.current_source_identity_bound=oldReady.current_source_identity_bound;
 ok("readiness-two-fields-only",ready.source_core===I.core&&ready.current_source_identity_bound===true&&equal(rn,oldReady));
 ok("binding-exact-two-mod-two-add",M.binding_delta.files.length===4&&M.binding_delta.files.filter(x=>x.status==="modified").length===2&&M.binding_delta.files.filter(x=>x.status==="added").length===2);
 ok("identity-binding-current",JSON.parse(B.identity_binding).source_core===I.core&&JSON.parse(B.identity_binding).actual_data_snapshot===M.data.sha);
 ok("64-current-role-count",Object.keys(C.roles).length===64);
 for(const[name,r]of Object.entries(C.roles)){const rel=relative(r.path),l=leaves[rel];ok("current-role:"+name,P(H(current(rel)),r)&&l?.sha===r.git_blob&&l?.size===r.bytes&&l.mode==="100644");}
 ok("61-input-pins",Object.keys(lists.pins).length===61&&Object.keys(oldPins).length===61);
 for(const[path,pin]of Object.entries(lists.pins))ok("executable-pin:"+path,P(H(current(path)),pin)&&leaves[path]?.sha===pin.git_blob);
 const changedPins=Object.keys(lists.pins).filter(k=>!equal(lists.pins[k],oldPins[k]));
 for(const name of ["EXPECTED_BASE_MODULES","EXPECTED_EXTRA_MODULES","EXPECTED_PREVIOUS_MODULES","EXPECTED_EXISTING_FOUR_MODULES","EXPECTED_RECEIVED_SIX_MODULES","EXPECTED_INTERMEDIATE_MODULES","EXPECTED_BASE104_MODULES","EXPECTED_HISTORY6_MODULES","EXPECTED_UNION110_MODULES","EXPECTED_RECEIVED174_MODULES","EXPECTED_UNION111_MODULES","EXPECTED_HISTORY3_MODULES","EXPECTED_UNION114_MODULES","EXPECTED_NATIVE8_THREE_MODULES","EXPECTED_UNION117_MODULES","EXPECTED_WIDTH_ELEVEN_MODULES","EXPECTED_UNION118_MODULES","EXPECTED_SMALL_FOURTH_MODULES","EXPECTED_UNION119_MODULES","EXPECTED_NATIVE119_THREE_MODULES","EXPECTED_OLD_MODULES","EXPECTED_LEGACY_MODULES"])ok("literal-provider-array:"+name,equal(pythonLiteral(controller,name),pythonLiteral(oldController,name)));
 ok("exact-seven-input-pin-changes",equal(changedPins.sort(),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"].sort()));
 ok("79-controls-70-executable-inputs",lists.controls.length===79&&lists.exec.length===70&&new Set(lists.controls).size===79&&new Set(lists.exec).size===70);
 for(const[path,list]of [["control",lists.controls],["executable",lists.exec]])ok("complete-"+path+"-files",list.every(p=>typeof current(p)==="string"&&leaves[p]?.mode==="100644"));
 ok("21-complete-delta-pairs",D.file_pairs.length===21&&D.baseline_runtime==="2e41cd746530afd284d926065223b7e140f4f080");
 for(const p of D.file_pairs){
  const a=baseline(p.path),b=current(p.path);ok("delta-before-pin:"+p.path,P(H(a),p.before));ok("delta-after-pin:"+p.path,P(H(b),p.after_pin));
  const forward=p.kind==="exact-text-frames"?applyText(a,p.frames):jsonText(leafFrameTransform(JSON.parse(a),p.frames,p.key_orders));
  const inverse=p.kind==="exact-text-frames"?applyText(b,p.frames,true):jsonText(leafFrameTransform(JSON.parse(b),p.frames,p.key_orders,true));
  ok("full-forward:"+p.path,forward===b);ok("full-inverse:"+p.path,inverse===a);
 }
 const blocks=splitBlocks(controller),oldBlocks=splitBlocks(oldController),methods=splitBlocks(blocks.NativeGate,"    "),oldMethods=splitBlocks(oldBlocks.NativeGate,"    "),F=J("FUNCTION_BINDINGS.json");
 ok("28-top-level-blocks",Object.keys(blocks).length===28&&equal(Object.keys(blocks),Object.keys(oldBlocks)));
 ok("exact-four-changed-blocks",equal(Object.keys(blocks).filter(k=>blocks[k]!==oldBlocks[k]).sort(),["load_scope","bind_control_review","preflight","NativeGate"].sort()));
 for(const x of F.controller)ok("full-block-ledger:"+x.name,P(H(oldBlocks[x.name]),x.before)&&P(H(blocks[x.name]),x.after)&&(blocks[x.name]===oldBlocks[x.name])===x.literal);
 ok("seven-native-methods",Object.keys(methods).length===7&&equal(Object.keys(methods),Object.keys(oldMethods)));
 ok("only-native-totals-change",equal(Object.keys(methods).filter(k=>methods[k]!==oldMethods[k]),["execute"]));
 for(const x of F.native_methods)ok("native-method-ledger:"+x.name,P(H(oldMethods[x.name]),x.before)&&P(H(methods[x.name]),x.after)&&(methods[x.name]===oldMethods[x.name])===x.literal);
 ok("literal-strict-stage5290",methods.stage===oldMethods.stage&&H(methods.stage).bytes===5290&&H(methods.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 for(const name of ["prepare","restore_original_imports","native_limits","child_limits","observed_axioms"])ok("literal-critical-block:"+name,blocks[name]===oldBlocks[name]);
 for(const x of F.restoration_programs)ok("literal-restorer:"+x.path,H(current(x.path)).git_blob===x.git_blob&&H(current(x.path)).bytes===x.bytes&&equal(lists.pins[x.path],oldPins[x.path]));
 const providers=J("PROVIDER_UNION122.json"),project=J("PROJECT_CLOSURE.json"),oldProject=JSON.parse(baseline("PROJECT_CLOSURE.json"));
 ok("literal-122-provider-union",providers.provider_count===122&&providers.source_object_files===244&&P(H(current("PROVIDER_UNION122.json")),oldPins["PROVIDER_UNION122.json"]));
 ok("literal-old-project-rows",equal(project.old_modules,oldProject.old_modules)&&equal(project.legacy_modules,oldProject.legacy_modules));
 ok("scope-three-seven-nine-122",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9&&scope.old_module_count===122&&scope.provider_union_count===122);
 ok("project-three-seven-nine-122",project.new_module_count===3&&project.new_endpoint_count===7&&project.new_native_stages===9&&project.old_module_count===122);
 ok("prepared-unarmed-scope",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ok("only-five-freeze-fields",equal(C.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ok("scope-no-old-build-replay",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
 ok("all-restoration-bindings-ready",Object.entries(scope).filter(([k])=>k.endsWith("_binding_pending")).every(([,v])=>v===false)&&scope.pending122_dependencies.length===0&&scope.portable_provider_ready_count===122);
 ok("exact-target-module-order",equal(scope.targets.map(x=>x.module),lists.modules)&&equal(project.new_modules.map(x=>x.module),lists.modules));
 ok("exact-endpoint-order",equal(scope.targets.flatMap(x=>x.endpoints),lists.endpoints)&&lists.endpoints.length===7);
 ok("target-descriptor",H(canonical(scope.targets)).sha256===pythonLiteral(controller,"TARGET_DESCRIPTOR_SHA")&&C.target_descriptor_sha256===pythonLiteral(controller,"TARGET_DESCRIPTOR_SHA"));
 ok("prospective-125-node-DAG",project.project_order.length===125&&new Set(project.project_order).size===125);
 const seen=new Set(project.standard_modules),edgeRows=[...project.old_modules,...project.new_modules];
 for(const row of edgeRows){ok("topological-imports:"+row.module,!seen.has(row.module)&&row.imports.every(m=>seen.has(m)));seen.add(row.module);}
 ok("all125-unique-project-members",equal([...seen].filter(x=>!project.standard_modules.includes(x)).sort(),project.project_order.slice().sort()));
 ok("new-targets-not-old-providers",scope.targets.every(t=>!Object.hasOwn(providers.providers,t.module)));
 ok("old-two-targets-not-selected",!lists.modules.some(x=>x.endsWith(".SixteenNineSmallOldestForwardFourthProfile")||x.endsWith(".TwoFourteenFourteenWidthFourteen")));
 ok("strict-flags-literal",equal(pythonLiteral(controller,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&equal(pythonLiteral(controller,"FLAGS"),pythonLiteral(oldController,"FLAGS")));
 ok("strict-resource-constants-literal",controller.match(/^CAP=.*$/m)?.[0]===oldController.match(/^CAP=.*$/m)?.[0]&&controller.match(/^BUDGET=.*$/m)?.[0]===oldController.match(/^BUDGET=.*$/m)?.[0]);
 ok("strict-process-guard",blocks.native_limits.includes('len(os.sched_getaffinity(0))==1')&&blocks.native_limits.includes('KERNEL_REPLAY_JOBS')&&blocks.native_limits.includes('KERNEL_REPLAY_BATCH_SIZE')&&blocks.child_limits.includes("RLIMIT_AS")&&blocks.child_limits.includes("RLIMIT_CPU"));
 ok("per-target-exact-three-stages",methods.execute.includes('self.stage(index,"compile",target)')&&methods.execute.includes('self.stage(index,"replay",target)')&&methods.execute.includes('self.stage(index,"audit",target)')&&methods.execute.includes("audit_axioms==compile_axioms"));
 ok("aggregate-exact-nine-stages",methods.execute.includes('len(self.receipts)==9 and len(self.accepted)==3')&&methods.execute.includes('"endpoint_count":7,"explicit_imported_types":7')&&methods.execute.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 ok("aggregate-old122-object-pairs",methods.execute.includes('"old_source_object_files_unchanged":244')&&methods.execute.includes('"old_module_builds":0,"old_module_replays":0'));
 ok("runtime-no-new-archive-intake",D.restoration_program_changes===0||D.restoration_program_changes===false||Array.isArray(D.restoration_program_changes)&&D.restoration_program_changes.length===0);
 const sourceContract=current("source_review_contract.py"),oldContract=baseline("source_review_contract.py");
 ok("source-adapter-two-label-frames-only",applyText(oldContract,D.file_pairs.find(x=>x.path==="source_review_contract.py").frames)===sourceContract);
 ok("strict-all-Git-aliases",sourceContract.includes('("git_blob", "git_blob_sha1")')&&sourceContract.includes("blobs and all(value == target[role")&&sourceContract.includes('all declared Git aliases'));
 const inventory=J("FULL_TYPE_INVENTORY.json"),allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 const raw=(s,name)=>{const m=new RegExp("^theorem "+name+"\\b","m").exec(s);if(!m)throw Error("missing theorem "+name);const start=m.index+m[0].length;return s.slice(start,s.indexOf(":=",start));};
 const args=t=>{let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;const start=++i;let depth=1;for(;i<t.length&&depth;i++){if(t[i]==="(")depth++;if(t[i]===")")depth--;}const g=t.slice(start,i-1);out.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}return out;};
 ok("full-inventory-three-seven",inventory.new_module_count===3&&inventory.new_endpoint_count===7&&inventory.modules.length===3);
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],src=current(relative(t.source_path)),aud=current(relative(t.audit_path)),review=JSON.parse(B["origin:"+i+":review"]),inv=inventory.modules[i],examples=[...aud.matchAll(/^example\b/gm)];
  ok("target-source-origin:"+i,P(H(src),I.references["origin:"+i+":source"])&&src===B["origin:"+i+":source"]&&t.source_origin_commit===I.references["origin:"+i+":source"].commit);
  ok("target-audit-origin:"+i,P(H(aud),I.references["origin:"+i+":audit"])&&aud===B["origin:"+i+":audit"]&&t.audit_origin_commit===I.references["origin:"+i+":audit"].commit);
  ok("target-review-identity:"+i,current(t.original_source_review.local_file)===B["origin:"+i+":review"]&&P(H(B["origin:"+i+":review"]),t.original_source_review));
  ok("genuine-current-source-only:"+i,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false&&review.blockers.length===0&&review.module===t.module&&equal(review.endpoints,t.endpoints));
  ok("exact-source-snapshot:"+i,review.reviewed_commit===t.review_snapshot_commit&&allow.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&equal(t.review_snapshot_files,{}));
  for(const kind of ["source","audit"]){const o=review[kind],aliases=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(o,k));ok("all-source-authority-aliases:"+i+":"+kind,o.commit===t[kind+"_origin_commit"]&&o.path===t[kind+"_origin_path"]&&o.bytes===t[kind+"_bytes"]&&o.sha256===t[kind+"_sha256"]&&aliases.length>0&&aliases.every(k=>o[k]===t[kind+"_git_blob"]));}
  ok("exact-numeric-import-count:"+i,Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===[2,1,4][i]&&t.explicit_imported_types===[2,1,4][i]&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  ok("target-genuine-schema:"+i,allow.per_module[t.module]===review.schema&&allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed");
  ok("exact-public-and-audit-count:"+i,[...src.matchAll(/^theorem /gm)].length===t.endpoints.length&&examples.length===t.endpoints.length);
  ok("exact-target-imports:"+i,equal([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports)&&equal([...aud.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[t.module]));
  ok("both-axiom-diagnostics:"+i,equal([...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.endpoints)&&equal([...aud.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.endpoints));
  for(let j=0;j<t.endpoints.length;j++){
   const ep=t.endpoints[j],rt=raw(src,ep.slice(t.module.length+1)),aStart=examples[j].index+examples[j][0].length,ra=aud.slice(aStart,aud.indexOf(":=",aStart)),a=args(rt);
   for(const[map,value]of [["raw_public_types",rt],["raw_expanded_types",ra],["full_public_types",rt.trim()],["full_expanded_types",ra.trim()]])ok("complete-type-map:"+ep+":"+map,review[map][ep]===value&&inv[map][ep]===value);
   ok("literal-source-audit-type:"+ep,rt===ra);
   ok("explicit-callers:"+ep,equal(a,t.argument_order[ep])&&equal(a,review.argument_order[ep])&&a.length===t.explicit_argument_counts[ep]&&a.length===review.explicit_argument_counts[ep]&&aud.replace(/\s+/g," ").includes("exact "+ep+" "+a.join(" ")));
  }
 }
 const adapterSource=current(relative(scope.targets[0].source_path)),adapterAudit=current(relative(scope.targets[0].audit_path)),suffix="\n"+scope.targets[0].endpoints.map(e=>"#print axioms "+e).join("\n")+"\n";
 ok("Task16-source-original-prefix",adapterSource.startsWith(B.original_adapter_source)&&adapterSource.slice(B.original_adapter_source.length)===suffix&&H(suffix).bytes===224);
 ok("Task16-audit-original-prefix",adapterAudit.startsWith(B.original_adapter_audit)&&adapterAudit.slice(B.original_adapter_audit.length)===suffix);
 const cache=J("GIT_ORIGIN_CACHE_MANIFEST.json"),cd=D.cache_manifest_delta,oldCache=JSON.parse(baseline(cd.path));
 ok("whole-cache-forward",jsonText(cacheTransform(oldCache,cd))===current(cd.path));
 ok("whole-cache-inverse",jsonText(cacheTransform(cache,cd,true))===baseline(cd.path));
 ok("cache450-89-44",cache.entries.length===450&&Object.keys(cache.original_api_commits).length===89&&cache.entries.filter(x=>x.content_kind!=="utf8").length===44&&cache.scope.unread_saved_log_entries===16);
 ok("old441-plus-exact-nine",cd.old_count===441&&cd.appended_entries.length===9&&cache.entries.length===441+9&&Object.keys(cd.added_original_api_commits).length===6);
 ok("cache-summary-exact",cache.scope.addresses===450&&cache.scope.original_commits===89&&cache.scope.utf8_entries===406&&cache.scope.opaque_binary_entries===44&&cache.scope.total_bytes===cache.entries.reduce((n,x)=>n+x.expected.bytes,0)&&cache.scope.inherited_complete_text_hash_checks===381&&cache.scope.new_complete_text_hash_checks===9);
 const actualCache=Object.fromEntries(M.data_cache_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ok("actual-DATA-cache-complete",M.data_cache_tree.truncated===false&&Object.keys(actualCache).length===450&&M.data_cache_tree.sha==="a1f6373020f7d171c2704b0b8f78732c37f0ec81");
 const seenAddr=new Set();
 for(let i=0;i<cache.entries.length;i++){
  const e=cache.entries[i],local=e.cache_path.slice(cache.cache_prefix.length+1),l=actualCache[local],p=leaves[relative(e.cache_path)],addr=e.original_commit+":"+e.original_path;
  ok("actual-cache-leaf:"+i,e.cache_path.startsWith(I.prefix+"/origin-cache/")&&l?.type==="blob"&&l.mode===e.expected.mode&&l.sha===e.expected.git_blob_sha1&&l.size===e.expected.bytes&&p?.sha===l.sha&&p.size===l.size&&!seenAddr.has(addr));seenAddr.add(addr);
  if(i<441){const normalized=clone(e);normalized.cache_path=oldCache.cache_prefix+normalized.cache_path.slice(cache.cache_prefix.length);ok("literal-inherited-address:"+i,equal(normalized,oldCache.entries[i]));}
  else{
   const origin=cache.original_api_commits[e.original_commit],chain=e.original_path_chain;
   ok("added-origin-chain:"+i,origin.tree.sha===e.original_root_tree&&chain[0].parent_tree_sha===origin.tree.sha&&chain.every((x,j)=>j===0||x.parent_tree_sha===chain[j-1].sha)&&chain.map(x=>x.path).join("/")===e.original_path&&chain.at(-1).sha===e.expected.git_blob_sha1&&e.original_leaf.sha===e.expected.git_blob_sha1);
   const key=Object.keys(I.references).find(k=>k.startsWith("origin:")&&I.references[k].commit===e.original_commit&&I.references[k].path===e.original_path);
   ok("added-complete-ordinary-body:"+i,!!key&&P(H(B[key]),{bytes:e.expected.bytes,sha256:e.expected.sha256,git_blob:e.expected.git_blob_sha1})&&e.content_kind==="utf8");
  }
 }
 for(const[k,v]of Object.entries(oldCache.original_api_commits))ok("literal-old-original-commit:"+k,equal(cache.original_api_commits[k],v));
 for(const[k,v]of Object.entries(cd.added_original_api_commits))ok("actual-new-original-commit:"+k,equal(cache.original_api_commits[k],v)&&equal(v,M.added_original_commits[k]));
 const reader=current("git_origin_cache.py"),oldReader=baseline("git_origin_cache.py"),rb=splitBlocks(reader),ob=splitBlocks(oldReader);
 ok("reader-callables-literal",equal(Object.keys(rb),Object.keys(ob))&&Object.keys(rb).every(k=>rb[k]===ob[k]));
 ok("reader-derived-prefix-guard",reader.includes('CACHE_PREFIX.rsplit("/", 1)[0] + "/"')&&reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 450, 89, 44"));
 const prep=I.prefix+"/";for(const[value,expected]of [[prep+"sources/A",true],[prep.slice(0,-1),false],[prep.slice(0,-1)+"-sibling/A",false],["research/checkpoints/actual196-next-two-history-union122-native-preparation/A",false],["other/"+prep+"A",false]])ok("cache-prefix-boundary:"+value,value.startsWith(prep)===expected);
 const wf=current("research-serotine95-next-history.yml.txt");
 ok("workflow-exact-four-frames",applyText(baseline("research-serotine95-next-history.yml.txt"),D.file_pairs.find(x=>x.path==="research-serotine95-next-history.yml.txt").frames)===wf);
 ok("workflow-no-active-file",!Object.keys(leaves).some(p=>p.startsWith(".github/workflows/"))&&M.core_delta.files.every(x=>x.filename.startsWith(I.prefix+"/")));
 const receipt=JSON.parse(B.author_receipt);
 ok("author-receipt-current",receipt.source_core===I.core&&receipt.source_binding_commit===I.binding&&receipt.author_export_commit===M.author_meta.sha);
 ok("source-reviewed-not-native-promoted",scope.targets.every(x=>x.native_status==="SOURCE_REVIEWED_UNCOMPILED")&&C.current_approval===null&&C.future_activation_base===null);
 return {schema:"p196-next-three-independent-current-control-checks-v1",reviewed_commit:I.core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,counts:{ordinary_references:Object.keys(I.references).length,current_complete_files:Object.keys(I.current_files).length,roles:64,input_pins:61,controls:79,executable_inputs:70,delta_file_pairs:21,cache_entries:450,original_commits:89,opaque_metadata_only:44,unread_saved_logs:16,new_modules:3,full_endpoints:7,native_stages:9,old_providers:122,prospective_nodes:125},qualification:"Independent ordinary-source/control checks only. Author counters are not credited. No Lean, Python, original terminal, archive, saved-log body, opaque object body, accepted proof replay, ref update, or workflow activation was performed."};
}

