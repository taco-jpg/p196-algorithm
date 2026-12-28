const reviewCacheStatusRetry = function reviewCacheStatusRetry(B,I,H){
  const checks=[],interfaces=[],dynamicInterfaces=[],diffDetails=[];
  const rawH=H, hashCache=new Map(); H=text=>{if(!hashCache.has(text))hashCache.set(text,rawH(text));return hashCache.get(text);};
  const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const pin=o=>({bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob});
  const ck=(group,name,pass,detail)=>{checks.push({group,name,pass:!!pass,...(detail===undefined?{}:{detail})});return !!pass;};
  const j=n=>JSON.parse(B[n]); const clone=v=>JSON.parse(JSON.stringify(v));
  const escape=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
  const jsonText=o=>JSON.stringify(o,null,2)+"\n";
  const sub=I.metadata.subtree, leaves=Object.fromEntries(sub.tree.map(x=>[x.path,x]));
  const currentLeaf=path=>leaves[path.startsWith(I.prefix+"/")?path.slice(I.prefix.length+1):path];
  const leafMatch=(path,p)=>{const q=currentLeaf(path);return q&&q.type==="blob"&&q.mode==="100644"&&q.sha===p.git_blob&&q.size===p.bytes;};
  const coreContract=j("CONTROL_REVIEW_CONTRACT.json"), boundContract=j("bound/CONTROL_REVIEW_CONTRACT.json");
  const bodyPin={}; for(const [name,rec]of Object.entries(I.reference_records)){
    const p=H(B[name]);bodyPin[name]=p;ck("complete_inputs","full_reference_"+name,typeof B[name]==="string"&&eq(p,pin(rec))&&rec.complete===true&&rec.kind==="ordinary-utf8-text");
  }
  for(const [name,rec]of Object.entries(I.metadata_evidence))ck("complete_inputs","full_metadata_"+name,eq(H(rec.body),pin(rec))&&eq(JSON.parse(rec.body),I.metadata[name])&&rec.complete===true);
  ck("actual_source","core_identity",I.metadata.core.sha===I.core&&I.metadata.core.tree.sha===I.core_tree);
  ck("actual_source","sole_retired_parent",eq(I.metadata.core.parents.map(x=>x.sha),[I.actual_parent])&&I.metadata.parent.sha===I.actual_parent);
  ck("actual_source","complete_recursive_tree",sub.sha===I.core_subtree&&sub.truncated===false&&sub.tree.length===1407);
  const pathTrees=[I.metadata.root_tree,I.metadata.research_tree,I.metadata.checkpoints_tree];
  const segments=I.prefix.split("/");let pathSha=I.core_tree;
  for(let x=0;x<3;x++){const t=pathTrees[x],row=t.tree.find(y=>y.path===segments[x]);ck("actual_source","actual_prefix_chain_"+x,t.sha===pathSha&&t.truncated===false&&row?.type==="tree"&&row.mode==="040000");pathSha=row?.sha;}
  ck("actual_source","actual_preparation_subtree",pathSha===I.core_subtree);
  const delta=j("cache-status-retry/REPAIR_DELTA.json"), normal=j("cache-status-retry/PARENT_NORMALIZATION.json");
  ck("exact_delta","declared_actual_parent",delta.actual_inactive_parent===I.actual_parent&&delta.actual_parent_tree===I.metadata.parent.tree.sha&&delta.baseline_source===I.baseline);
  ck("exact_delta","two_executable_files_only",eq(delta.runtime_source_changes,["git_origin_cache.py","prepare_next_history_gate.py"])&&delta.pairs.length===8);
  const expectedDiff=delta.pairs.map(p=>({filename:I.prefix+"/"+p.file,status:"modified",sha:bodyPin[p.file].git_blob})).concat(["cache-status-retry/REPAIR_DELTA.json","cache-status-retry/PARENT_NORMALIZATION.json"].map(n=>({filename:I.prefix+"/"+n,status:"added",sha:bodyPin[n].git_blob})));
  ck("exact_delta","actual_exact_8mod_2add",eq(I.metadata.diff.files.map(x=>({filename:x.filename,status:x.status,sha:x.sha})).sort((a,b)=>a.filename.localeCompare(b.filename)),expectedDiff.sort((a,b)=>a.filename.localeCompare(b.filename))));
  function patchJSON(obj,frames,inverse,group,label){
    let out=clone(obj);const f=inverse?[...frames].reverse():frames;
    for(let x=0;x<f.length;x++){const q=f[x],p=q.path;let at=out;for(const key of p.slice(0,-1))at=at[key];const key=p.at(-1),be=inverse?q.after_exists:q.before_exists,ae=inverse?q.before_exists:q.after_exists,before=inverse?q.after:q.before,after=inverse?q.before:q.after;
      ck(group,label+"_"+(inverse?"inverse":"forward")+"_frame_"+x,Object.hasOwn(at,key)===be&&(!be||eq(at[key],before)));
      if(ae)at[key]=clone(after);else delete at[key];
    }return out;
  }
  for(const p of delta.pairs){
    const before=B["before/"+p.file],after=B[p.file];
    ck("exact_delta",p.file+"_before_pin",eq(H(before),p.before_pin));
    ck("exact_delta",p.file+"_after_pin",eq(H(after),p.after_pin));
    if(p.kind==="unique-text-frames"){
      let fwd=before;for(const[x,f]of p.frames.entries()){ck("exact_delta",p.file+"_unique_forward_"+x,fwd.split(f.before).length-1===1);fwd=fwd.replace(f.before,f.after);}
      let inv=after;for(const[x,f]of [...p.frames].reverse().entries()){ck("exact_delta",p.file+"_unique_inverse_"+x,inv.split(f.after).length-1===1);inv=inv.replace(f.after,f.before);}
      ck("exact_delta",p.file+"_whole_forward",fwd===after);ck("exact_delta",p.file+"_whole_inverse",inv===before);
    }else{
      const f=patchJSON(JSON.parse(before),p.frames,false,"exact_delta",p.file),v=patchJSON(JSON.parse(after),p.frames,true,"exact_delta",p.file);
      ck("exact_delta",p.file+"_whole_forward",eq(f,JSON.parse(after))&&jsonText(f)===after);
      ck("exact_delta",p.file+"_whole_inverse",eq(v,JSON.parse(before))&&jsonText(v)===before);
    }
    diffDetails.push({file:p.file,kind:p.kind,frames:p.frames.length,before:pin(p.before_pin),after:pin(p.after_pin)});
  }
  ck("parent_normalization","actual_parent_exact",normal.parent===I.actual_parent);
  for(const[name,n]of Object.entries(normal.normalizations)){
    const before=B["before/"+name];ck("parent_normalization",name+"_actual_parent_pin",eq(H(before),n.actual_parent_pin));
    const prepared=patchJSON(JSON.parse(before),n.frames,false,"parent_normalization",name),txt=jsonText(prepared);
    ck("parent_normalization",name+"_prepared_pin",eq(H(txt),n.prepared_baseline_pin));
    const inv=patchJSON(prepared,n.frames,true,"parent_normalization",name);
    ck("parent_normalization",name+"_whole_inverse",jsonText(inv)===before);
  }
  ck("parent_normalization","exact_five_scope_fields",eq(normal.normalizations["scope.json"].frames.map(x=>x.path.join(".")),["status","source_commit","activation_base","root_control_review","independent_control_review"]));
  ck("parent_normalization","prepared_scope_literal",B["scope.json"]===B["baseline/scope.json"]);
  const scope=j("scope.json");ck("parent_normalization","unarmed_scope",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  const reader=B["git_origin_cache.py"],readerBefore=B["before/git_origin_cache.py"],code=B["prepare_next_history_gate.py"],codeBefore=B["before/prepare_next_history_gate.py"];
  ck("executable_preservation","one_exact_status_substitution",readerBefore.split('"ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"').length===2&&reader===readerBefore.replace('"ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"','"ACTUAL_DATA_SNAPSHOT_BOUND"')&&!reader.includes("ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"));
  ck("executable_preservation","no_status_widening",/self\.binding\["status"\] == "ACTUAL_DATA_SNAPSHOT_BOUND"/.test(reader)&&!reader.includes('self.binding["status"] in'));
  const blocks=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)[(:]/gm)];return Object.fromEntries(m.map((x,k)=>[x[1],s.slice(x.index,m[k+1]?.index??s.length)]));};
  const bc=blocks(code),bb=blocks(codeBefore);ck("executable_preservation","all28_names",eq(Object.keys(bc),Object.keys(bb))&&Object.keys(bc).length===28);
  for(const[n,body]of Object.entries(bc))ck("executable_preservation","literal_controller_block_"+n,body===bb[n]);
  const methods=s=>{const m=[...s.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return Object.fromEntries(m.map((x,k)=>[x[1],s.slice(x.index,m[k+1]?.index??s.length)]));};
  const mc=methods(bc.NativeGate),mb=methods(bb.NativeGate);ck("executable_preservation","all7_methods",eq(Object.keys(mc),Object.keys(mb))&&Object.keys(mc).length===7);
  for(const[n,body]of Object.entries(mc))ck("executable_preservation","literal_native_method_"+n,body===mb[n]);
  const stagePin=H(mc.stage);ck("executable_preservation","strict_stage5290",stagePin.bytes===5290&&stagePin.git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d"&&eq(stagePin,delta.native_stage));
  const inputPins=s=>{const at=s.indexOf("INPUT_PINS=")+11,start=s.indexOf("{",at);let depth=0,inString=false,slash=false;for(let n=start;n<s.length;n++){const c=s[n];if(inString){if(slash)slash=false;else if(c==="\\")slash=true;else if(c==='"')inString=false;}else if(c==='"')inString=true;else if(c==="{")depth++;else if(c==="}"&&--depth===0)return JSON.parse(s.slice(start,n+1));}throw Error("INPUT_PINS boundary");};
  const inputs=inputPins(code),oldInputs=inputPins(codeBefore);ck("actual_bindings","exact65_inputs",Object.keys(inputs).length===65&&eq(Object.keys(inputs),Object.keys(oldInputs)));
  for(const[n,p]of Object.entries(inputs)){
    ck("actual_bindings","input_body_"+n,eq(H(B[n]),p));
    ck("actual_bindings","input_actual_leaf_"+n,leafMatch(I.prefix+"/"+n,p));
    ck("actual_bindings","input_delta_"+n,n==="git_origin_cache.py"?!eq(p,oldInputs[n]):eq(p,oldInputs[n]));
  }
  ck("actual_bindings","bound_exact_core",boundContract.reviewed_commit===I.core&&boundContract.source_identity_binding_pending===false&&coreContract.reviewed_commit===null&&coreContract.source_identity_binding_pending===true);
  ck("actual_bindings","exact68_roles",Object.keys(boundContract.roles).length===68&&eq(boundContract.roles,coreContract.roles));
  const rolesBefore=j("before/CONTROL_REVIEW_CONTRACT.json").roles;
  for(const[name,p]of Object.entries(boundContract.roles)){
    const file=p.path.slice(I.prefix.length+1);
    ck("actual_bindings","role_body_"+name,eq(H(B[file]),pin(p)));
    ck("actual_bindings","role_actual_leaf_"+name,leafMatch(p.path,p));
    ck("actual_bindings","role_delta_"+name,["controller","origin_cache_adapter"].includes(name)?!eq(p,rolesBefore[name]):eq(p,rolesBefore[name]));
  }
  const boundDiff=I.metadata.bound_diff;
  ck("actual_bindings","bound_sole_source_parent",I.metadata.bound.sha===I.bound&&eq(I.metadata.bound.parents.map(x=>x.sha),[I.core]));
  const boundFiles=["CONTROL_REVIEW_CONTRACT.json","READINESS.json","cache-status-retry/binding/ACTUAL_SOURCE_BINDING.json","cache-status-retry/binding/ACTUAL_GIT_LEAVES.json","cache-status-retry/binding/BINDING_CHECKS.json"];
  ck("actual_bindings","bound_exact_2mod_3add",eq(boundDiff.files.map(x=>[x.filename.slice(I.prefix.length+1),x.status,x.sha]).sort(),boundFiles.map((n,i)=>[n,i<2?"modified":"added",bodyPin["bound/"+n].git_blob]).sort()));
  const cb=clone(coreContract);cb.reviewed_commit=I.core;cb.source_identity_binding_pending=false;cb.status="CURRENT_EXECUTABLE_SOURCE_IDENTITY_BOUND_CONTROLS_PENDING";
  ck("actual_bindings","bound_contract_exact_identity_and_documentary_status",eq(cb,boundContract));
  const ready=clone(j("READINESS.json"));ready.status="CURRENT_EXECUTABLE_SOURCE_IDENTITY_BOUND_CONTROLS_PENDING";ready.source_core=I.core;ready.current_source_identity_bound=true;ready.blocked_by=ready.blocked_by.filter(x=>x!=="actual_executable_source_identity_binding");
  ck("actual_bindings","bound_readiness_exact_four_documentary_fields",eq(ready,j("bound/READINESS.json")));
  const identity=j("bound/cache-status-retry/binding/ACTUAL_SOURCE_BINDING.json"),proofs=j("bound/cache-status-retry/binding/ACTUAL_GIT_LEAVES.json");
  ck("actual_bindings","identity_actual_core",identity.source_commit===I.core&&identity.source_tree===I.core_tree&&identity.source_parent===I.actual_parent&&eq(identity.source_metadata,I.metadata.core));
  ck("actual_bindings","identity_roles_and_inputs",eq(identity.roles,boundContract.roles)&&identity.actual_role_count===68&&identity.actual_input_count===65&&identity.old_inputs_literal===64);
  ck("actual_bindings","complete68_path_records",proofs.source_commit===I.core&&proofs.roles.length===68);
  for(const p of proofs.roles){let tree=I.core_tree,ok=p.o.commit===I.core&&eq(pin(p.o),pin(boundContract.roles[p.o.key]))&&p.o.path===boundContract.roles[p.o.key].path&&eq(p.parts,p.o.path.split("/"))&&p.chain.length===p.parts.length;
    for(let x=0;x<p.chain.length;x++){const r=p.chain[x],last=x===p.chain.length-1;ok=ok&&r.parent_tree_sha===tree&&r.path===p.parts[x]&&r.mode===(last?"100644":"040000")&&r.type===(last?"blob":"tree");tree=r.sha;}
    ok=ok&&tree===p.o.git_blob&&p.leaf.sha===tree&&p.leaf.size===p.o.bytes&&leafMatch(p.o.path,p.o);
    ck("actual_bindings","complete_path_"+p.o.key,ok);
  }
  const current=j("ORIGIN_CACHE_BINDING.json"),manifest=j("GIT_ORIGIN_CACHE_MANIFEST.json");
  for(const n of ["ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","PROVIDER_UNION123.json","RUNTIME_TARGETS.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","SOURCE_REVIEW_BINDINGS.json","source_review_contract.py","research-serotine95-next-history.yml.txt"])ck("unchanged_authorities","literal_"+n,B[n]===B["baseline/"+n]);
  ck("cache_provenance","fixed467_97_45",manifest.entries.length===467&&Object.keys(manifest.original_api_commits).length===97&&manifest.entries.filter(x=>x.content_kind==="opaque_binary").length===45);
  ck("cache_provenance","reader_counts_exact",reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 467, 97, 45"));
  ck("cache_provenance","actual_cache_subtree",currentLeaf("origin-cache")?.sha===current.snapshot_cache_tree&&current.snapshot_cache_tree==="fbad48e071e32969ebf59323f44c1a129c825a81"&&identity.actual_origin_cache_tree.parent_tree===I.core_subtree&&identity.actual_origin_cache_tree.entry.sha===current.snapshot_cache_tree&&proofs.unchanged_cache_tree.parent_tree===I.core_subtree&&proofs.unchanged_cache_tree.entry.sha===current.snapshot_cache_tree);
  ck("cache_provenance","cache_snapshot_authority",current.snapshot_commit==="dd20f7c159f2340e8e81565a41ff9d2e95d2732a"&&current.snapshot_actual_metadata.sha===current.snapshot_commit&&current.snapshot_actual_metadata.tree.sha===current.snapshot_tree&&current.cache_prefix===I.prefix+"/origin-cache");
  ck("cache_provenance","manifest_exact_pins",eq(pin(current.manifest_origin),H(B["GIT_ORIGIN_CACHE_MANIFEST.json"]))&&current.manifest_origin.commit===current.snapshot_commit);
  const keys=new Set(),paths=new Set();for(const[x,e]of manifest.entries.entries()){
    const key=e.original_commit+"\0"+e.original_path,expected=e.expected;let tree=manifest.original_api_commits[e.original_commit]?.tree.sha;
    let ok=!keys.has(key)&&!paths.has(e.cache_path)&&tree===e.original_root_tree&&e.original_path_chain.length===e.original_path.split("/").length;
    keys.add(key);paths.add(e.cache_path);
    for(const[n,r]of e.original_path_chain.entries()){const last=n===e.original_path_chain.length-1;ok=ok&&r.parent_tree_sha===tree&&r.path===e.original_path.split("/")[n]&&r.type===(last?"blob":"tree")&&r.mode===(last?"100644":"040000");tree=r.sha;}
    ok=ok&&tree===expected.git_blob_sha1&&e.original_leaf.sha===tree&&e.original_leaf.size===expected.bytes&&e.cache_path===current.cache_prefix+"/"+e.original_commit+"/"+e.original_path;
    ck("cache_provenance","origin_chain_"+x,ok);
    ck("cache_provenance","actual_cache_leaf_"+x,leafMatch(e.cache_path,{bytes:expected.bytes,git_blob:expected.git_blob_sha1}));
  }
  ck("cache_provenance","exact_current_cache_leaf_set",eq(sub.tree.filter(x=>x.type==="blob"&&x.path.startsWith("origin-cache/")).map(x=>I.prefix+"/"+x.path).sort(),[...paths].sort()));
  const defs=[
    ["git_origin_cache.py","self.binding","ORIGIN_CACHE_BINDING.json",["schema","status"]],
    ["git_origin_cache.py","self.manifest","GIT_ORIGIN_CACHE_MANIFEST.json",["schema"]],
    ["restore_union91.py","union","PROVIDER_UNION.json",["schema"]],
    ["restore_union91.py","binding","RECEIVING_BINDING.json",["schema","status"]],
    ["restore_union91.py","descriptor","RECEIVED_1912.json",["schema","status"]],
    ["restore_original_members.py","descriptor","ADDITIONAL_ORIGINAL_IMPORTS.json",["schema","status"]],
    ["restore_received_git3.py","plan","EXTRA_PROVIDER_RESTORATION_PLAN.json",["schema","status"]],
    ["restore_existing_git4.py","plan","EXTRA_EXISTING_GIT4_PLAN.json",["schema","status"]],
    ["restore_received_git6.py","plan","EXTRA_RECEIVED_GIT6_PLAN.json",["schema","status"]],
    ["restore_received_history6.py","plan","EXTRA_RECEIVED_HISTORY6_PLAN.json",["schema","status"]],
    ["restore_received_git1.py","plan","EXTRA_RECEIVED_GIT1_PLAN.json",["schema","status"]],
    ["restore_existing_history3.py","plan","EXTRA_EXISTING_HISTORY3_PLAN.json",["schema","status"]],
    ["restore_received_native8_three.py","plan","EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",["schema","status"]],
    ["restore_received_width_eleven.py","plan","EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",["schema","status"]],
    ["restore_received_small_fourth.py","plan","EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",["schema","status"]],
    ["restore_received_native119_three.py","plan","EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",["schema","status"]],
    ["restore_received_task16.py","plan","EXTRA_RECEIVED_TASK16_PLAN.json",["schema","status"]],
    ["source_review_contract.py","schemas","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",["schema"]],
    ["prepare_next_history_gate.py","project","PROJECT_CLOSURE.json",["schema"]],
    ["prepare_next_history_gate.py","scope","scope.json",["schema"]],
    ["prepare_next_history_gate.py","schemas","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",["schema"]],
    ["prepare_next_history_gate.py","bindings","ORIGINAL_GIT_BINDINGS.json",["schema"]]
  ];
  const planVars=[["extra_plan","EXTRA_PROVIDER_RESTORATION_PLAN.json",["schema"]],["existing_plan","EXTRA_EXISTING_GIT4_PLAN.json",["schema","status"]],["received_plan","EXTRA_RECEIVED_GIT6_PLAN.json",["schema","status"]],["history6_plan","EXTRA_RECEIVED_HISTORY6_PLAN.json",["schema","status"]],["received174_plan","EXTRA_RECEIVED_GIT1_PLAN.json",["schema","status"]],["existing3_plan","EXTRA_EXISTING_HISTORY3_PLAN.json",["schema","status"]],["native8_plan","EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",["schema","status"]],["w11_plan","EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",["schema","status"]],["sf_plan","EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",["schema","status"]],["n119_plan","EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",["schema","status"]],["t16_plan","EXTRA_RECEIVED_TASK16_PLAN.json",["schema","status"]]];
  for(const[v,f,fields]of planVars)defs.push(["prepare_next_history_gate.py",v,f,fields]);
  function requirements(source,variable,field){return [...source.matchAll(new RegExp(escape(variable)+'\\["'+field+'"\\]\\s*==\\s*"([^"]+)"',"g"))].map(x=>x[1]);}
  for(const [consumer,variable,file,fields]of defs)for(const field of fields){const demanded=requirements(B[consumer],variable,field),actual=j(file)[field],ok=demanded.length>0&&demanded.every(x=>x===actual);ck("static_interfaces",consumer+"_"+variable+"_"+field,ok);interfaces.push({consumer,variable,input:file,field,demands:demanded,actual,pass:ok});}
  const oldDemand=requirements(readerBefore,"self.binding","status");
  ck("measured_regression","old_actual_pair_fails",oldDemand.length===1&&oldDemand[0]==="ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING"&&oldDemand[0]!==current.status);
  ck("measured_regression","current_actual_pair_matches",eq(requirements(reader,"self.binding","status"),["ACTUAL_DATA_SNAPSHOT_BOUND"])&&current.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
  ck("measured_regression","schema_already_matched",eq(requirements(readerBefore,"self.binding","schema"),requirements(reader,"self.binding","schema"))&&current.schema==="p196-git-origin-cache-binding-v1");
  ck("measured_regression","closed_channels_not_inputs",Object.keys(I.reference_records).every(n=>!/(?:ORIGINAL_LOG|TERMINAL|\.olean|\.zip|\.tar)(?:$|\/)/i.test(n))&&Object.values(I.review_actions).every(x=>x===0));
  const descriptorConsumers=["restore_union91.py","restore_received_git3.py","restore_received_git6.py","restore_received_git6.py","restore_received_git6.py","restore_received_history6.py","restore_received_history6.py","restore_received_git1.py","restore_received_native8_three.py","restore_received_width_eleven.py","restore_received_small_fourth.py","restore_received_native119_three.py","restore_received_task16.py"];
  ck("received_interfaces","exact13_descriptors",I.descriptor_origins.length===13);
  for(let x=0;x<13;x++){const file="descriptor/"+x,d=j(file),consumer=descriptorConsumers[x],origin=I.descriptor_origins[x].origin;
    ck("received_interfaces","descriptor_pin_"+x,eq(H(B[file]),pin(origin)));
    for(const field of ["schema","status"]){const req=requirements(B[consumer],"descriptor",field),ok=req.length>0&&req.every(s=>s===d[field]);ck("received_interfaces","descriptor_"+x+"_"+field,ok);interfaces.push({consumer,variable:"descriptor",input:file,field,demands:req,actual:d[field],pass:ok});}
    ck("received_interfaces","descriptor_no_native_credit_"+x,d.original196_status==="UNDECIDED");
  }
  for(const n of Object.keys(B).filter(x=>/^(?:received[^/]*\/|RECEIVED174_ORIGINAL_CASE\.json$)/.test(x)&&x.endsWith("CASE.json"))){const req=requirements(B["validate_received_originals.py"],"case","schema");ck("received_interfaces","case_schema_"+n,req.length===1&&j(n).schema===req[0]);}
  const dynamic=[["restoration","restore_union91.py","VERIFIED"],["extra_result","restore_received_git3.py","VERIFIED_RECEIVED_GIT3_DATA_ONLY"],["existing4_result","restore_existing_git4.py","VERIFIED_EXISTING_GIT4_DATA_ONLY"],["received6_result","restore_received_git6.py","VERIFIED_RECEIVED_GIT6_DATA_ONLY"],["history6_result","restore_received_history6.py","VERIFIED_RECEIVED_HISTORY6_DATA_ONLY"],["received174_result","restore_received_git1.py","VERIFIED_RECEIVED_GIT1_DATA_ONLY"],["existing3_result","restore_existing_history3.py","VERIFIED_EXISTING_HISTORY3_DATA_ONLY"],["native8_result","restore_received_native8_three.py","VERIFIED_RECEIVED_NATIVE8_THREE_DATA_ONLY"],["w11_result","restore_received_width_eleven.py","VERIFIED_RECEIVED_WIDTH_ELEVEN_DATA_ONLY"],["sf_result","restore_received_small_fourth.py","VERIFIED_RECEIVED_SMALL_FOURTH_DATA_ONLY"],["n119_result","restore_received_native119_three.py","VERIFIED_RECEIVED_NATIVE119_THREE_DATA_ONLY"],["t16_result","restore_received_task16.py","VERIFIED_RECEIVED_TASK16_DATA_ONLY"]];
  for(const[variable,producer,value]of dynamic){const req=requirements(code,variable,"status"),outputs=[...B[producer].matchAll(/"status"\s*:\s*"([^"]+)"/g)].map(x=>x[1]),ok=req.length>0&&req.every(x=>x===value)&&outputs.includes(value);ck("dynamic_interfaces",variable+"_output_consumer_status",ok);dynamicInterfaces.push({producer,consumer:"prepare_next_history_gate.py",variable,required:value,producer_declares:outputs.includes(value),consumer_demands:req,pass:ok,qualification:"Static producer/consumer text agreement only; no execution."});}
  const targets=j("RUNTIME_TARGETS.json"),allow=j("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
  ck("fixed_scope","two_targets_full5",targets.length===2&&targets.reduce((s,t)=>s+t.endpoints.length,0)===5&&scope.new_module_count===2&&scope.new_endpoint_count===5&&scope.new_native_stages===6&&scope.old_module_count===123);
  ck("fixed_scope","target_descriptors_literal",eq(scope.targets,targets));
  const union=j("PROVIDER_UNION123.json");ck("fixed_scope","accepted123_import_only",union.provider_count===123&&union.ready_provider_count===123&&union.source_object_files===246&&union.order.length===123&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0);
  ck("fixed_scope","task16_not_target",targets.every(t=>!t.module.endsWith(".OneSixHighThirdIncomingBound"))&&union.order.includes("P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"));
  for(const t of targets){
    const review=j(t.original_source_review.local_file);
    ck("source_api_interfaces",t.module+"_genuine_status",review.schema===t.source_review_schema&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.native_acceptance===false);
    ck("source_api_interfaces",t.module+"_exact_report_origin",eq(H(B[t.original_source_review.local_file]),pin(t.original_source_review)));
    ck("source_api_interfaces",t.module+"_reviewed_snapshot",review.reviewed_commit===t.review_snapshot_commit&&allow.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit);
    ck("source_api_interfaces",t.module+"_allowlist_exact",allow.per_module[t.module]===review.schema&&allow.representation_per_module[t.module]===t.source_review_representation);
    ck("source_api_interfaces",t.module+"_complete_endpoint_contract",eq(review.endpoints,t.endpoints)&&review.explicit_imported_types===t.endpoints.length&&review.blockers.length===0);
    for(const role of ["source","audit"]){const local=t[role+"_path"].slice(I.prefix.length+1),p={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};ck("source_api_interfaces",t.module+"_"+role+"_unchanged_exact_body_and_leaf",eq(H(B[local]),p)&&leafMatch(t[role+"_path"],p));}
    for(const ep of t.endpoints)ck("source_api_interfaces",ep+"_all_four_maps",typeof review.raw_public_types[ep]==="string"&&review.raw_public_types[ep].trim()===review.full_public_types[ep]&&review.raw_expanded_types[ep].trim()===review.full_expanded_types[ep]&&review.full_public_types[ep]===review.full_expanded_types[ep]&&review.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]);
  }
  ck("scope_and_resources","future_freeze_guard_explicit",eq(requirements(code,"scope","status"),["FROZEN"])&&scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
  ck("scope_and_resources","fixed_contract_counts",boundContract.new_module_count===2&&boundContract.new_endpoint_count===5&&boundContract.new_native_stages===6&&boundContract.old_module_count===123);
  ck("scope_and_resources","workflow_literal",B["research-serotine95-next-history.yml.txt"]===B["baseline/research-serotine95-next-history.yml.txt"]);
  ck("scope_and_resources","cache_cap_literal",reader.includes("MAX_METADATA_BYTES = 8 * 1024 * 1024")&&readerBefore.includes("MAX_METADATA_BYTES = 8 * 1024 * 1024"));
  ck("scope_and_resources","prior_control_status_not_runtime",j("prior_independent_control").reviewed_commit===I.baseline&&j("prior_independent_control").status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&j("prior_independent_control").native_acceptance===false);
  ck("scope_and_resources","closed_action_counters",Object.values(I.review_actions).every(v=>v===0));
  const groups={};for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
  return {schema:"p196-r134-native123-cache-status-retry-independent-checks-v1",reviewed_commit:I.core,source_binding_commit:I.bound,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,groups,checks,interfaces,dynamic_interfaces:dynamicInterfaces,whole_pairs:diffDetails,native_stage:stagePin,qualification:"Independent pure-JavaScript static source/metadata checks. No Python, Lean, native, original, archive, parser, opaque-body, workflow or ref action. Prior control omitted the measured reader-status edge; this suite checks the concrete actual edge and other declared interfaces. No runtime acceptance is inferred."};
};
