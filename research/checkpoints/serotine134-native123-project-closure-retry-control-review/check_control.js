
const reviewProjectClosure=function reviewProjectClosure(B,I,H){
 const hash0=H,hashes=new Map();H=x=>{if(!hashes.has(x))hashes.set(x,hash0(x));return hashes.get(x);};
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.git_blob_sha1});
 const J=n=>JSON.parse(B[n]),M=n=>JSON.parse(I.metadata[n].body),rel=p=>p.startsWith(I.prefix+"/")?p.slice(I.prefix.length+1):p;
 const F=n=>H(B[n]);
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const only=(o,keys)=>Object.fromEntries(keys.map(k=>[k,o[k]]));
 const all=(xs,p)=>xs.every(p);
 for(const[n,r]of Object.entries(I.references))ck("complete_input:"+n,eq(H(B[n]),pin(r)));
 for(const[n,r]of Object.entries(I.metadata))ck("complete_metadata:"+n,eq(H(r.body),pin(r)));
 const core=M("$core"),bound=M("$bound"),parent=M("$parent"),tree=M("$source_recursive");
 ck("actual_core_and_sole_retired_parent",core.sha===I.core&&core.tree.sha===I.source_tree&&eq(core.parents.map(x=>x.sha),[I.parent]));
 ck("actual_retired_parent_tree",parent.sha===I.parent&&parent.tree.sha==="24a6b0fb773d9d8fd22bf76fc9a6d72be44cf71a");
 ck("actual_bound_sole_source_parent",bound.sha===I.bound&&bound.tree.sha===I.bound_tree&&eq(bound.parents.map(x=>x.sha),[I.core]));
 ck("actual_complete_preparation_tree",tree.sha===I.source_subtree&&tree.truncated===false&&tree.tree.length===1425);
 const leaves=Object.fromEntries(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const pathTrees=[I.source_tree,"9fa8a672002b1da1f7f6755511f547422fa5cc2b","d292b95b0fc1466779f7fe3f3f2369282dfd66e8",I.source_subtree],pathNames=["research","checkpoints",I.prefix.split("/").at(-1),"origin-cache"];
 for(let i=0;i<4;i++){const t=M("$core_path/"+pathTrees[i]),entry=t.tree.find(x=>x.path===pathNames[i]),wanted=i<3?pathTrees[i+1]:"fbad48e071e32969ebf59323f44c1a129c825a81";ck("actual_source_tree_path:"+i,t.sha===pathTrees[i]&&entry?.type==="tree"&&entry.sha===wanted);}
 const d=J("project-closure-retry/REPAIR_DELTA.json"),normalization=J("project-closure-retry/PARENT_NORMALIZATION.json"),scope=J("scope.json"),contract=J("bound/CONTROL_REVIEW_CONTRACT.json"),coreContract=J("CONTROL_REVIEW_CONTRACT.json");
 ck("eight_complete_delta_pairs",d.pairs.length===8&&d.actual_inactive_parent===I.parent&&d.baseline_source===I.baseline);
 const declared=new Set(d.pairs.map(x=>I.prefix+"/"+x.file));declared.add(I.prefix+"/project-closure-retry/REPAIR_DELTA.json");declared.add(I.prefix+"/project-closure-retry/PARENT_NORMALIZATION.json");
 const coreDiff=M("$core_diff");
 ck("actual_core_exact_eight_changes_two_additions",coreDiff.files.length===10&&all(coreDiff.files,x=>declared.has(x.filename)&&x.status===(x.filename.includes("/project-closure-retry/")?"added":"modified")));
 const applyFrames=(value,frames,inverse,label)=>{
   const output=clone(value),fs=inverse?[...frames].reverse():frames;
   for(let i=0;i<fs.length;i++){
     const f=fs[i],p=f.path.slice(),last=p.pop();let o=output;
     for(const k of p){if(!own(o,k))throw Error("Missing JSON parent "+label);o=o[k];}
     const before=inverse?f.after:f.before,after=inverse?f.before:f.after,be=inverse?f.after_exists:f.before_exists,ae=inverse?f.before_exists:f.after_exists;
     ck(label+":frame:"+i,own(o,last)===be&&(!be||eq(o[last],before)));
     if(ae)o[last]=clone(after);else delete o[last];
   }return output;
 };
 for(const p of d.pairs){
   const old=B["parent/"+p.file],now=B[p.file];
   ck("delta_before_pin:"+p.file,eq(H(old),pin(p.before_pin)));
   ck("delta_after_pin:"+p.file,eq(H(now),pin(p.after_pin)));
   if(p.kind==="json-frames"){
     const f=applyFrames(JSON.parse(old),p.frames,false,"forward:"+p.file),r=applyFrames(JSON.parse(now),p.frames,true,"inverse:"+p.file);
     ck("complete_forward:"+p.file,eq(f,JSON.parse(now)));
     ck("complete_inverse:"+p.file,eq(r,JSON.parse(old)));
     ck("exact_serialization:"+p.file,JSON.stringify(f,null,2)+"\n"===now&&JSON.stringify(r,null,2)+"\n"===old);
   }else{
     let f=old,r=now;
     for(const [i,x]of p.frames.entries()){ck("unique_forward_frame:"+p.file+":"+i,f.split(x.before).length===2);f=f.replace(x.before,x.after);}
     for(const [i,x]of [...p.frames].reverse().entries()){ck("unique_inverse_frame:"+p.file+":"+i,r.split(x.after).length===2);r=r.replace(x.after,x.before);}
     ck("complete_forward:"+p.file,f===now);ck("complete_inverse:"+p.file,r===old);
   }
 }
 ck("exact_seven_project_scalar_fields",d.project_frames.length===7&&eq(d.project_frames,d.pairs.find(x=>x.file==="PROJECT_CLOSURE.json").frames)&&all(d.project_frames,x=>eq(x.path.slice(0,2),["old_modules",122])));
 ck("exact_five_actual_parent_scope_fields",normalization.actual_parent===I.parent&&normalization.scope_frames.length===5&&eq(normalization.scope_frames,d.pairs.find(x=>x.file==="scope.json").frames)&&eq(normalization.scope_frames.map(x=>x.path[0]),["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("current_scope_unarmed",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&all(["source_commit","activation_base","root_control_review","independent_control_review"],k=>scope[k]===null));
 ck("whole_actual_scope_only_normalization",eq(normalization.parent_scope_pin,F("parent/scope.json"))&&eq(normalization.prepared_scope_pin,F("scope.json")));
 const source=B["prepare_next_history_gate.py"],oldSource=B["parent/prepare_next_history_gate.py"];
 const blocks=text=>{const ms=[...text.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));};
 const currentBlocks=blocks(source),oldBlocks=blocks(oldSource);
 ck("all_28_callable_names_literal",Object.keys(currentBlocks).length===28&&eq(Object.keys(currentBlocks),Object.keys(oldBlocks)));
 for(const[n,v]of Object.entries(currentBlocks))ck("whole_callable_literal:"+n,v===oldBlocks[n]);
 const methods=text=>{const ms=[...text.matchAll(/^    def ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));};
 const cm=methods(currentBlocks.NativeGate),om=methods(oldBlocks.NativeGate);
 ck("all_seven_native_method_names_literal",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
 for(const[n,v]of Object.entries(cm))ck("whole_native_method_literal:"+n,v===om[n]);
 ck("strict_stage_exact_5290",eq(H(cm.stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"}));

const extractAssignment=function extractAssignment(text,name){const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(text);if(!m)throw Error("missing "+name);let i=m.index+m[0].length,start=i,ch=text[i];if(ch==="["||ch==="{"){let stack=[],quote=false,esc=false;for(;i<text.length;i++){const c=text[i];if(quote){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quote=false;}else if(c==='"')quote=true;else if(c==="["||c==="{")stack.push(c);else if(c==="]"||c==="}"){stack.pop();if(!stack.length)return JSON.parse(text.slice(start,i+1));}}throw Error("unterminated "+name);}if(ch==='"'){let j=i+1,esc=false;for(;j<text.length;j++){if(!esc&&text[j]==='"')return JSON.parse(text.slice(i,j+1));if(!esc&&text[j]==="\\")esc=true;else esc=false;} }return text.slice(start,text.indexOf("\n",start));};


 const header=n=>extractAssignment(source,n),oldHeader=n=>extractAssignment(oldSource,n);
 const expected={};for(const m of source.matchAll(/^EXPECTED_([A-Z0-9_]+)\s*=/gm)){const name="EXPECTED_"+m[1],v=header(name);expected[name]=Array.isArray(v)?v:v.split("+").flatMap(k=>{if(!Array.isArray(expected[k.trim()]))throw Error("Unsupported expected-module expression "+k);return expected[k.trim()];});}
 const inputPins=header("INPUT_PINS"),oldPins=oldHeader("INPUT_PINS"),controlFiles=header("CONTROL_FILES"),execFiles=header("EXECUTABLE_INPUT_FILES");
 ck("65_input_pins_64_literal",Object.keys(inputPins).length===65&&eq(Object.keys(inputPins),Object.keys(oldPins))&&Object.keys(inputPins).filter(k=>!eq(inputPins[k],oldPins[k])).join(",")==="PROJECT_CLOSURE.json");
 ck("controller_project_pin_actual",eq(inputPins["PROJECT_CLOSURE.json"],F("PROJECT_CLOSURE.json")));
 ck("68_current_role_pins",Object.keys(contract.roles).length===68&&eq(contract.roles,coreContract.roles));
 for(const[n,p]of Object.entries(contract.roles)){const k=rel(p.path),l=leaves[k];ck("actual_whole_role:"+n,eq(F(k),pin(p))&&l?.sha===p.git_blob&&l.size===p.bytes&&l.mode==="100644");}
 for(const[n,p]of Object.entries(inputPins)){const l=leaves[n];ck("actual_whole_input_pin:"+n,eq(F(n),pin(p))&&l?.sha===p.git_blob&&l.size===p.bytes);}
 ck("exact_complete_control_exec_counts",controlFiles.length===82&&execFiles.length===73&&new Set(controlFiles).size===82&&new Set(execFiles).size===73);
 for(const n of new Set([...controlFiles,...execFiles]))ck("actual_control_exec_text:"+n,typeof B[n]==="string"&&leaves[n]?.sha===F(n).git_blob&&leaves[n].size===F(n).bytes);
 ck("literal_flags_and_fixed_selected_modules",eq(header("FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&eq(expected.EXPECTED_MODULES,scope.targets.map(t=>t.module))&&eq(expected.EXPECTED_ENDPOINTS,scope.targets.flatMap(t=>t.endpoints)));
 const oldContract=J("parent/CONTROL_REVIEW_CONTRACT.json"),prior=J("prior_review");
 ck("previous_control_exact_source_identity",prior.reviewed_commit===I.baseline&&prior.status===contract.required_status&&prior.native_acceptance===false);
 ck("66_inherited_roles_literal_from_prior_current_contract",Object.entries(contract.roles).filter(([k,p])=>!eq(p,oldContract.roles[k])).map(([k])=>k).sort().join(",")==="controller,project_closure");
 for(const[k,p]of Object.entries(contract.roles))if(!["controller","project_closure"].includes(k))ck("prior_current_literal_role:"+k,eq(p,prior[k]));
 const project=J("PROJECT_CLOSURE.json"),oldProject=J("parent/PROJECT_CLOSURE.json"),union=J("PROVIDER_UNION123.json"),keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ck("fixed_full_scope_counts",scope.new_module_count===2&&scope.new_endpoint_count===5&&scope.new_native_stages===6&&scope.old_module_count===123&&scope.provider_union_count===123&&project.old_module_count===123&&project.new_module_count===2&&project.new_endpoint_count===5&&project.new_native_stages===6);
 ck("complete_project_provider_projection",eq(project.old_modules,union.providers.map(row=>only(row,keys))));
 ck("measured_old_projection_only_index122",eq(oldProject.old_modules.map((row,i)=>eq(row,only(union.providers[i],keys))?-1:i).filter(i=>i>=0),[122]));
 ck("all_122_previous_project_rows_literal",eq(project.old_modules.slice(0,122),oldProject.old_modules.slice(0,122)));
 for(const[i,row]of union.providers.entries())ck("project_seven_field_projection:"+i,eq(project.old_modules[i],only(row,keys)));
 ck("scope_complete_new_project_projection",eq(project.new_modules,scope.targets.map(t=>only(t,["module","imports","endpoints"]))));
 ck("project_order_123_imports_then_two_new",eq(project.project_order,[...union.order,...scope.targets.map(t=>t.module)])&&project.project_order.length===125&&new Set(project.project_order).size===125&&eq(expected.EXPECTED_OLD_MODULES,union.order));
 const seen=new Set();
 for(const node of [...project.old_modules,...project.new_modules]){const deps=node.imports.filter(x=>x.startsWith("P196."));ck("same_project_topology_and_edges:"+node.module,all(deps,x=>seen.has(x))&&eq(project.project_edges[node.module],deps));seen.add(node.module);}
 ck("no_unselected_dependency_or_old_native_reexecution",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0&&Object.keys(project.project_edges).length===125);
 ck("task16_import_only_not_selected",union.order.at(-1)==="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"&&!expected.EXPECTED_MODULES.includes(union.order.at(-1)));
 ck("deep_projection_assertion_retained",currentBlocks.preflight.includes('assert project["old_modules"]==[')&&currentBlocks.preflight.includes('"source","object","restoration","accepted_key","acceptance_kind"'));


 const manifest=J("GIT_ORIGIN_CACHE_MANIFEST.json"),cacheBinding=J("ORIGIN_CACHE_BINDING.json"),cacheBy=new Map(manifest.entries.map(x=>[x.original_commit+":"+x.original_path,x]));
 ck("467_unique_cache_addresses_97_origins_45_opaque",manifest.entries.length===467&&cacheBy.size===467&&Object.keys(manifest.original_api_commits).length===97&&manifest.entries.filter(x=>x.content_kind!=="utf8").length===45);
 ck("actual_cache_same_subtree_and_prefix",cacheBinding.snapshot_cache_tree==="fbad48e071e32969ebf59323f44c1a129c825a81"&&cacheBinding.cache_prefix===I.prefix+"/origin-cache"&&manifest.cache_prefix===cacheBinding.cache_prefix&&cacheBinding.address_count===467&&cacheBinding.original_api_commit_count===97&&cacheBinding.opaque_member_count===45);
 ck("cache_reader_exact_current_guard",B["git_origin_cache.py"].includes('self.binding["schema"] == "'+cacheBinding.schema+'"')&&B["git_origin_cache.py"].includes('self.binding["status"] == "'+cacheBinding.status+'"')&&cacheBinding.status==="ACTUAL_DATA_SNAPSHOT_BOUND"&&B["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 467, 97, 45"));
 ck("manifest_binding_exact_current_file_pin",eq(pin(cacheBinding.manifest_origin),F("GIT_ORIGIN_CACHE_MANIFEST.json")));
 for(const[eidx,e]of manifest.entries.entries()){
   const actual=leaves[rel(e.cache_path)],api=manifest.original_api_commits[e.original_commit],chain=e.original_path_chain;
   ck("actual_cache_leaf:"+eidx,actual?.sha===e.expected.git_blob_sha1&&actual.size===e.expected.bytes&&actual.mode===e.expected.mode&&actual.type===e.expected.type);
   ck("preserved_original_path_chain:"+eidx,api?.sha===e.original_commit&&api.tree.sha===e.original_root_tree&&chain.length>0&&chain[0].parent_tree_sha===e.original_root_tree&&chain.map(x=>x.path).join("/")===e.original_path&&all(chain,(x)=>/^[0-9a-f]{40}$/.test(x.sha))&&chain.every((x,i)=>i===0||x.parent_tree_sha===chain[i-1].sha)&&chain.at(-1).sha===e.expected.git_blob_sha1&&chain.at(-1).type==="blob"&&e.original_leaf.sha===e.expected.git_blob_sha1);
 }
 const actualProofs=J("bound/project-closure-retry/binding/ACTUAL_GIT_LEAVES.json");
 ck("192_current_bound_leaf_paths",actualProofs.commit===I.core&&actualProofs.tree===I.source_tree&&actualProofs.leaves.length===192&&actualProofs.opaque_bodies_read===0);
 for(const[i,p]of actualProofs.leaves.entries()){
   const a=leaves[rel(p.path)],hs=p.hops;
   ck("current_binding_leaf_chain:"+i,a?.sha===p.git_blob&&a.size===p.bytes&&hs[0].tree===I.source_tree&&hs.map(h=>h.entry.path).join("/")===p.path&&hs.every((h,j)=>j===0||h.tree===hs[j-1].entry.sha)&&hs.at(-1).entry.sha===p.git_blob);
 }
 for(const r of I.descriptors){
   const key="descriptor/"+r.commit,desc=J(key),ce=cacheBy.get(r.commit+":"+r.path);
   ck("full_descriptor_authority:"+r.commit,eq(F(key),pin(r))&&ce?.expected.git_blob_sha1===r.git_blob&&ce.expected.bytes===r.bytes&&ce.expected.sha256===r.sha256);
   const wanted=r.commit==="ab9d6a58828c190e293a13adaf4f1e0177b4bc03"?"p196-verified-original-module-receiving-v1":r.commit==="51b56aaf7aa1f3afdc5fdfa25fbbb704abc693d6"?"p196-verified-original-modules-receiving-v1":"p196-verified-original-modules-receiving-v2";
   ck("actual_descriptor_schema_status:"+r.commit,desc.schema===wanted&&desc.status==="VERIFIED");
 }
 const unionFiles={91:"PROVIDER_UNION.json",...Object.fromEntries([94,98,104,110,111,114,117,118,119,122,123].map(n=>[n,"PROVIDER_UNION"+n+".json"]))};
 const unions=Object.fromEntries(Object.entries(unionFiles).map(([n,f])=>[n,J(f)]));
 for(const[n,u]of Object.entries(unions))ck("provider_union_shape:"+n,u.provider_count===+n&&u.providers.length===+n&&u.order.length===+n&&new Set(u.order).size===+n&&eq(u.order,u.providers.map(x=>x.module))&&(u.source_object_files===undefined||u.source_object_files===2*n));
 for(const[a,b]of [[91,94],[94,98],[104,110],[110,111],[111,114],[114,117],[117,118],[118,119],[119,122],[122,123]])ck("literal_union_prefix:"+a+"_"+b,eq(unions[b].providers.slice(0,a),unions[a].providers));
 ck("104_preserves_94_prefix_and_all_98_rows",eq(unions[104].providers.slice(0,94),unions[94].providers)&&unions[98].providers.every(row=>eq(row,unions[104].providers.find(x=>x.module===row.module))));
 const plans=[
 ["EXTRA_PROVIDER_RESTORATION_PLAN.json",91,94,"p196-six-received-git3-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_EXISTING_GIT4_PLAN.json",94,98,"p196-five104-existing-git4-restoration-plan-v1","VERIFIED_EXISTING_GIT_MEMBERS"],
 ["EXTRA_RECEIVED_GIT6_PLAN.json",98,104,"p196-five104-received-git6-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_RECEIVED_HISTORY6_PLAN.json",104,110,"p196-next8-received-history6-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_RECEIVED_GIT1_PLAN.json",94,95,"p196-five-received-git1-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_EXISTING_HISTORY3_PLAN.json",111,114,"p196-next8-existing-history3-restoration-plan-v1","VERIFIED_EXISTING_TRANSPORT_BINDINGS"],
 ["EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",114,117,"p196-next7-received-native8-three-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",117,118,"p196-next6-received-width-eleven-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",118,119,"p196-next5-received-small-fourth-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",119,122,"p196-next2-received-native119-three-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"],
 ["EXTRA_RECEIVED_TASK16_PLAN.json",122,123,"p196-next2-received-task16-restoration-plan-v1","VERIFIED_RECEIVED_MEMBERS"]];
 for(const[name,a,b,schema,status]of plans){
   const p=J(name);
   ck("restoration_plan_counts_and_status:"+name,p.schema===schema&&p.status===status&&p.provider_count_before===a&&p.provider_count_after===b&&p.source_object_files_before===2*a&&p.source_object_files_after===2*b&&p.source_object_files_added===2*(b-a));
   ck("restoration_base_full_pin:"+name,eq(pin(p.base_union_pin),F(unionFiles[a])));
   if(p.complete_union_pin)ck("restoration_complete_full_pin:"+name,eq(pin(p.complete_union_pin),F(unionFiles[b])));
   if(p.validator_pin)ck("restoration_literal_validator_pin:"+name,eq(pin(p.validator_pin),F("validate_received_originals.py")));
   ck("restoration_no_new_original_or_proof_actions:"+name,p.original_endpoint_requests===0&&p.accepted_proof_replays===0&&p.native_processes===0&&p.canonical_keys_created===0&&(p.ref_mutations===undefined||p.ref_mutations===0)&&(p.trace_files_created??p.context_trace_files_created)===0);
   for(const g of p.groups||[]){
     const C=J(g.case_file),D=J("descriptor/"+g.descriptor_origin.commit);
     ck("group_case_exact_full_pin:"+g.case_id,eq(F(g.case_file),pin(g.case_pin))&&g.case_id===C.case_id&&eq(g.original,C.original)&&eq(g.original_partition,C.original_partition));
     ck("group_descriptor_complete_binding:"+g.case_id,eq(F("descriptor/"+g.descriptor_origin.commit),pin(g.descriptor_origin))&&D.schema==="p196-verified-original-modules-receiving-v2"&&D.status==="VERIFIED"&&D.case_id===C.case_id&&eq(D.carrier,g.carrier)&&eq(D.original,g.original)&&eq(D.original_partition,C.original_partition)&&D.selected_member_count===g.selected_member_count&&D.historical_context_provider_count===g.historical_context_provider_count);
     ck("group_selected_case_provider_interfaces:"+g.case_id,eq(g.module_order,C.providers.map(x=>x.module))&&eq(D.module_order,g.module_order)&&D.original_stage_receipts===3*g.module_order.length&&C.selected_member_count===g.selected_member_count);
     for(const [label,r]of Object.entries(g.carrier.members)){const e=cacheBy.get(r.commit+":"+r.path);ck("group_actual_carrier_member:"+g.case_id+":"+label,!!e&&e.expected.git_blob_sha1===r.git_blob&&e.expected.bytes===r.bytes&&e.expected.sha256===r.sha256);}
   }
 }
 const helperResults=[
 ["restore_received_git3.py","VERIFIED_RECEIVED_GIT3_DATA_ONLY"],
 ["restore_existing_git4.py","VERIFIED_EXISTING_GIT4_DATA_ONLY"],
 ["restore_received_git6.py","VERIFIED_RECEIVED_GIT6_DATA_ONLY"],
 ["restore_received_history6.py","VERIFIED_RECEIVED_HISTORY6_DATA_ONLY"],
 ["restore_received_git1.py","VERIFIED_RECEIVED_GIT1_DATA_ONLY"],
 ["restore_existing_history3.py","VERIFIED_EXISTING_HISTORY3_DATA_ONLY"],
 ["restore_received_native8_three.py","VERIFIED_RECEIVED_NATIVE8_THREE_DATA_ONLY"],
 ["restore_received_width_eleven.py","VERIFIED_RECEIVED_WIDTH_ELEVEN_DATA_ONLY"],
 ["restore_received_small_fourth.py","VERIFIED_RECEIVED_SMALL_FOURTH_DATA_ONLY"],
 ["restore_received_native119_three.py","VERIFIED_RECEIVED_NATIVE119_THREE_DATA_ONLY"],
 ["restore_received_task16.py","VERIFIED_RECEIVED_TASK16_DATA_ONLY"]];
 for(const[f,status]of helperResults)ck("actual_append_return_status_consumed:"+f,B[f].includes('"status": "'+status+'"')&&currentBlocks.prepare.includes('["status"]=="'+status+'"'));
 const tplan=J("EXTRA_RECEIVED_TASK16_PLAN.json"),tg=tplan.groups[0],tc=J(tg.case_file),td=J("descriptor/"+tg.descriptor_origin.commit),tp=tc.providers[0],trow=union.providers.at(-1),old122=unions[122];
 ck("task16_complete_current_received_projection",trow.source.received_commit===tg.carrier.commit&&trow.source.received_path===tg.carrier.members[tp.module+"/source"].path&&trow.source.received_git_blob===tg.carrier.members[tp.module+"/source"].git_blob&&trow.object.commit===tg.carrier.commit&&trow.object.path===tg.carrier.members[tp.module+"/object"].path&&trow.object.git_blob===tg.carrier.members[tp.module+"/object"].git_blob&&trow.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&trow.accepted_key===null);
 ck("task16_10_members_and_one_source_object_pair",tg.selected_member_count===10&&Object.keys(tg.carrier.members).length===10&&tc.providers.length===1&&td.original_stage_receipts===3&&tplan.source_object_files_added===2);
 ck("task16_original_partition_preserved",eq(tc.original_partition,{accepted:[tp.module],failed:[scope.targets[0].module],incomplete_unaccepted:[],unattempted:[scope.targets[1].module]})&&eq(tc.original_partition,td.original_partition));
 const oldObjectMap=Object.fromEntries(old122.providers.map(x=>[x.module,only(x.object,["bytes","sha256"])]));
 ck("task16_original_full122_context_exact",tc.original_old_module_count===122&&eq(tc.expected_old_objects,oldObjectMap)&&eq(td.expected_old_objects,oldObjectMap));
 for(const[dep,p]of Object.entries(tp.direct_dependency_pins)){const r=old122.providers.find(x=>x.module===dep);ck("task16_selected_direct_dependency:"+dep,!!r&&eq(p,{source:only(r.source,["bytes","sha256"]),object:only(r.object,["bytes","sha256"])}));}
 ck("task16_retained_source_object_pins_exact",eq(pin(tp.source),pin(tg.carrier.members[tp.module+"/source"]))&&eq(tp.object,only(trow.object,["bytes","sha256"]))&&eq(tp.accepted_record.object,tp.object)&&tp.source_authority.commit==="31142d47cb053264f0baf435107dcfe16ec932f3"&&tp.audit_authority.commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad");
 ck("task16_selected_caps_exact",eq(tplan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216})&&tplan.measured_largest_object_bytes===930080&&tplan.measured_selected_and_descriptor_bytes===1265370&&B["restore_received_task16.py"].includes("MAX_OBJECT_BYTES = 8388608")&&B["restore_received_task16.py"].includes("MAX_METADATA_BYTES = 1048576")&&B["restore_received_task16.py"].includes("MAX_TOTAL_BYTES = 16777216"));
 ck("task16_original_closed_latches_are_historical_input",tc.original_terminal_latch==="CLOSED_SPENT1"&&tc.saved_parser_latch==="CLOSED_SPENT1"&&tc.archive_latch.requests===0&&td.received_original_requests===1&&td.native_processes===0&&td.accepted_proof_processes===0);
 const canonicalPy=x=>JSON.stringify(norm(x),null,2)+"\n";
 for(const [i,stage]of tp.saved_stage_records.entries()){
   const receipt=tp.accepted_record.stage_receipts[i],member=tg.carrier.members[tp.module+"/"+stage.kind+"_receipt"],computed=H(canonicalPy(stage));
   ck("task16_original_receipt_projection:"+stage.kind,!own(stage,"name")&&stage.status==="PASS"&&receipt.status==="PASS"&&receipt.name==="01-"+stage.kind&&computed.sha256===receipt.sha256&&computed.bytes===member.bytes&&computed.git_blob===member.git_blob);
 }
 ck("task16_full_original_two_type_maps_preserved",tp.endpoints.length===2&&eq(tp.full_type.full_public_types,tp.full_type.full_expanded_types)&&eq(tp.full_type.raw_public_types,tp.full_type.raw_expanded_types)&&tp.accepted_record.explicit_imported_types===2);


 const allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),inventory=J("FULL_TYPE_INVENTORY.json");
 ck("current_source_adapter_controller_allowlist_schema_agree",allow.schema==="p196-next-two-source-review-schema-allowlist-v1"&&B["source_review_contract.py"].includes('schemas["schema"] == "'+allow.schema+'"')&&currentBlocks.preflight.includes('schemas["schema"]=="'+allow.schema+'"'));
 ck("exact_selected_standard_report_schema",eq(allow.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(allow.per_module),expected.EXPECTED_MODULES));
 ck("all_five_complete_types_inventory_count",inventory.new_module_count===2&&inventory.new_endpoint_count===5&&inventory.modules.length===2);
 const importLines=text=>[...text.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]);
 const printLines=text=>[...text.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 for(const[i,t]of scope.targets.entries()){
   const src=B["origin/"+i+"/source"],audit=B["origin/"+i+"/audit"],review=J("origin/"+i+"/review"),iv=inventory.modules[i];
   ck("selected_source_actual_local_origin:"+i,src===B[rel(t.source_path)]&&eq(H(src),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&I.references["origin/"+i+"/source"].commit===t.source_origin_commit&&I.references["origin/"+i+"/source"].path===t.source_origin_path);
   ck("selected_audit_actual_local_origin:"+i,audit===B[rel(t.audit_path)]&&eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&I.references["origin/"+i+"/audit"].commit===t.audit_origin_commit&&I.references["origin/"+i+"/audit"].path===t.audit_origin_path);
   ck("selected_genuine_actual_local_origin:"+i,B["origin/"+i+"/review"]===B[t.original_source_review.local_file]&&eq(F("origin/"+i+"/review"),pin(t.original_source_review))&&I.references["origin/"+i+"/review"].commit===t.original_source_review.commit);
   ck("selected_exact_genuine_status:"+i,review.schema===t.source_review_schema&&review.schema===allow.per_module[t.module]&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&review.checks_passed>0&&eq(review.blockers,[])&&review.reviewed_commit===t.review_snapshot_commit&&review.reviewed_commit===allow.reviewed_snapshot_commit_per_module[t.module]&&eq(review.endpoints,t.endpoints)&&review.module===t.module);
   ck("selected_snapshot_and_imported_count_representation:"+i,t.review_snapshot_commit===t.source_origin_commit&&eq(t.review_snapshot_files,{})&&t.source_review_representation==="standard-endpoint-maps-trimmed"&&allow.representation_per_module[t.module]===t.source_review_representation&&allow.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&Number.isInteger(review.explicit_imported_types)&&review.explicit_imported_types===t.endpoints.length);
   for(const role of ["source","audit"]){
     const entry=review[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],declared=aliases.filter(k=>own(review,k)).map(k=>review[k]);if(own(entry,"commit"))declared.push(entry.commit);
     ck("strict_every_origin_alias:"+i+":"+role,declared.length>0&&declared.every(x=>x===t[role+"_origin_commit"])&&entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"]);
     const gitAliases=["git_blob","git_blob_sha1"].filter(k=>own(entry,k)).map(k=>entry[k]);
     ck("strict_every_git_alias:"+i+":"+role,gitAliases.length>0&&gitAliases.every(x=>x===t[role+"_git_blob"]));
     const ce=cacheBy.get(t[role+"_origin_commit"]+":"+t[role+"_origin_path"]);
     ck("selected_origin_cache_identity:"+i+":"+role,ce?.expected.bytes===t[role+"_bytes"]&&ce.expected.sha256===t[role+"_sha256"]&&ce.expected.git_blob_sha1===t[role+"_git_blob"]);
   }
   const publicMs=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],exampleMs=[...audit.matchAll(/^example\b/gm)],rawP={},rawA={};
   ck("exact_public_and_imported_endpoint_counts:"+i,publicMs.length===t.endpoints.length&&exampleMs.length===t.endpoints.length&&eq(publicMs.map(m=>t.module+"."+m[1]),t.endpoints));
   for(const[j,m]of publicMs.entries())rawP[t.module+"."+m[1]]=src.slice(m.index+m[0].length,src.indexOf(":=",m.index+m[0].length));
   for(const[j,m]of exampleMs.entries())rawA[t.endpoints[j]]=audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length));
   const fullP=Object.fromEntries(Object.entries(rawP).map(([k,v])=>[k,v.trim()])),fullA=Object.fromEntries(Object.entries(rawA).map(([k,v])=>[k,v.trim()]));
   ck("full_current_imported_types_equal:"+i,eq(fullP,fullA)&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
   for(const[k,v]of Object.entries({raw_public_types:rawP,raw_expanded_types:rawA,full_public_types:fullP,full_expanded_types:fullA})){ck("all_complete_genuine_type_map:"+i+":"+k,eq(review[k],v));ck("all_complete_inventory_type_map:"+i+":"+k,eq(iv[k],v));}
   ck("whole_source_imports_and_namespace:"+i,eq(importLines(src),t.imports)&&src.includes("namespace "+t.module+"\n")&&eq(importLines(audit),[t.module]));
   ck("both_complete_print_command_lists:"+i,eq(printLines(src),t.endpoints)&&eq(printLines(audit),t.endpoints));
   for(const[j,e]of t.endpoints.entries()){
     const args=t.argument_order[e],count=t.explicit_argument_counts[e],block=audit.slice(exampleMs[j].index,j+1<exampleMs.length?exampleMs[j+1].index:audit.length),after=block.slice(block.indexOf(":= by")+5).split("#print")[0].trim();
     ck("complete_direct_imported_caller:"+e,after.replace(/\s+/g," ")==="exact "+e+" "+args.join(" ")&&args.length===count);
     ck("genuine_caller_map:"+e,(Array.isArray(review.argument_order[e])?review.argument_order[e]:review.argument_order[e].split(/\s+/)).join(" ")===args.join(" ")&&review.explicit_argument_counts[e]===count&&iv.explicit_argument_counts[e]===count&&eq(iv.argument_order[e],args));
   }
 }
 const ascii=s=>s.replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 ck("whole_target_descriptor_hash",H(ascii(JSON.stringify(norm(scope.targets)))).sha256===header("TARGET_DESCRIPTOR_SHA")&&contract.target_descriptor_sha256===header("TARGET_DESCRIPTOR_SHA"));
 ck("selected_sources_exclude_accepted_provider",scope.targets.every(t=>!union.order.includes(t.module)&&t.source_or_audit_edited===false)&&eq(scope.targets.map(t=>t.explicit_imported_types),[1,4]));
 for(const[k,v]of Object.entries(scope))if(k.endsWith("_binding_pending"))ck("restoration_binding_ready:"+k,v===false);
 ck("no_new_original_tool_or_trace_work",scope.receiver_original_requests_in_this_gate===0&&scope.canonical_verifier_invoked===false&&all(["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"],k=>scope[k]===0)&&eq(scope.pending123_dependencies,[]));
 ck("current_core_identity_pending_to_bound_exact",coreContract.reviewed_commit===null&&coreContract.source_identity_binding_pending===true&&contract.reviewed_commit===I.core&&contract.source_identity_binding_pending===false);
 const without=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
 ck("bound_contract_only_three_identity_fields",eq(without(contract,["reviewed_commit","source_identity_binding_pending","status"]),without(coreContract,["reviewed_commit","source_identity_binding_pending","status"])));
 const rd=J("READINESS.json"),brd=J("bound/READINESS.json"),identity=J("bound/project-closure-retry/binding/ACTUAL_SOURCE_BINDING.json");
 ck("bound_readiness_only_identity_and_blockers",eq(without(rd,["status","source_core","current_source_identity_bound","blocked_by"]),without(brd,["status","source_core","current_source_identity_bound","blocked_by"]))&&brd.source_core===I.core&&brd.current_source_identity_bound===true&&brd.activation_allowed===false&&brd.native_acceptance===false);
 ck("bound_actual_source_identity",identity.source_commit===I.core&&identity.source_tree===I.source_tree&&identity.source_parent===I.parent&&eq(identity.controller,F("prepare_next_history_gate.py"))&&eq(identity.project_closure,F("PROJECT_CLOSURE.json"))&&eq(identity.cache_adapter,F("git_origin_cache.py")));
 ck("bound_all_role_identity",eq(identity.roles,contract.roles)&&identity.actual_role_count===68&&identity.actual_input_count===65&&identity.old_inputs_literal===64&&identity.actual_leaf_count===192&&identity.project_received_projection_exact===true);
 ck("bound_current_scope_and_closed_actions",eq(identity.current_scope,{modules:2,endpoints:5,stages:6,retained:123,prospective:125})&&identity.activation_allowed===false&&identity.workflow_or_ref_actions===0&&identity.original_or_parser_invocations===0&&identity.source_audit_changed===false);
 const boundDiff=M("$bound_diff");
 ck("bound_exact_two_modifications_three_additions",boundDiff.files.length===5&&boundDiff.files.filter(x=>x.status==="modified").map(x=>rel(x.filename)).sort().join(",")==="CONTROL_REVIEW_CONTRACT.json,READINESS.json"&&boundDiff.files.filter(x=>x.status==="added").every(x=>x.filename.startsWith(I.prefix+"/project-closure-retry/binding/")));
 ck("strict_unchanged_resources_and_original_authority",currentBlocks.native_limits===oldBlocks.native_limits&&currentBlocks.child_limits===oldBlocks.child_limits&&currentBlocks.NativeGate===oldBlocks.NativeGate&&currentBlocks.restore_original_imports===oldBlocks.restore_original_imports&&currentBlocks.prepare===oldBlocks.prepare);
 ck("scope_requires_distinct_current_controls_at_activation",contract.controls_required.join(",")==="root,independent"&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===false&&contract.future_activation_base===null&&currentBlocks.preflight.includes("assert len(reviewers)==len(set(reviewers))==2"));
 ck("historical_omitted_projection_qualification_retained",d.prior_suite_gap.includes("did not compare")&&B["CHECKPOINT.md"].includes("omitted this deep project-to-union equality")&&d.assertion_weakened===false);
 return {schema:"p196-r134-native123-project-closure-current-checks-v1",source_commit:I.core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,original_body_reads:0,opaque_body_reads:0,python_or_lean_executions:0,accepted_proof_replays:0};
};
