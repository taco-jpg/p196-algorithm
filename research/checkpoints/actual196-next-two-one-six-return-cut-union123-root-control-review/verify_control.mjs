function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



function checkNative123Text(b,H){
 const out=[];const C=(name,pass)=>{out.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),T=k=>{if(typeof b[k]!=="string")throw Error("Missing whole input "+k);return b[k];},J=k=>JSON.parse(T(k));
 const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const before=T("baseline:prepare_next_history_gate.py"),after=T("current:prepare_next_history_gate.py"),delta=J("current:CONTROL_DELTA.json"),ledger=J("current:FUNCTION_BINDINGS.json");
 function applyText(start,frames,forward){
  let text=start;for(const f of forward?frames:[...frames].reverse()){const a=forward?f.before:f.after,z=forward?f.after:f.before;if(text.split(a).length-1!==f.count)throw Error("Exact frame occurrence "+(f.id||f.file));text=text.split(a).join(z);}return text;
 }
 C("controller_before_actual_pin",pin(before,delta.controller_before));
 C("controller_current_actual_pin",pin(after,delta.controller_after));
 C("exact_47_controller_frames",delta.controller_frames.length===47);
 for(const f of delta.controller_frames)C("controller_frame_pins_"+f.id,pin(f.before,f.before_pin)&&pin(f.after,f.after_pin));
 C("whole_controller_forward",applyText(before,delta.controller_frames,true)===after);
 C("whole_controller_inverse",applyText(after,delta.controller_frames,false)===before);
 C("exact_three_adapted_helpers",delta.helper_frames.length===3);
 for(const f of delta.helper_frames){C("whole_helper_forward_"+f.file,applyText(T("baseline:"+f.file),f.substitutions,true)===T("current:"+f.file));C("whole_helper_inverse_"+f.file,applyText(T("current:"+f.file),f.substitutions,false)===T("baseline:"+f.file));}
 const rest=delta.new_restorer;
 C("installer_baseline_pin",pin(T("baseline:restore_received_width_eleven.py"),rest.baseline_origin));
 C("installer_current_pin",pin(T("current:restore_received_task16.py"),rest.after));
 C("exact_eleven_installer_frames",rest.frames.length===11);
 C("whole_installer_forward",applyText(T("baseline:restore_received_width_eleven.py"),rest.frames,true)===T("current:restore_received_task16.py"));
 C("whole_installer_inverse",applyText(T("current:restore_received_task16.py"),rest.frames,false)===T("baseline:restore_received_width_eleven.py"));
 function blocks(s,re,end){const ms=[...s.matchAll(re)];return new Map(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:end??s.length)]));}
 const oldBlocks=blocks(before,/^(?:def|class) (\w+)/gm),newBlocks=blocks(after,/^(?:def|class) (\w+)/gm);
 C("same_28_whole_top_level_blocks",oldBlocks.size===28&&eq([...oldBlocks.keys()],[...newBlocks.keys()]));
 for(const name of ledger.literal_top_level_blocks)C("literal_whole_block_"+name,oldBlocks.get(name)===newBlocks.get(name));
 C("five_changed_blocks_only",eq([...oldBlocks].filter(([n,s])=>newBlocks.get(n)!==s).map(([n])=>n),ledger.changed_top_level_blocks));
 const oldClass=oldBlocks.get("NativeGate"),newClass=newBlocks.get("NativeGate");
 const om=blocks(oldClass,/^    def (\w+)/gm),nm=blocks(newClass,/^    def (\w+)/gm);
 C("same_seven_native_methods",om.size===7&&eq([...om.keys()],[...nm.keys()]));
 for(const name of ledger.literal_native_methods)C("literal_native_method_"+name,om.get(name)===nm.get(name));
 C("only_init_execute_methods_changed",eq([...om].filter(([n,s])=>nm.get(n)!==s).map(([n])=>n),["__init__","execute"]));
 C("stage5290_literal_pin",pin(nm.get("stage"),ledger.native_stage)&&ledger.native_stage.bytes===5290&&ledger.native_stage.sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 const scope=J("current:scope.json"),targets=J("current:RUNTIME_TARGETS.json"),contract=J("bound:CONTROL_REVIEW_CONTRACT.json"),baseContract=J("current:CONTROL_REVIEW_CONTRACT.json"),full=J("current:FULL_TYPE_INVENTORY.json");
 C("literal_scope_target_descriptor",eq(scope.targets,targets));
 C("two_current_modules_five_endpoints",targets.length===2&&targets.reduce((n,t)=>n+t.endpoints.length,0)===5&&scope.new_module_count===2&&scope.new_endpoint_count===5);
 C("six_stages_123_retained_125_prospective",scope.new_native_stages===6&&scope.old_module_count===123&&scope.provider_union_count===123&&scope.portable_provider_ready_count===123);
 C("Task16_import_only",!targets.some(t=>t.module.endsWith(".OneSixHighThirdIncomingBound"))&&after.includes('EXPECTED_OLD_MODULES=EXPECTED_UNION122_MODULES+EXPECTED_TASK16_MODULES'));
 C("two_current_source_authorities",eq(targets.map(t=>t.source_origin_commit),["eb30f5992743926c18bac411658fece69b598a22","b9a9537ecfa5052f1d74a450d69d2725ab5a6cc7"]));
 C("two_current_genuine_authorities",eq(targets.map(t=>t.original_source_review.commit),["7857e6e9b465a4ce0d12a9cc070343dc2784c7b6","e799ec49315c7403f21909e4495bf26b571f133d"]));
 C("exact_original_audit_authorities",eq(targets.map(t=>t.audit_origin_commit),["a8b4023437003c7663f88c71febb2cac6802cf90","e655c30867c3139a776cac8c593e91aa14cd0bb2"]));
 for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"])C("scope_zero_"+k,scope[k]===0);
 C("source_not_armed",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 C("identity_bound_exact_core",contract.reviewed_commit==="b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012"&&contract.source_identity_binding_pending===false);
 const restored=JSON.parse(JSON.stringify(contract));restored.reviewed_commit=baseContract.reviewed_commit;restored.source_identity_binding_pending=baseContract.source_identity_binding_pending;
 C("bound_contract_exact_two_field_delta",eq(restored,baseContract));
 C("five_scope_freeze_fields",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("two_distinct_controls_required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===false);
 const im=after.match(/^INPUT_PINS=(\{[\s\S]*?^\})\n/m);if(!im)throw Error("Complete INPUT_PINS");
 const pins=JSON.parse(im[1]);C("65_literal_runtime_inputs",Object.keys(pins).length===65);
 const oldPins=JSON.parse(before.match(/^INPUT_PINS=(\{[\s\S]*?^\})\n/m)[1]);
 const changedPins=Object.keys(pins).filter(n=>!eq(pins[n],oldPins[n]));
 C("exact_eleven_changed_or_added_runtime_pin_names",eq(changedPins,["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py","PROVIDER_UNION123.json","restore_received_task16.py","EXTRA_RECEIVED_TASK16_PLAN.json","received-task16-groups/run-52229843513/CASE.json"]));
 C("all61_old_pinned_runtime_inputs_retained",Object.keys(oldPins).length===61&&Object.keys(oldPins).every(n=>Object.hasOwn(pins,n)));
 C("54_historical_runtime_input_pins_literal",Object.keys(pins).filter(n=>eq(pins[n],oldPins[n])).length===54);
 for(const[n,p]of Object.entries(pins))C("runtime_input_"+n,pin(T("current:"+n),p));
 C("68_current_control_roles",Object.keys(contract.roles).length===68);
 for(const[role,p]of Object.entries(contract.roles)){const n=p.path.slice(delta.current_prefix.length+1);C("current_role_body_"+role,pin(T("current:"+n),p));}
 C("five_complete_type_inventories",full.new_module_count===2&&full.new_endpoint_count===5&&full.modules.length===2);
 for(let i=0;i<targets.length;i++){
  const target=targets[i],src=T("target:"+i+":source"),audit=T("target:"+i+":audit"),inv=full.modules[i],review=J("current:"+target.original_source_review.local_file);
  C("source_copy_"+i,pin(src,{bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob}));
  C("original_audit_copy_"+i,pin(audit,{bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob}));
  C("current_genuine_copy_"+i,pin(T("current:"+target.original_source_review.local_file),target.original_source_review));
  C("source_review_status_"+i,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0);
  C("source_review_exact_origin_"+i,review.source_origin_commit===target.source_origin_commit&&review.source_origin_path===target.source_origin_path);
  C("source_no_unsafe_or_unavailable_tactic_"+i,!/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b/.test(src));
  C("source_imports_"+i,eq(src.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),target.imports));
  const examples=[...audit.matchAll(/^example([\s\S]*?):= by/gm)];
  C("complete_example_count_"+i,examples.length===target.endpoints.length&&target.explicit_imported_types===examples.length);
  C("exact_module_endpoint_map_"+i,inv.module===target.module&&eq(inv.endpoints,target.endpoints));
  for(let j=0;j<target.endpoints.length;j++){
   const ep=target.endpoints[j],short=ep.split(".").pop(),at=src.indexOf("theorem "+short)+"theorem ".length+short.length,raw=src.slice(at,src.indexOf(":=",at));
   C("raw_public_type_"+ep,raw===inv.raw_public_types[ep]&&raw.trim()===inv.full_public_types[ep]);
   C("raw_imported_type_"+ep,examples[j][1]===inv.raw_expanded_types[ep]&&examples[j][1].trim()===inv.full_expanded_types[ep]);
   C("complete_genuine_type_maps_"+ep,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"].every(k=>eq(review[k][ep],inv[k][ep])));
   const proofEnd=j+1<examples.length?examples[j+1].index:audit.indexOf("#print axioms",examples[j].index); const proof=audit.slice(examples[j].index+examples[j][0].length,proofEnd).trim().replace(/\s+/g," ");
   C("explicit_ordered_audit_call_"+ep,proof==="exact "+ep+" "+inv.argument_order[ep].join(" ")&&target.explicit_argument_counts[ep]===inv.argument_order[ep].length);
  }
 }
 const union122=J("current:PROVIDER_UNION122.json"),union123=J("current:PROVIDER_UNION123.json"),plan=J("current:EXTRA_RECEIVED_TASK16_PLAN.json"),descriptor=J("accepted_task16_descriptor");
 C("literal122_provider_prefix",union122.providers.length===122&&eq(union123.providers.slice(0,122),union122.providers)&&eq(union123.order.slice(0,122),union122.order));
 C("single_Task16_append",union123.providers.length===123&&union123.order.length===123&&union123.order[122]==="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"&&union123.source_object_files===246);
 C("exact_plan_and_union_pins",pin(T("current:PROVIDER_UNION122.json"),plan.base_union_pin)&&pin(T("current:PROVIDER_UNION123.json"),plan.complete_union_pin));
 C("actual_received_Task16_descriptor",pin(T("accepted_task16_descriptor"),plan.groups[0].descriptor_origin)&&plan.groups[0].descriptor_origin.commit==="15a2e06ee2693fdb05645fb832bcae074634392d");
 C("actual_received_Task16_carrier",eq(plan.groups[0].carrier,descriptor.carrier)&&descriptor.carrier.commit==="7ddecea8297cd58332a5198425ffdcc306495e4d");
 C("only_Task16_original_acceptance",eq(descriptor.original_partition.accepted,plan.module_order)&&descriptor.module_order.length===1&&descriptor.original_partition.failed.length===1&&descriptor.original_partition.unattempted.length===1);
 C("original122_context_preserved",descriptor.historical_context_provider_count===122&&descriptor.dependency_context_sha256==="d7c5197359656b0651b9d6b8e2f23b66aebef4b38d8140edc7bdc8d2ed462958");
 C("ten_original_members_three_receipts",descriptor.selected_member_count===10&&descriptor.original_stage_receipts===3&&Object.keys(descriptor.carrier.members).length===10);
 const row=union123.providers[122],accepted=descriptor.providers[row.module];
 C("retained_Task16_source_object",row.source.bytes===accepted.source.bytes&&row.source.sha256===accepted.source.sha256&&row.object.bytes===930080&&row.object.sha256==="ca323f857060ca2c6bdf558eb12b9854e36acc3cdeb5194aba9ad5a10a751e34");
 C("retained_Task16_standalone_authority",row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.restoration==="received_task16"&&eq(row.imports,accepted.imports));
 const installer=T("current:restore_received_task16.py");
 C("installer_original_receipt_context_validator_literal",installer.includes('output = validator.validate_original_members(case, members)')&&installer.includes('provider["direct_dependency_pins"][dep][role]')&&installer.includes('descriptor["expected_old_objects"] == case["expected_old_objects"]'));
 C("installer_no_process_network_ref_primitive",!/(?:subprocess|urllib|requests|socket)\./.test(installer)&&!/\bos\.system\s*\(/.test(installer));
 C("installer_immutable_exact_writes",installer.includes('with path.open("xb")')&&installer.includes('path.chmod(0o444)')&&installer.includes('No base122 row substitution'));
 const stage=nm.get("stage");
 C("unchanged_native_failure_and_integrity_stage",stage.includes("require_integrity")&&stage.includes("PASS")&&stage.includes("returncode"));
 return {schema:"p196-native123-root-text-control-checks-v1",checks_passed:out.length,checks_failed:0,checks:out,native_acceptance:false,compiler_executions:0,original_requests:0};
}
function checkNative123Metadata(b,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},T=k=>{if(typeof b[k]!=="string")throw Error("Missing "+k);return b[k];},J=k=>JSON.parse(T(k)),cp=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y)),exact=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 function applyJson(original,frames,orders,forward){
  let root=cp(original);
  for(const f of forward?frames:[...frames].reverse()){
   const side=forward?"before":"after",next=forward?"after":"before",path=f.path;
   if(path.length===0){if(!eq(root,f[side]))throw Error("Root frame precondition");root=cp(f[next]);continue;}
   let parent=root;for(const k of path.slice(0,-1)){if(parent===null||typeof parent!=="object"||!Object.hasOwn(parent,k))throw Error("Missing parent "+path.join("."));parent=parent[k];}
   const key=path[path.length-1],exists=Object.hasOwn(parent,key);
   if(exists!==f[side+"_exists"]||(exists&&!eq(parent[key],f[side])))throw Error("JSON frame precondition "+path.join("."));
   if(f[next+"_exists"])parent[key]=cp(f[next]);else delete parent[key];
  }
  for(const order of [...orders].sort((a,z)=>z.path.length-a.path.length)){
   let parent=null,key=null,node=root;for(const p of order.path){parent=node;key=p;node=node[p];}
   const keys=order[forward?"after":"before"];
   if(node===null||typeof node!=="object"||Array.isArray(node)||!eq(Object.keys(node).sort(),[...keys].sort()))throw Error("JSON key order domain");
   const ordered=Object.fromEntries(keys.map(k=>[k,node[k]]));if(parent===null)root=ordered;else parent[key]=ordered;
  }return root;
 }
 const delta=J("current:METADATA_DELTA.json");
 C("17_metadata_pairs",delta.pairs.length===17);
 C("507_declared_metadata_frames",delta.pairs.reduce((n,p)=>n+p.frames.length,0)===507);
 for(const p of delta.pairs){
  const old=T("baseline:"+p.file),now=T("current:"+p.file);
  C("metadata_complete_before_pin_"+p.file,pin(old,p.before));
  C("metadata_complete_after_pin_"+p.file,pin(now,p.after));
  const forward=applyJson(JSON.parse(old),p.frames,p.key_orders,true),inverse=applyJson(JSON.parse(now),p.frames,p.key_orders,false);
  C("metadata_whole_forward_"+p.file,JSON.stringify(forward,null,2)+"\n"===now);
  C("metadata_whole_inverse_"+p.file,JSON.stringify(inverse,null,2)+"\n"===old);
 }
 const cd=delta.cache_delta,oldCache=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),cache=J("current:GIT_ORIGIN_CACHE_MANIFEST.json");
 C("cache_complete_original_pin",pin(T("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),cd.before));
 C("cache_complete_current_pin",pin(T("current:GIT_ORIGIN_CACHE_MANIFEST.json"),cd.after));
 C("cache_452_old_15_new",oldCache.entries.length===452&&cache.entries.length===467&&cd.old_entry_count===452&&cd.added_entries.length===15);
 C("cache_91_old_6_new_origins",Object.keys(oldCache.original_api_commits).length===91&&Object.keys(cd.added_original_commits).length===6&&Object.keys(cache.original_api_commits).length===97);
 const moved=oldCache.entries.map(e=>({...cp(e),cache_path:e.cache_path.replace(cd.baseline_prefix,cd.current_prefix)}));
 C("old_cache_records_literal_except_prefix",exact(cache.entries.slice(0,452),moved));
 C("exact_15_append_records",exact(cache.entries.slice(452),cd.added_entries));
 C("old_original_api_records_literal",Object.entries(oldCache.original_api_commits).every(([k,v])=>exact(cache.original_api_commits[k],v)));
 let f=applyJson(oldCache,cd.header_frames,cd.header_key_orders,true);f.entries=[...moved,...cp(cd.added_entries)];f.original_api_commits={...oldCache.original_api_commits,...cd.added_original_commits};
 C("complete_cache_forward_reconstruction",JSON.stringify(f,null,2)+"\n"===T("current:GIT_ORIGIN_CACHE_MANIFEST.json"));
 let inverse=cp(cache);inverse.entries=cp(oldCache.entries);inverse.original_api_commits=cp(oldCache.original_api_commits);inverse=applyJson(inverse,cd.header_frames,cd.header_key_orders,false);
 C("complete_cache_inverse_reconstruction",JSON.stringify(inverse,null,2)+"\n"===T("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"));
 C("cache_45_opaque_metadata_only",cache.entries.filter(e=>e.content_kind!=="utf8").length===45&&cache.scope.opaque_binary_entries===45&&cache.scope.unread_binary_entries===45);
 const addresses=cache.entries.map(e=>e.original_commit+":"+e.original_path);
 C("cache_unique_467_addresses",new Set(addresses).size===467);
 C("cache_only_new_opaque_is_Task16_object",cd.added_entries.filter(e=>e.content_kind!=="utf8").length===1&&cd.added_entries.find(e=>e.content_kind!=="utf8").expected.git_blob_sha1==="424a63784a664245a10300233996d64f68796b42");
 const u122=J("current:PROVIDER_UNION122.json"),u123=J("current:PROVIDER_UNION123.json");
 C("new_union_base_pin",pin(T("current:PROVIDER_UNION122.json"),delta.new_union123.base_pin));
 C("new_union_complete_pin",pin(T("current:PROVIDER_UNION123.json"),delta.new_union123.complete_pin));
 C("new_union_exact_append",exact(u123.providers[122],delta.new_union123.appended_row));
 const project=J("current:PROJECT_CLOSURE.json"),targets=J("current:RUNTIME_TARGETS.json"),scope=J("current:scope.json");
 C("project125_members_order",project.project_order.length===125&&new Set(project.project_order).size===125);
 C("project_retained123_prefix",exact(project.project_order.slice(0,123),u123.order));
 C("project_target_suffix",exact(project.project_order.slice(123),targets.map(t=>t.module)));
 C("project_fixed_counts",project.old_module_count===123&&project.new_module_count===2&&project.new_endpoint_count===5&&project.new_native_stages===6);
 C("project_edge_domain_exact",eq(Object.keys(project.project_edges).sort(),[...project.project_order].sort()));
 C("project_target_direct_imports",targets.every(t=>exact(project.project_edges[t.module],t.imports)));
 C("project_standard_import_domain",exact(project.standard_modules,["Std"]));
 C("project_retained_direct_imports",u123.providers.every(t=>exact(project.project_edges[t.module],t.imports.filter(dep=>!project.standard_modules.includes(dep)))));
 C("project_no_old_native_execution",project.native_reexecution_of_old===0&&project.unselected_dependencies.length===0);
 const metadata=J("actual_git_bindings");
 C("actual_core_identity",metadata.core.sha===J("bound:ACTUAL_SOURCE_BINDING.json").source_core&&metadata.core.tree.sha===J("bound:ACTUAL_SOURCE_BINDING.json").source_tree);
 C("83_actual_paths",metadata.paths.length===83);
 const actual=new Map(metadata.paths.map(x=>[x.path,x]));
 C("complete_paths_without_depth_cap",metadata.paths.every(x=>x.complete_path===true&&x.chain.length===x.path.split("/").length&&x.chain[x.chain.length-1].entry.sha===x.leaf.sha));
 C("actual_paths_include_depth14",Math.max(...metadata.paths.map(x=>x.chain.length))===14);
 C("actual_complete_tree_edges",metadata.paths.every(x=>x.chain[0].tree===metadata.core.tree.sha&&x.chain.every((edge,i)=>edge.entry.path===x.path.split("/")[i]&&(i===0||x.chain[i-1].entry.type==="tree"&&x.chain[i-1].entry.sha===edge.tree))));
 for(const entry of cd.added_entries){const row=actual.get(entry.cache_path);C("actual_cache_leaf_"+entry.original_commit+":"+entry.original_path,row&&row.leaf.sha===entry.expected.git_blob_sha1&&row.leaf.size===entry.expected.bytes&&row.leaf.mode==="100644"&&row.leaf.type==="blob");}
 const contract=J("bound:CONTROL_REVIEW_CONTRACT.json");
 for(const[role,p]of Object.entries(contract.roles)){const leaf=actual.get(p.path)?.leaf;C("actual_control_role_"+role,leaf&&leaf.sha===p.git_blob&&leaf.size===p.bytes&&leaf.type==="blob"&&leaf.mode==="100644");}
 const descriptors=J("accepted_task16_descriptor"),plan=J("current:EXTRA_RECEIVED_TASK16_PLAN.json");
 C("Task16_case_original_whole_copy",pin(T("current:received-task16-groups/run-52229843513/CASE.json"),plan.groups[0].case_pin));
 const case16=J("current:received-task16-groups/run-52229843513/CASE.json");
 C("Task16_case_authority_exact",exact(case16.original,descriptors.original)&&exact(case16.original_partition,descriptors.original_partition)&&case16.dependency_context_sha256===descriptors.dependency_context_sha256);
 C("Task16_source_and_receipts_original_origins",Object.values(descriptors.carrier.members).every(origin=>cd.added_entries.some(e=>e.original_commit===origin.commit&&e.original_path===origin.path&&e.expected.git_blob_sha1===origin.git_blob&&e.expected.bytes===origin.bytes)));
 C("zero_original_acquisition",scope.receiver_original_requests_in_this_gate===0&&metadata.original_requests===0&&metadata.opaque_body_reads===0);
 return {schema:"p196-native123-root-metadata-control-checks-v1",checks_passed:checks.length,checks_failed:0,checks,native_acceptance:false,original_requests:0};
}
function checkNative123Protocol(b,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},J=k=>JSON.parse(b[k]),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const controller=b["current:prepare_next_history_gate.py"],adapter=b["current:source_review_contract.py"],schemas=J("current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),targets=J("current:RUNTIME_TARGETS.json"),scope=J("current:scope.json"),contract=J("bound:CONTROL_REVIEW_CONTRACT.json"),correction=J("current:RUNTIME_SCHEMA_CORRECTION.json");
 const as=adapter.match(/schemas\["schema"\]\s*==\s*"([^"]+)"/),cs=controller.match(/assert schemas\["schema"\]\s*==\s*"([^"]+)"/);
 C("adapter_controller_allowlist_schema_same",as&&cs&&as[1]===cs[1]&&cs[1]===schemas.schema&&schemas.schema==="p196-next-two-source-review-schema-allowlist-v1");
 C("schema_allowlist_exact_standard",eq(schemas.allowed,["p196-independent-source-api-review-v1"]));
 C("allowlist_module_domain",eq(Object.keys(schemas.per_module),targets.map(t=>t.module)));
 for(let i=0;i<targets.length;i++){
  const t=targets[i],r=J("current:"+t.original_source_review.local_file),eps=t.endpoints;
  C("adapter_schema_"+i,r.schema===t.source_review_schema&&r.schema===schemas.per_module[t.module]);
  C("adapter_representation_"+i,t.source_review_representation==="standard-endpoint-maps-trimmed"&&schemas.representation_per_module[t.module]===t.source_review_representation);
  C("adapter_review_snapshot_"+i,r.reviewed_commit===t.review_snapshot_commit&&r.reviewed_commit===schemas.reviewed_snapshot_commit_per_module[t.module]);
  C("adapter_genuine_status_"+i,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&eq(r.blockers,[]));
  C("adapter_exact_endpoint_domain_"+i,r.module===t.module&&eq(r.endpoints,eps)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){
   const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=aliases.filter(k=>Object.hasOwn(r,k)).map(k=>r[k]);
   if(Object.hasOwn(r[role],"commit"))values.push(r[role].commit);
   C("adapter_exact_origin_aliases_"+i+"_"+role,values.length>0&&values.every(v=>v===t[role+"_origin_commit"]));
   C("adapter_exact_path_bytes_hash_"+i+"_"+role,r[role].path===t[role+"_origin_path"]&&r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(r[role],k)).map(k=>r[role][k]);
   C("adapter_exact_git_aliases_"+i+"_"+role,blobs.length>0&&blobs.every(v=>v===t[role+"_git_blob"]));
  }
  C("adapter_imported_type_representation_"+i,schemas.explicit_imported_types_representation_per_module[t.module]==="exact-count"&&Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===eps.length);
  for(const key of ["full_type_count","full_endpoint_count"])if(Object.hasOwn(r,key))C("adapter_declared_count_"+i+"_"+key,Number.isInteger(r[key])&&r[key]===eps.length);
  C("adapter_argument_counts_"+i,eps.every(ep=>r.explicit_argument_counts[ep]===t.explicit_argument_counts[ep]));
  C("adapter_argument_orders_"+i,eps.every(ep=>eq(typeof r.argument_order[ep]==="string"?r.argument_order[ep].split(/\s+/):r.argument_order[ep],t.argument_order[ep])));
 }
 C("canonical_complete_target_descriptor_hash",H(JSON.stringify(canon(targets))).sha256===contract.target_descriptor_sha256);
 const descriptorMatch=controller.match(/^TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"$/m);
 C("controller_literal_target_descriptor",descriptorMatch&&descriptorMatch[1]===contract.target_descriptor_sha256);
 const expectedModules=JSON.parse(controller.match(/^EXPECTED_MODULES=(\[[\s\S]*?^\])\n/m)[1]);
 const expectedEndpoints=JSON.parse(controller.match(/^EXPECTED_ENDPOINTS=(\[[\s\S]*?^\])\n/m)[1]);
 C("controller_scope_modules_exact",eq(expectedModules,targets.map(t=>t.module)));
 C("controller_scope_endpoints_exact",eq(expectedEndpoints,targets.flatMap(t=>t.endpoints)));
 C("corrected_helper_is_exact_documented_delta",eq(H(adapter),correction.after_helper)&&correction.schema_frame.before==="p196-next-three-source-review-schema-allowlist-v1"&&correction.schema_frame.after===schemas.schema);
 C("corrected_controller_is_exact_documented_delta",eq(H(controller),correction.after_controller)&&correction.all28_controller_bodies_literal_from_superseded_core===true&&correction.native_stage_unchanged===true);
 C("original_failed_schema_source_not_approved",correction.superseded_core==="ece455e5cf719638f652861ed742f6c121456856"&&correction.original_requests===0&&correction.native_processes===0&&correction.ref_mutations===0);
 const workflow=b["current:research-serotine95-next-history.yml.txt"];
 C("workflow_current_two_target_labels",workflow.includes("Verify two return-cut modules against 123 restored accepted providers")&&workflow.includes("Check two reviewed modules, five endpoints and 123 accepted providers")&&workflow.includes("Restore exact122 and the received Task16 provider"));
 C("workflow_owned_branch_and_read_only_permissions",workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&workflow.includes("  contents: read\n  actions: read\n"));
 C("workflow_one_thread_bounded_execution",workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes("timeout-minutes: 40")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
 C("workflow_failures_preserved",workflow.includes("if: always()")&&workflow.includes("prepare_next_history_gate.py collect")&&workflow.includes("include-hidden-files: true")&&workflow.includes("if-no-files-found: error"));
 C("source_and_controls_exact_fetch_set",controller.includes('commits={scope["source_commit"],scope["activation_base"]}')&&controller.includes('commits.update(pin["commit"] for _,pin in control_reviews)'));
 C("five_field_activation_scope_only",eq(contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&scope.source_commit===null);
 return{schema:"p196-native123-root-protocol-checks-v1",checks_passed:checks.length,checks_failed:0,checks,native_acceptance:false,original_requests:0,compiler_executions:0};
}
function checkNative123ControlReport(report,contract){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 C("current_report_schema",report.schema===contract.required_report_schema);
 C("current_report_status",report.status===contract.required_status);
 C("actual_reviewed_source",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])C("fixed_contract_"+k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))C("required_literal_"+k,eq(report[k],v));
 for(const k of contract.required_positive_fields)C("required_positive_"+k,Number.isInteger(report[k])&&report[k]>0);
 for(const k of contract.required_nonempty_fields)C("required_nonempty_"+k,typeof report[k]==="string"&&report[k].trim().length>0);
 C("reviewer_excludes_runtime_author",typeof report.reviewer==="string"&&!report.reviewer.includes("/root/native117_retry")&&!report.reviewer.startsWith("Native117"));
 for(const[role,pin]of Object.entries(contract.roles))C("full_role_binding_"+role,eq(report[role],pin));
 if(Object.hasOwn(report,"native_acceptance"))C("no_native_acceptance_claim",report.native_acceptance===false);
 return{schema:"p196-native123-report-contract-checks-v1",checks_passed:checks.length,checks_failed:0,checks};
}
const REFERENCES = [
  {
    "key": "current:prepare_next_history_gate.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/prepare_next_history_gate.py",
    "bytes": 190574,
    "sha256": "61ad72a44a013fe907a30e34c8317a1858abe8d8d56f24200b4d541ea3c70ba0",
    "git_blob": "66db3e30f826c2455ed57e884c53e8f95914ded3"
  },
  {
    "key": "current:CONTROL_DELTA.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CONTROL_DELTA.json",
    "bytes": 104552,
    "sha256": "3d46fba8b5754768afaf550d9b1e6bad12725cdd317761f9fce60bd965d9a308",
    "git_blob": "852f8a225e90b288ad641438bb89df7724d7808f"
  },
  {
    "key": "current:CONTROL_REVIEW_CONTRACT.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CONTROL_REVIEW_CONTRACT.json",
    "bytes": 29049,
    "sha256": "78886203f4f803f7fd461d489cd6eef002a6376d1717fbe3557c5ac27b51f67d",
    "git_blob": "80611e8f7ee47decf9a648270fa2cfb38a56b6d2"
  },
  {
    "key": "current:BASELINE_RUNTIME_BINDING.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/BASELINE_RUNTIME_BINDING.json",
    "bytes": 1255,
    "sha256": "5f1c758dfa46e4111ba59a92c8bce03c4c78a52a2c3269e076834b84ce1f3194",
    "git_blob": "f19fb7df48b23861f8578a4a3e2f3359457f6f75"
  },
  {
    "key": "current:scope.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/scope.json",
    "bytes": 17050,
    "sha256": "b2931e5591fd445781f67b775a26a781cc7694851766b3428b1fed616ee38500",
    "git_blob": "f220a3d2e60659c64534462aad71e633daa318ec"
  },
  {
    "key": "current:INHERITANCE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/INHERITANCE.json",
    "bytes": 2556,
    "sha256": "221f58d6516976e0e663cff5de4fadfc486a8d306e9b50f0a209affdf7d225b9",
    "git_blob": "45241dbe4963c4025bc7ef9ac7dc25698e858e3a"
  },
  {
    "key": "current:RUNTIME_TARGETS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RUNTIME_TARGETS.json",
    "bytes": 9651,
    "sha256": "b1230b067c211b67e1f93cc75d8162955eeef1690143876cd70bc42c2b885a4a",
    "git_blob": "cc8c034d777c425d24db394cd64b4e7289b63389"
  },
  {
    "key": "current:FUNCTION_BINDINGS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/FUNCTION_BINDINGS.json",
    "bytes": 3453,
    "sha256": "a101364902f3ae81be8075e24d3a4cb823b1b40605e562e19a2f21f1ab8403cc",
    "git_blob": "39d794c2a9770196ab4695f12f41b9bb2b576de5"
  },
  {
    "key": "current:METADATA_DELTA.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/METADATA_DELTA.json",
    "bytes": 856731,
    "sha256": "14202f200acb7461d97a650941855c0c37300512dad32f60a8bd80a14c5a2fdc",
    "git_blob": "f261ced211c1f74190ff8f1429252268f259388f"
  },
  {
    "key": "current:EXTRA_RECEIVED_TASK16_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_TASK16_PLAN.json",
    "bytes": 10558,
    "sha256": "a96e646f935b2d7b4977f9e84692576070e6479484ad8360a34ae75a2f638df0",
    "git_blob": "b59911f1a459fda7bd2e1cfeaa2ce5d14c859683"
  },
  {
    "key": "current:restore_received_task16.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_task16.py",
    "bytes": 17791,
    "sha256": "6a92ccbb7e4df278e78e41dba6074654ce055777590f217a63012d1ffa19a097",
    "git_blob": "da48f9021c167bf8e0c136d5593904f5facb14aa"
  },
  {
    "key": "current:source_review_contract.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/source_review_contract.py",
    "bytes": 8695,
    "sha256": "6231679284362cca2e43aae5152489c010ec746d0035e45e4efbfa2273f19ba8",
    "git_blob": "c6cd3c6c9b6c0463b203852406a124812e7d953c"
  },
  {
    "key": "current:git_origin_cache.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/git_origin_cache.py",
    "bytes": 12763,
    "sha256": "2a8afdf662ad4a9c32408e9589fc86d56d7de7908bf2b0b1a8e1e27debc58f6f",
    "git_blob": "b5bbc58afd19cdad7da9ec40a3d62e163161ecbd"
  },
  {
    "key": "current:FULL_TYPE_INVENTORY.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/FULL_TYPE_INVENTORY.json",
    "bytes": 13867,
    "sha256": "b0f1b2d212c5e90d4d60fe91f6581a97a8a22a6fd03040c2543767a4dc4a2aed",
    "git_blob": "4d080972972accfab5a4bc395aeb75252418c290"
  },
  {
    "key": "current:READINESS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/READINESS.json",
    "bytes": 1434,
    "sha256": "b0601a02aa2ded33d7f61780d763100270ae2c9574ffc3879fc874cf9f281f9e",
    "git_blob": "df0712c756aeb925e11eda7f604f1f516003a614"
  },
  {
    "key": "current:TASK33_CURRENT_AUTHORITY.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/TASK33_CURRENT_AUTHORITY.json",
    "bytes": 1704,
    "sha256": "8af1697ff62fec5d54759e9fa02b930b7646cfc65c1eb056a8452b36d20af6cf",
    "git_blob": "c2dab46f5cc36d22516ced3c723bb983aa6c9514"
  },
  {
    "key": "current:RESTORATION_DELTA.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RESTORATION_DELTA.json",
    "bytes": 9245,
    "sha256": "781e76c1583c6f72a7ec2fddde92b3a18de6cea11f51c05d9a2d56aada606541",
    "git_blob": "50ef6e4b2ffaaff49be2c315e03db8acd67627ed"
  },
  {
    "key": "current:SOURCE_REVIEW_BINDINGS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/SOURCE_REVIEW_BINDINGS.json",
    "bytes": 2286,
    "sha256": "3e1a5da6c9dd3f9192aeb89d7314315da3ca4aa65cdbc61a1e6cb35bbf961d09",
    "git_blob": "68dd51bf7ce65a908b4689a351d76a66b644e5ad"
  },
  {
    "key": "current:SOURCE_AUTHORSHIP.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/SOURCE_AUTHORSHIP.json",
    "bytes": 1867,
    "sha256": "549e8aa12bc22d39b83c91053d106081ef7bf2b0cacf4c199241820a14c731ac",
    "git_blob": "44b2083ef55cafc15a447c8041bdeba49e3255f3"
  },
  {
    "key": "current:research-serotine95-next-history.yml.txt",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/research-serotine95-next-history.yml.txt",
    "bytes": 4897,
    "sha256": "2989107ca98e4e015123da160195d1fc51df49fb1e51786b46289d0ea69255d6",
    "git_blob": "b44269b9d109d8add69e5d54e0114c40bbe2a415"
  },
  {
    "key": "current:original_provider.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/original_provider.py",
    "bytes": 21943,
    "sha256": "ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59",
    "git_blob": "e969a2dce43251a5076fdee82d5aaaca212e3c95"
  },
  {
    "key": "current:PROJECT_CLOSURE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROJECT_CLOSURE.json",
    "bytes": 182766,
    "sha256": "8edd7a304759040540eabdb46840e9e6a4c5a8fb377f422b723aeaf229c9a72b",
    "git_blob": "7a2cff6ff8db2ddbf8071cbc7967244faf0fd86d"
  },
  {
    "key": "current:INTAKE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/INTAKE.json",
    "bytes": 3362,
    "sha256": "463032d8a26d702c4ac92bca18aee29cd24004237f7baa6b5006713afd4a4924",
    "git_blob": "31d652a462b43c22acae14f94651c06764c2b41b"
  },
  {
    "key": "current:ORIGINAL_GIT_BINDINGS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/ORIGINAL_GIT_BINDINGS.json",
    "bytes": 62519,
    "sha256": "ea6ff6280645930542796ea416620560aaecc27d6448c05063f9af44c338020f",
    "git_blob": "c96bb23defdaf820361109ce422b1bdf7a1d6e1d"
  },
  {
    "key": "current:ADDITIONAL_ORIGINAL_IMPORTS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/ADDITIONAL_ORIGINAL_IMPORTS.json",
    "bytes": 171597,
    "sha256": "fed8f277ba6480606a69d2d099a43bbb9920e56a5309c26675964a2dcc722894",
    "git_blob": "d7c18efd961601ddb3c1c66e481610a585bfdd2f"
  },
  {
    "key": "current:restore_original_members.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_original_members.py",
    "bytes": 18153,
    "sha256": "fecfeb4b872f691e90181868a3435f86413b2c3f6d3e1d06c9c51394c2ef0447",
    "git_blob": "7c1d984749a0e8a8f4a90b4087f4fe0ecc0d0014"
  },
  {
    "key": "current:restore_union91.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_union91.py",
    "bytes": 32078,
    "sha256": "09893f626f2756356d8c6633caf5a15c4311d4fd3095b4b1d5ab3fe8bf92886e",
    "git_blob": "4f4e55c8127a0da0dd345c0ba1d31ad72b202ae7"
  },
  {
    "key": "current:PROVIDER_UNION.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION.json",
    "bytes": 204502,
    "sha256": "2cc78f2adc4dcc0b31007d5df1606e42dfd8447526df55212ab4b0f6f7a80f07",
    "git_blob": "a8117e566a2c19a91e301e6bfae9581b5eab44cd"
  },
  {
    "key": "current:CARRIER85_MANIFEST.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CARRIER85_MANIFEST.json",
    "bytes": 4679,
    "sha256": "0fe2ea64ff2462a80db52cb4bef02f49de0734d7ad51c476cf3399499df352ba",
    "git_blob": "1f72a4ffb1095b03ff77fdda9a6cd2e6f259c10c"
  },
  {
    "key": "current:CARRIER85_INVENTORY.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CARRIER85_INVENTORY.json",
    "bytes": 111032,
    "sha256": "bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a",
    "git_blob": "3f02e3eb0118670b5197d325f79217d3fb2d56c2"
  },
  {
    "key": "current:CARRIER85_NATIVE_ACCEPTANCES.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CARRIER85_NATIVE_ACCEPTANCES.json",
    "bytes": 8906,
    "sha256": "61be7355610beef7e8a76e1675d3ac2331068251017d69d69eecee46fb4e69d9",
    "git_blob": "37fef8141fab5e1de06e66f3f40f29c6085fd966"
  },
  {
    "key": "current:RECEIVING_BINDING.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RECEIVING_BINDING.json",
    "bytes": 1499,
    "sha256": "2cc1f98e49f8ffeb4de08c39c40aac541d1a81470db002e8208f5540c30f3666",
    "git_blob": "bbd59f55cc1a43209dca94aea7fd8742a52f2774"
  },
  {
    "key": "current:RECEIVED_1912.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RECEIVED_1912.json",
    "bytes": 9084,
    "sha256": "67f86f3857004c8e2920686e701e5900414af43bc2b9026c7cb9aca5aeb903ba",
    "git_blob": "815d6311a13405585c34812db66d25e14e903829"
  },
  {
    "key": "current:RECEIVER_EXPECTED_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RECEIVER_EXPECTED_PLAN.json",
    "bytes": 5709,
    "sha256": "0280380228a4cbb32be6c9cafff3a5d69add2f4d1894e2edcf728f2e92a37736",
    "git_blob": "ff96fc3db20ae308b5e80994d0a1683ffa3a5be6"
  },
  {
    "key": "current:NATIVE_1912_EXPECTED.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/NATIVE_1912_EXPECTED.json",
    "bytes": 8101,
    "sha256": "e275301bb1032053cbf2a545727bff4832fa44aead36c239a6b34e5d5bd58662",
    "git_blob": "5a37da3dda9ec48c46c6fc4f6eac1a36f9f71560"
  },
  {
    "key": "current:ORIGIN_CACHE_BINDING.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/ORIGIN_CACHE_BINDING.json",
    "bytes": 4901,
    "sha256": "073f20309d43308314d2ff5ff938e049869db672e9ccb03ff37d9d6e1b21caa4",
    "git_blob": "1ff1a625ceddb8588748991d33bdad24dd40392b"
  },
  {
    "key": "current:GIT_ORIGIN_CACHE_MANIFEST.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",
    "bytes": 2303275,
    "sha256": "1c4970df7a131b1989e20154528a4733de7f3edff5c8a9c9c995223fc37206ef",
    "git_blob": "6d13731b894e72477de2619575ae73006677be14"
  },
  {
    "key": "current:PROVIDER_UNION123.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION123.json",
    "bytes": 570208,
    "sha256": "8b1d568793d69a07aaa52600bb540c6fc00a58cdd60adad3a5665a1014933d9c",
    "git_blob": "e13be4ad48ff5f9081e10ad6edc775acfd667dac"
  },
  {
    "key": "current:PROVIDER_UNION94.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION94.json",
    "bytes": 226600,
    "sha256": "7e6ca7362437e6718d1106fdc547ebeda6d051ad2ff6673adc0782c9822ce20a",
    "git_blob": "436d77e95426d2a2dc7300fddd8aa4696c518e19"
  },
  {
    "key": "current:PROVIDER_UNION98.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION98.json",
    "bytes": 266470,
    "sha256": "485b084d7d379beaa41641275e96ff3e963d2cc6ab972c8a66116e656ab8d877",
    "git_blob": "1f4df4cbfd4c25805c7d4d3ba20f4a0d151fd46e"
  },
  {
    "key": "current:restore_existing_git4.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_existing_git4.py",
    "bytes": 15007,
    "sha256": "088c4c40d559a68c494a6d5876782b1e535ed6db754b75b64e60008d90ec3a21",
    "git_blob": "8e5f5f7af95405d7c11179b14199c854edf9d634"
  },
  {
    "key": "current:EXTRA_EXISTING_GIT4_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_EXISTING_GIT4_PLAN.json",
    "bytes": 218356,
    "sha256": "8b607e980c74d44a0a344a4e686bbd07c04a34c3be8bb7e85765529bc2818c55",
    "git_blob": "6e785bec87120c50bc093337ef70b7413ef26c9a"
  },
  {
    "key": "current:restore_received_git6.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_git6.py",
    "bytes": 18720,
    "sha256": "77f1724060ffc27bf471eb15fc81c3b192364aafbac7bd3b0a0b971cb2265975",
    "git_blob": "b77eef68e89f847c044a71f4146c7d6e4278eee2"
  },
  {
    "key": "current:EXTRA_RECEIVED_GIT6_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_GIT6_PLAN.json",
    "bytes": 42224,
    "sha256": "5e0382486ec1628886132b33c7ed48204c39307c4f5f23eb52feda7a28768b4c",
    "git_blob": "333da11d2fb456316d6247b5d5937f5b26093061"
  },
  {
    "key": "current:validate_received_originals.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/validate_received_originals.py",
    "bytes": 14690,
    "sha256": "782317c559491a5fa97397cc79f037e96d630809b496661c2a4e5eef309a8eeb",
    "git_blob": "a8167954ca8451bdab4cc1f75341918e0f822349"
  },
  {
    "key": "current:received-groups/run-51978201218/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-groups/run-51978201218/CASE.json",
    "bytes": 125857,
    "sha256": "51c705ed5b5b3d791c34aeb725b80ba9010cfbcd0f463383663c67570a19e1d2",
    "git_blob": "d23541d8a190931b97c8ea6ed3467d280c610e92"
  },
  {
    "key": "current:received-groups/run-51965385590/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-groups/run-51965385590/CASE.json",
    "bytes": 70774,
    "sha256": "3c1f518da8798ba7c54c94bd79b8af395862737519379304673e6c6fa0b11f19",
    "git_blob": "aa4e284de9ef84c56a5cd565a995b7d0f5c00b25"
  },
  {
    "key": "current:received-groups/run-52119975011/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-groups/run-52119975011/CASE.json",
    "bytes": 76112,
    "sha256": "58cee3d8219597aa9949d4da41be9e51af05af545b7ed06b678f7b32eae30b23",
    "git_blob": "727a4cd1cc9ae31502458b4f5e9474a419b85dbf"
  },
  {
    "key": "current:restore_received_git3.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_git3.py",
    "bytes": 21418,
    "sha256": "f006b5add2212de518a040db3f8ab8312290ef3b673793ce2f1df3246053d249",
    "git_blob": "6759ec74e280a893f5d664f3d53a1145e0c5e936"
  },
  {
    "key": "current:EXTRA_PROVIDER_RESTORATION_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_PROVIDER_RESTORATION_PLAN.json",
    "bytes": 46874,
    "sha256": "83dd4e50b4f0235e36ff666c15b9c35b9d17007bc56090693285dbe93098cc5e",
    "git_blob": "603f683b59a1f26d7b8c0d062e52a00399c3fec5"
  },
  {
    "key": "current:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
    "bytes": 1145,
    "sha256": "56bc8fd1bc9a93136efe8575aab80c0e82f1b584de136ba63d2b854d6bb53030",
    "git_blob": "b9713342626a0d797112a4db182839e57df7c2d0"
  },
  {
    "key": "current:PROVIDER_UNION104.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION104.json",
    "bytes": 302455,
    "sha256": "a5eac0052e34bf725a07e10565cdc26a08071db1a23132f9b496a85f0074165b",
    "git_blob": "434855e46eef25b7b77528727b3dcee9b0b3f0de"
  },
  {
    "key": "current:restore_received_history6.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_history6.py",
    "bytes": 18768,
    "sha256": "e357404cb1bcef01772ebeeb6635845dc01cb52b5f263d4bf1ed983dac6a2aaf",
    "git_blob": "8e0df3c9789fe660ba3c708a4b6502112f2cd89d"
  },
  {
    "key": "current:EXTRA_RECEIVED_HISTORY6_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_HISTORY6_PLAN.json",
    "bytes": 38606,
    "sha256": "83856b722f79fc6910e7a506be68c3b9ce671902366159dff7c5fd4b12b24fa2",
    "git_blob": "74bff29daa6e95af8d018ca481344621d2380a28"
  },
  {
    "key": "current:PROVIDER_UNION110.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION110.json",
    "bytes": 436199,
    "sha256": "7861c9bb2f1c58bd35899ddcbdf53b8dcd6723b395119fa03173d0414493ac68",
    "git_blob": "aa605d3c8b9487224eb465eecb7da3400fe251dc"
  },
  {
    "key": "current:received-history-groups/run-52155028193/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-history-groups/run-52155028193/CASE.json",
    "bytes": 231327,
    "sha256": "d78e19aba577eb4c4bc39de8425c0e1231d4289633198f75b10501006937a05d",
    "git_blob": "0b708b519a18d764005ee31698089e7399504c2e"
  },
  {
    "key": "current:received-history-groups/run-52148455639/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-history-groups/run-52148455639/CASE.json",
    "bytes": 63308,
    "sha256": "9c8db706d8ed7504dc1f4929f99a5375be7ba6f137d08d17ed357e1b367e8aec",
    "git_blob": "df0cd829f22221960191bacde22a44a7a314e8cd"
  },
  {
    "key": "current:restore_received_git1.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_git1.py",
    "bytes": 15686,
    "sha256": "a7be9c1649ccb8fc343bf6009a0c4c175d4179e543b33b5bfe8ab288fe05c6c2",
    "git_blob": "0d548f8e03c7f19a6c8cb412c6b607704d6ed255"
  },
  {
    "key": "current:EXTRA_RECEIVED_GIT1_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_GIT1_PLAN.json",
    "bytes": 10934,
    "sha256": "007d1106d90697545745dc0aa5602fb62c22a064598928742bcb27589193b315",
    "git_blob": "a257aad5f42eb903b62d658e4ce9330960ea49d3"
  },
  {
    "key": "current:RECEIVED174_ORIGINAL_CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RECEIVED174_ORIGINAL_CASE.json",
    "bytes": 54985,
    "sha256": "a23952ee3b4c7002c626fabbb8d33ff493f08770c41d95a31a1907bde044f81c",
    "git_blob": "381e1091ad18abea73d9aa6ee9e66e451c52bb8e"
  },
  {
    "key": "current:PROVIDER_UNION111.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION111.json",
    "bytes": 443865,
    "sha256": "35e9cb74c0f8f435657bee6c0dbb5aba95a9f6d8e3759c75e18f1efd00ff797f",
    "git_blob": "e2d6d791af9a353d38e9217c7f46c9074cf10310"
  },
  {
    "key": "current:restore_existing_history3.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_existing_history3.py",
    "bytes": 30227,
    "sha256": "32bcc5bc362357e708aa5b8751b20183dc6f3c2130a9f227fbec0839d4011795",
    "git_blob": "986712e45da33b76e25aaf3f4720092445888ec7"
  },
  {
    "key": "current:EXTRA_EXISTING_HISTORY3_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_EXISTING_HISTORY3_PLAN.json",
    "bytes": 125378,
    "sha256": "f62c5bfa3e22f9c417ed47d5618b0c0cf3e726ac31b9304f621a05ea74c5a5ea",
    "git_blob": "3907b3b8ce941eb107d64c3fd075d2761e52f432"
  },
  {
    "key": "current:PROVIDER_UNION114.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION114.json",
    "bytes": 481771,
    "sha256": "7d4dd90f5578ff1900b85a9ffe94152f3a9908dcd4505100184e998e54666ff5",
    "git_blob": "8fd66fd2cce35274e765ee555a8cb4a54621da47"
  },
  {
    "key": "current:restore_received_native8_three.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_native8_three.py",
    "bytes": 18160,
    "sha256": "c02956708290af9c215c6efe4cb8cc8dc02738d936c8cc8023b994c1fc5024a0",
    "git_blob": "dfb3128485447fa1f7e59c4c87d9262a3d39e83a"
  },
  {
    "key": "current:EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",
    "bytes": 20785,
    "sha256": "770ff7b97266557c06d9c63d2325b6d951d6fbddceb00a5a4cb18bc7bc703310",
    "git_blob": "a64bb5994e6a8027f633c9541bb12bfd695ff18a"
  },
  {
    "key": "current:received-native8-groups/run-52170111601/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-native8-groups/run-52170111601/CASE.json",
    "bytes": 356988,
    "sha256": "b85e6f121afddb692a4a28b6a9b086290a2fced9e78df59ff10a046b0cb632b7",
    "git_blob": "d030cea174841d849c69fe2366d9240a0b47266c"
  },
  {
    "key": "current:PROVIDER_UNION117.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION117.json",
    "bytes": 511593,
    "sha256": "a6cdd6915e09a2da6900e38c89b0c573b9728c4ad0a61f4eb33bc9aef099259a",
    "git_blob": "33401b843290fa37d25f99cf72d23d7134eb9c30"
  },
  {
    "key": "current:restore_received_width_eleven.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_width_eleven.py",
    "bytes": 17882,
    "sha256": "24df4d4e3e0e3d4bca3eaede2829af903f467b47ba0ea6a8213a660c9658dbfb",
    "git_blob": "03d18bcc2faef81cd00d1c2e99b55cb685925267"
  },
  {
    "key": "current:EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",
    "bytes": 10944,
    "sha256": "efe4c8c961ff42f957bbbe63aeddc4b9c2b9c69c5647843688d86453b8a4e8dd",
    "git_blob": "509ea583a20b2b350e0f03ecf4cf41dd905ed2a5"
  },
  {
    "key": "current:received-width-eleven-groups/run-52189351223/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-width-eleven-groups/run-52189351223/CASE.json",
    "bytes": 91732,
    "sha256": "9b754b573248b4e447759a8dac16459aa2b2b24bbd5774054ac71c9995455f53",
    "git_blob": "8f5175a9c9f812d664e1b81e1bf0a149314ca74e"
  },
  {
    "key": "current:PROVIDER_UNION118.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION118.json",
    "bytes": 520979,
    "sha256": "39553cbb0abf300e91994186206aadc0695f4334eb01889d3937da603da32c4f",
    "git_blob": "ae81b087520f6b345b75c1ffad7a8ba6cb0d4a29"
  },
  {
    "key": "current:restore_received_small_fourth.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_small_fourth.py",
    "bytes": 17793,
    "sha256": "d1cf289bb949fe10a88b134163dde79cf22f53c70a7412eda517a549c07702cf",
    "git_blob": "21cbc6e90f47b4631c268a3c6470b00c868a9020"
  },
  {
    "key": "current:EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",
    "bytes": 11106,
    "sha256": "c3de39889bb542e2740cf941e1357d9ce0c0bdee4c487c962c1b363e52129f77",
    "git_blob": "2a444b247934347a0a302c0c1a57a5f3d40902a4"
  },
  {
    "key": "current:received-small-fourth-groups/run-52201256345/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-small-fourth-groups/run-52201256345/CASE.json",
    "bytes": 179203,
    "sha256": "672e630d75009c3d03549893e7872ae7ac4c65c8785f361a282c95797ed3b250",
    "git_blob": "323ffba0dc05289c27e0accc13fdc78cd24ba7ff"
  },
  {
    "key": "current:PROVIDER_UNION119.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION119.json",
    "bytes": 530941,
    "sha256": "46841d172cb7c641bfb5a6d26e90f63becfa80345ac3c9f8ed29b1eb916a11ab",
    "git_blob": "e41434112918e469dc97df05da6f7a4c64633d8b"
  },
  {
    "key": "current:restore_received_native119_three.py",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/restore_received_native119_three.py",
    "bytes": 18126,
    "sha256": "464690d9f88a00ab249a2cd33e345aeb7d16c79fa66c862eecb1ecfc4697c912",
    "git_blob": "d2ec68dfaf41f29d58d89d70d71cc7ebaffb0094"
  },
  {
    "key": "current:EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",
    "bytes": 20304,
    "sha256": "db59ab1fe53e1a611713c9c437951faf5165168ed9a685c1917c814b95f12463",
    "git_blob": "91cde15e69cf288aa9879771d55da58cf78f47de"
  },
  {
    "key": "current:received-native119-groups/run-52209428152/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-native119-groups/run-52209428152/CASE.json",
    "bytes": 187655,
    "sha256": "99f12b020715be85d292c288835119126cb3a07289c30b04999d511623b75d79",
    "git_blob": "ed1ff34130b7c9facf209fbdca2dcecba9103066"
  },
  {
    "key": "current:PROVIDER_UNION122.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/PROVIDER_UNION122.json",
    "bytes": 560516,
    "sha256": "9f033b569f092b38c15a4b7b1501a7e1205db605b30a24d164ddfc57a17a4346",
    "git_blob": "11fe84572c2a4d7b18b9f7c6b4cb53b45110a0cb"
  },
  {
    "key": "current:received-task16-groups/run-52229843513/CASE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/received-task16-groups/run-52229843513/CASE.json",
    "bytes": 71517,
    "sha256": "a45f231465a761ac2ae910b58a4a0d2090daeb6eb4c6092b3fd611bb21b3068e",
    "git_blob": "c75ff8a61f52166392c3a5366590786635ee98a1"
  },
  {
    "key": "current:source-reviews/OneSixFourteenEightIncoming/COMBINED_REVIEW.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/source-reviews/OneSixFourteenEightIncoming/COMBINED_REVIEW.json",
    "bytes": 18557,
    "sha256": "8658838542888a5e28e4ba2c416816b8e19ce262ab69f8d979fc450ab92a656d",
    "git_blob": "852917c3bd579672baf3777472353248873d463a"
  },
  {
    "key": "current:source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json",
    "bytes": 33245,
    "sha256": "a0684be25d47144fbf6ef305fd79a20fe633fff54346974446d79bf92d40344c",
    "git_blob": "35b1e756667c25d35f70846a395d7265f0e922b3"
  },
  {
    "key": "current:DATA_READINESS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/DATA_READINESS.json",
    "bytes": 1704,
    "sha256": "1ce2e15bd7ac52e5983f0402f5b6b389476ccfd0352b862daf41a98e0b6a35f3",
    "git_blob": "0e8b2259791fa3bd6b376d427606688f9f3f3657"
  },
  {
    "key": "current:SOURCE_INTAKE_STATE.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/SOURCE_INTAKE_STATE.json",
    "bytes": 1519,
    "sha256": "8c3a0d8f6c6e50df403c2de6f7ba93ce42a3d118de0e3fffedb00a6a6113a654",
    "git_blob": "a0c9776529cc727abd1aeab86b9a8ede4f767031"
  },
  {
    "key": "baseline:prepare_next_history_gate.py",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/prepare_next_history_gate.py",
    "bytes": 182034,
    "sha256": "5ddf3d720cac5d778f08ec1bfed2b8a130e5ddc8fdb92616478faebbf2923d39",
    "git_blob": "09c600aa1da3515ca10b6fd263bb0e75ed73f90a"
  },
  {
    "key": "baseline:git_origin_cache.py",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/git_origin_cache.py",
    "bytes": 12765,
    "sha256": "ee3454436f49ccdc6d609fb48147b7c397ce6864a9b15da9abca18aa1854dac1",
    "git_blob": "a20a7553686fecbcbb217bd01a21d78855ba7930"
  },
  {
    "key": "baseline:source_review_contract.py",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/source_review_contract.py",
    "bytes": 8699,
    "sha256": "e3fbd8b4f08c3a5eeff18d688ce1e4790390849d4bfac4a61cd6e8f5592c64e7",
    "git_blob": "1e5c6bc6eb11506da1bf0d1476e52899c8396ae6"
  },
  {
    "key": "baseline:research-serotine95-next-history.yml.txt",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/research-serotine95-next-history.yml.txt",
    "bytes": 4949,
    "sha256": "4ff426ec414bf552e68818f6b54b4cd254cd2523e11885851ce94d8bcbac92bb",
    "git_blob": "528f3ad82f078491d99f0db3abd40f8ed3c78b18"
  },
  {
    "key": "baseline:restore_received_width_eleven.py",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/restore_received_width_eleven.py",
    "bytes": 17882,
    "sha256": "24df4d4e3e0e3d4bca3eaede2829af903f467b47ba0ea6a8213a660c9658dbfb",
    "git_blob": "03d18bcc2faef81cd00d1c2e99b55cb685925267"
  },
  {
    "key": "baseline:GIT_ORIGIN_CACHE_MANIFEST.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",
    "bytes": 2230811,
    "sha256": "6db05bc8ec49f54db6dd9470b9b19fa7f7f4587e0f007b811bd73e50e417a23f",
    "git_blob": "6b320a0dee4622925a396c9e70649081c6692a77"
  },
  {
    "key": "baseline:RUNTIME_TARGETS.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/RUNTIME_TARGETS.json",
    "bytes": 14268,
    "sha256": "07cc34f27e015d474623dc7a6a4295512af332e6d5cf7cd4498e93f4a42f352c",
    "git_blob": "54809e0144bec6c6a1fd30f53f252a4bd9632695"
  },
  {
    "key": "baseline:PROJECT_CLOSURE.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/PROJECT_CLOSURE.json",
    "bytes": 181929,
    "sha256": "a7dd21d7f503dda3d8805245e83a2e343eed99dfa4f3f24f180013fe20ffeb92",
    "git_blob": "c48bce726eaaa8e0d69dfa5c4c1e64432fcd2715"
  },
  {
    "key": "baseline:FULL_TYPE_INVENTORY.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/FULL_TYPE_INVENTORY.json",
    "bytes": 17880,
    "sha256": "06254b3aca9c919445977376995ea8f1f7f2e5a889ce3d073ce0600cc90339c0",
    "git_blob": "f711521a401e819f107b3371ec34d327f5c2768a"
  },
  {
    "key": "baseline:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
    "bytes": 1557,
    "sha256": "27d00c04719dce935796775d6cc7b6796be0666e49acd2773e3b26eeedb43409",
    "git_blob": "8638d1eb803d74e92ba5355646e9ca475275b1a9"
  },
  {
    "key": "baseline:scope.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/scope.json",
    "bytes": 20737,
    "sha256": "d02eb9632531e06099e6035b9af06b9bace3249db524b650d07405ec05f21fac",
    "git_blob": "5ac23551b73e54e6c19bf26745161d5e5e43e279"
  },
  {
    "key": "baseline:source-reviews/OneSixFourteenEightIncoming/COMBINED_REVIEW.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/source-reviews/OneSixFourteenEightIncoming/COMBINED_REVIEW.json",
    "bytes": 15700,
    "sha256": "012c39b6cd124234b0d1a3a9e8c0a446c6b1ec4fc82fddf646113bfbe1baadfc",
    "git_blob": "32267d5ddc22c517712bfb37ca1ac6022e188e9f"
  },
  {
    "key": "baseline:source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json",
    "bytes": 38048,
    "sha256": "7e91ad36bcdf68b493d3423a55109e6c8dcc294ec8182e176282d489d3fa769e",
    "git_blob": "bd7455965e015b0a59489c253950a749d31dccf9"
  },
  {
    "key": "baseline:DATA_READINESS.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/DATA_READINESS.json",
    "bytes": 973,
    "sha256": "63614f1a62fedbe6189cb8ecc8cb7ea8f5ea3e3261966a8e4736b19aa32d10ab",
    "git_blob": "0fc7e23331a2953c1cd584ce7b23228c715013a9"
  },
  {
    "key": "baseline:INHERITANCE.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/INHERITANCE.json",
    "bytes": 12488,
    "sha256": "14c3b5bac1122b24cf69b3f6c3e1ce33f7298ef07e49e98b55f47f0ffc8f552d",
    "git_blob": "43594ffc24222bab2fc6fd1827d8ef4b2f5563dd"
  },
  {
    "key": "baseline:READINESS.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/READINESS.json",
    "bytes": 917,
    "sha256": "e1988a7d4fd816ad55005b62571c7db73ea5e9f754a2c6d56586b5ba2e4964e1",
    "git_blob": "aa18480c0ead894c9dba0d21c8499c5f94aea693"
  },
  {
    "key": "baseline:ORIGIN_CACHE_BINDING.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/ORIGIN_CACHE_BINDING.json",
    "bytes": 4540,
    "sha256": "687881dbaf95dbcf83a4b23389a68f1aec40ed1f100afb6228a1bd0550188197",
    "git_blob": "1cc8d9d94339ced4ccc212b081ae7d5051fc0860"
  },
  {
    "key": "baseline:SOURCE_REVIEW_BINDINGS.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/SOURCE_REVIEW_BINDINGS.json",
    "bytes": 3214,
    "sha256": "489ec6fc2f7b3ce8a56207e0be22c51765b873291bca79d5f5f3bef70997e087",
    "git_blob": "5c42ff1f49f8f8bbb8291e3d01e71c403421348a"
  },
  {
    "key": "baseline:SOURCE_INTAKE_STATE.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/SOURCE_INTAKE_STATE.json",
    "bytes": 1568,
    "sha256": "efeb6c61d3afd545ad598fce864455d89cf759283241ca08b9ec22fd69f3ecbd",
    "git_blob": "9a06b191be138ee3eb6e30ec671ea8b4bfa334a5"
  },
  {
    "key": "baseline:SOURCE_AUTHORSHIP.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/SOURCE_AUTHORSHIP.json",
    "bytes": 4318,
    "sha256": "43a9f7c974179cf616df615e9db2ecdee087b0cbe4bb2a59346586731dd24cc5",
    "git_blob": "1bae0843580756cccf9f94fa092705d2fe4f8ef7"
  },
  {
    "key": "baseline:BASELINE_RUNTIME_BINDING.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/BASELINE_RUNTIME_BINDING.json",
    "bytes": 845,
    "sha256": "d508bd5e7d30fc72f333e7561d5777d793478d5734f5baec76ca27c7460ae00b",
    "git_blob": "5e1bfaa92725fecb34c867f08ee0acca428f4102"
  },
  {
    "key": "baseline:CONTROL_REVIEW_CONTRACT.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/CONTROL_REVIEW_CONTRACT.json",
    "bytes": 28872,
    "sha256": "051501662b38cddfc8575a7f6101588a5963abaccb92e43a66a29a2401a90b30",
    "git_blob": "bf94546efd2a283591d776a52bca298526bc933a"
  },
  {
    "key": "baseline:FUNCTION_BINDINGS.json",
    "commit": "65194f8a1a949a994deab4d84d8315c98649cb70",
    "path": "research/checkpoints/actual196-next-three-one-six-return-cut-union122-native-preparation/FUNCTION_BINDINGS.json",
    "bytes": 19792,
    "sha256": "e336bf3affad62616d8228f205dc6ae1b9ee1a1f68768ed05ae37a4fe745c67d",
    "git_blob": "7ae4f928cd23ad928f91a3a6ce0cfe366e1df6e4"
  },
  {
    "key": "bound:CONTROL_REVIEW_CONTRACT.json",
    "commit": "991d4fc43af8a987a07e6faacd11779b17c47c69",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CONTROL_REVIEW_CONTRACT.json",
    "bytes": 29088,
    "sha256": "835fcb9e58fae5836924146e224cca550abbaf1918b8e951acd914a1256d7d31",
    "git_blob": "d648d937eb638f15fbb9c5dbc0d3f90cb26ca488"
  },
  {
    "key": "bound:ACTUAL_SOURCE_BINDING.json",
    "commit": "991d4fc43af8a987a07e6faacd11779b17c47c69",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/binding/ACTUAL_SOURCE_BINDING.json",
    "bytes": 26708,
    "sha256": "41490129e8af8811cc1a7559f82c50f40cb8e67ddb030df7acb3a07ff330a33e",
    "git_blob": "83550813b5cad00c430c36fd160a1a6f865bb808"
  },
  {
    "key": "accepted_task16_descriptor",
    "commit": "15a2e06ee2693fdb05645fb832bcae074634392d",
    "path": "research/checkpoints/serotine95-received-task16-binary-original/run-52229843513/VERIFIED_ORIGINALS.json",
    "bytes": 36634,
    "sha256": "ae244c27d0d3dc5f008253402cdbfe761af6d3118b8ef60bdb029351f085686d",
    "git_blob": "d339a6f6417dbfbdd0ac58f7c23a0aa22d85d588"
  },
  {
    "key": "target:0:source",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/sources/OneSixFourteenEightIncoming.lean.txt",
    "bytes": 11802,
    "sha256": "a305d94ba689fe534120a93bfaa3c8d93e7ad3c98f17b64eef6ebfa9052fef98",
    "git_blob": "04b80df594d21453e6047582893df8c90b36e292"
  },
  {
    "key": "target:0:audit",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/sources/ImportedAudit1.lean.txt",
    "bytes": 1600,
    "sha256": "c98018c856b32dc1c9971845845299fe4a3379dbb85d8c47e332f8e59e519343",
    "git_blob": "d44353174588936cc99d38506d493617ea5d4842"
  },
  {
    "key": "target:1:source",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/sources/OneSixFourteenEightReturnObstruction.lean.txt",
    "bytes": 20886,
    "sha256": "530b3c5316630083242653dbf165d7b7e9c061028ee25a8d6fc07ef47c28ef9e",
    "git_blob": "af904351a6eeae31e44c9fcdcd65d0a080410d77"
  },
  {
    "key": "target:1:audit",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/sources/ImportedAudit2.lean.txt",
    "bytes": 2139,
    "sha256": "fa2e395f1883d16cc7434aa51294f87213a8d0b826163d60a0294a2d2bb35716",
    "git_blob": "652cd483542160ab36e5ea68ad8db0bbfa4f5c1a"
  },
  {
    "key": "actual_git_bindings",
    "local_file": "ACTUAL_GIT_BINDINGS.json",
    "bytes": 259952,
    "sha256": "831f5c410d64063121c84e6aa1c969594633448f38745df026b45a6692d193f5",
    "git_blob": "92acf8b6e56ce8b632ca89d5a3a469a11666480e"
  },
  {
    "key": "current:AUTHOR_CHECKS.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/AUTHOR_CHECKS.json",
    "bytes": 4676,
    "sha256": "b7277f1120453ed0044ed5703da0e6e1b4ade801017597d652173013136195e3",
    "git_blob": "eb68d26b562ae6f0ec1bafc97990f6ff0108cbef"
  },
  {
    "key": "current:RUNTIME_SCHEMA_CORRECTION.json",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/RUNTIME_SCHEMA_CORRECTION.json",
    "bytes": 2986,
    "sha256": "13120aa1330f349656ea59c1cb4c8a89d3cde2a2035f62c54e232c2caf11040c",
    "git_blob": "073ae90012854f15643ddc571ed818e021e7a6e0"
  },
  {
    "key": "current:CHECKPOINT.md",
    "commit": "b8e196bbc1ee479dda4ffa2dd82edf2a5d0d0012",
    "path": "research/checkpoints/actual196-next-two-one-six-return-cut-union123-native-preparation/CHECKPOINT.md",
    "bytes": 2949,
    "sha256": "04bd0686a46535c5878120e53a6355a9b8aa9c84ca9f4bee2d40006ec2470478",
    "git_blob": "d1907ea55fa4f02d5b57d0d8c0960f347b1a95db"
  }
];
export function reproduceRootNative123Controls(bodies, report) {
  const references=REFERENCES.map(ref=>{
    if(typeof bodies[ref.key]!=="string")throw Error("Missing complete reference "+ref.key);
    const pin=H(bodies[ref.key]);
    if(["bytes","sha256","git_blob"].some(k=>pin[k]!==ref[k]))throw Error("Complete reference pin "+ref.key);
    return {key:ref.key,...pin,pass:true};
  });
  const text=checkNative123Text(bodies,H), metadata=checkNative123Metadata(bodies,H), protocol=checkNative123Protocol(bodies,H);
  const contract=checkNative123ControlReport(report,JSON.parse(bodies["bound:CONTROL_REVIEW_CONTRACT.json"]));
  const total=text.checks_passed+metadata.checks_passed+protocol.checks_passed;
  if(total!==540||report.checks_passed!==total||report.checks_failed!==0)throw Error("Current review count/status");
  return {text,metadata,protocol,contract,references,checks_passed:total,checks_failed:0,native_acceptance:false};
}
