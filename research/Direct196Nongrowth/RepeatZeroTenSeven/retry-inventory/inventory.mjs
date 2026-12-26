function utf8(s){
 const out=[];
 for(let i=0;i<s.length;i++){
  let c=s.charCodeAt(i);
  if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+d-0xdc00;i++;}else c=0xfffd;}
  else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;
  if(c<0x80)out.push(c);else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
  else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
  else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
 }
 return new Uint8Array(out);
}
function padded(bytes){
 const n=bytes.length,size=Math.ceil((n+9)/64)*64,out=new Uint8Array(size);
 out.set(bytes);out[n]=128;
 const hi=Math.floor(n/536870912),lo=(n*8)>>>0;
 for(let j=0;j<4;j++){out[size-8+j]=(hi>>>(24-8*j))&255;out[size-4+j]=(lo>>>(24-8*j))&255;}
 return out;
}
function hexWords(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha256(bytes){
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],b=padded(bytes),w=new Uint32Array(64);
 const ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],c=w[i-2];w[i]=(w[i-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[i-7]+(ro(c,17)^ro(c,19)^(c>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let i=0;i<64;i++){
   const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0;
   const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;
   j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;
  }
  const v=[a,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return hexWords(H);
}
function sha1(bytes){
 const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],b=padded(bytes),w=new Uint32Array(80);
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[a,c,d,e,f]=H;
  for(let i=0;i<80;i++){let x,k;if(i<20){x=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){x=c^d^e;k=0x6ed9eba1;}else if(i<60){x=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{x=c^d^e;k=0xca62c1d6;}
   const t=(rot(a,5)+x+f+k+w[i])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}
  const v=[a,c,d,e,f];for(let i=0;i<5;i++)H[i]=(H[i]+v[i])>>>0;
 }return hexWords(H);
}
function gitBlob(b){const h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return sha1(all);}
function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}

function computeGitTrees(filePins){
 const root={files:new Map(),dirs:new Map()};
 for(const [path,pin] of Object.entries(filePins)){
   const parts=path.split("/");
   if(!path||parts.some(p=>!p||p==="."||p===".."||p.includes("\0"))||!/^[a-f0-9]{40}$/.test(pin.git_blob))throw Error("Invalid payload leaf "+path);
   let node=root;
   for(const part of parts.slice(0,-1)){if(node.files.has(part))throw Error("File/directory conflict");if(!node.dirs.has(part))node.dirs.set(part,{files:new Map(),dirs:new Map()});node=node.dirs.get(part);}
   const last=parts.at(-1);if(node.files.has(last)||node.dirs.has(last))throw Error("Duplicate or conflicting payload path");node.files.set(last,pin);
 }
 const trees={};
 function visit(node,path){
   const entries=[];
   for(const [name,pin] of node.files)entries.push({name,mode:"100644",type:"blob",sha:pin.git_blob,size:pin.bytes});
   for(const [name,child] of node.dirs)entries.push({name,mode:"40000",type:"tree",sha:visit(child,path?path+"/"+name:name).sha});
   entries.sort((a,b)=>{const aa=utf8(a.name+(a.type==="tree"?"/":"")),bb=utf8(b.name+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return aa.length-bb.length;});
   const chunks=entries.map(e=>{const head=utf8(e.mode+" "+e.name+"\0"),out=new Uint8Array(head.length+20);out.set(head);for(let i=0;i<20;i++)out[head.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return out;});
   const size=chunks.reduce((s,b)=>s+b.length,0),body=new Uint8Array(size);let off=0;for(const b of chunks){body.set(b,off);off+=b.length;}
   const header=utf8("tree "+body.length+"\0"),all=new Uint8Array(header.length+body.length);all.set(header);all.set(body,header.length);
   const record={sha:sha1(all),bytes:body.length,entries};trees[path]=record;return record;
 }
 return{root:visit(root,"").sha,trees};
}


function readLeanHeaderImports(raw) {
  let i=raw.charCodeAt(0)===0xfeff?1:0;
  const result=[];
  function trivia() {
    for (;;) {
      while (i<raw.length && /\s/.test(raw[i])) i++;
      if (raw.startsWith("--",i)) { const j=raw.indexOf("\n",i); i=j<0?raw.length:j+1; continue; }
      if (raw.startsWith("/-",i)) { let depth=1; i+=2; while (depth && i<raw.length) { if (raw.startsWith("/-",i)) { depth++; i+=2; } else if (raw.startsWith("-/",i)) { depth--; i+=2; } else i++; } if(depth)throw Error("Unterminated Lean header comment"); continue; }
      return;
    }
  }
  for (;;) {
    trivia();
    if (raw.startsWith("prelude",i) && /\s/.test(raw[i+7]||"")) { i+=7; continue; }
    if (!raw.startsWith("import",i) || !/\s/.test(raw[i+6]||"")) break;
    i+=6;
    const end=raw.indexOf("\n",i),stop=end<0?raw.length:end;
    const line=raw.slice(i,stop).split("--")[0].trim();
    const modules=line.split(/\s+/).filter(Boolean);
    if(!modules.length || modules.some(x=>! /^[A-Za-z_][A-Za-z0-9_'.]*$/.test(x))) throw Error("Unsupported literal import line: "+line);
    result.push(...modules); i=stop;
  }
  return result;
}

function buildNative15LastInventory(input) {
  const checks=[];
  function require(ok,name) { if(!ok) throw new Error(name); checks.push({name,pass:true}); }
  const cache=new Map();
  function P(raw) { if(!cache.has(raw))cache.set(raw,pinText(raw)); return cache.get(raw); }
  function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function exact(raw,expected,name) { const got=P(raw); require(got.bytes===expected.bytes&&got.sha256===expected.sha256&&got.git_blob===expected.git_blob,name); return got; }
  const control=JSON.parse(input.control_raw), projection=JSON.parse(input.projection_raw);
  const prior=JSON.parse(input.old_spec_raw), repair=JSON.parse(input.repair_raw);
  const originalInput=JSON.parse(input.controller_files["input.json"]);
  const target=repair.module, prefix=control.modules.slice(0,14);
  exact(input.control_raw,{bytes:310754,sha256:"642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627",git_blob:"93723032fe34ec90fca8a4c7cb4e0bcdbbb00421"},"Exact original prepared control");
  exact(input.projection_raw,{bytes:901264,sha256:"5a175c332ac5de204f304fd3d90701fb1c191a44e91ea4bed571c402c31c0b00",git_blob:"0b391c0f55baa58a556c493d3f20ddaf321ba602"},"Exact Root data-only projection");
  exact(input.old_spec_raw,control.accepted_imports.spec,"Exact original old43 authority");
  exact(input.repair_raw,{bytes:71252,sha256:"ff0b4907591762bae1e21c0e36c21479bfdebeb692822c56c39f7a4e5fc80267",git_blob:"449dc54b352ee90fc09d7dd58fc22e9299257f0d"},"Exact Root source-repair packet");
  require(control.modules.length===15&&prefix.length===14,"Original fifteen target order retained");
  require(control.modules[14].module===target&&projection.reported_failed_module===target,"Only failed final target selected");
  require(control.modules.reduce((n,m)=>n+m.endpoints.length,0)===19&&prefix.reduce((n,m)=>n+m.endpoints.length,0)===18,"Original full19 and completed-prefix full18");
  require(Object.keys(control.dependencies).length===43&&prior.semantic_count===43,"Original old43 context retained");
  require(same(control.modules,originalInput.modules)&&same(control.dependencies,originalInput.dependencies),"Actual prepared input rows/dependencies unchanged");
  require(projection.new_acceptance===0&&projection.reported_prefix_is_not_collector_acceptance===true,"Collector projection does not constitute Root acceptance");
  require(projection.modules.length===15&&projection.reported_prefix.length===14,"Exact projected module and prefix counts");
  require(prior.validation_only_source_modules.length===7,"Seven historical validation-only source bodies");
  const sourceKey="source/"+target.split(".").at(-1)+".lean";
  const targetSource=repair.files[sourceKey].content;
  const audit=repair.files["ImportedAudit.lean.txt"].content;
  exact(targetSource,repair.source,"Current repaired source pin");
  exact(audit,repair.audit,"Unchanged full imported audit pin");
  const originalTarget=control.modules[14];
  const rendered=originalTarget.audit_header+originalTarget.type_examples.join("\n")+"\n"+originalTarget.endpoints.map(n=>"#print axioms "+n+"\n").join("");
  require(audit===rendered&&repair.audit.bytes===originalTarget.audit_bytes&&repair.audit.sha256===originalTarget.audit_sha256,"Current literal full1 audit equals the original exact renderer");
  require(originalTarget.endpoints.length===1&&originalTarget.endpoints[0]===repair.endpoint,"Exact full1 endpoint unchanged");
  const graph={},sourcePins={};
  for(const [module,raw] of Object.entries(input.sources)) {
    graph[module]=readLeanHeaderImports(raw); sourcePins[module]=P(raw);
  }
  require(input.sources[target]===targetSource,"Inventory target source is exact R1");
  require(same(graph[target],originalTarget.imports),"Current two literal imports unchanged");
  for(const row of control.modules) require(same(graph[row.module],row.imports),"Literal original imports "+row.module);
  for(const [module,material] of Object.entries(prior.materials)) {
    exact(input.sources[module],material.material[".lean"],"Accepted source identity "+module);
    require(same(material.identity,control.dependencies[module]),"Original dependency identity "+module);
  }
  for(const row of prefix) exact(input.sources[row.module],{bytes:row.source_bytes,sha256:row.source_sha256,git_blob:row.source_origin.source_blob},"Original prefix source "+row.module);
  const visiting=new Set(),seen=new Set(),external=new Set(),order=[];
  function visit(module) {
    if(seen.has(module))return;
    require(!visiting.has(module),"Acyclic import traversal "+module);
    if(!Object.hasOwn(graph,module)) {
      require(!module.startsWith("P196."),"No unresolved project import "+module);
      external.add(module); return;
    }
    visiting.add(module); graph[module].forEach(visit); visiting.delete(module);
    seen.add(module); order.push(module);
  }
  visit(target);
  const expectedOld=[...prior.semantic_order,...prefix.map(r=>r.module)];
  require(expectedOld.length===57&&new Set(expectedOld).size===57,"Exact distinct old43 plus prefix14");
  require(seen.size===58&&expectedOld.every(m=>seen.has(m))&&seen.has(target),"Minimal reachable project closure is all57 old plus1 target");
  require(prior.validation_only_source_modules.every(m=>!seen.has(m)),"Seven validation-only sources are not semantic imports");
  const tree=new Map(input.custody_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const descriptors=[];
  for(let i=0;i<prefix.length;i++) {
    const row=prefix[i],projected=projection.modules[i],result=projected.original_reported_result,obj=projected.object;
    require(projected.index===i&&projected.module===row.module,"Original prefix index "+i);
    require(result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS","Original three-stage result "+i);
    require(result.source_commit==="5f4d64d5b56c921a2e21beba0ed86e087d231f70"&&result.workflow_run==="51948832002","Original run/candidate "+i);
    require(result.source_sha256===row.source_sha256&&result.audit_sha256===row.audit_sha256,"Original source/full-audit binding "+i);
    require(result.control_sha256===P(input.control_raw).sha256&&result.full_type_examples===row.endpoints.length,"Original control/full-endpoint count "+i);
    require(same(result.endpoints,row.endpoints)&&same(result.explicit_type_examples,row.type_examples),"Original complete intended endpoint types "+i);
    require(obj&&obj.sha256===result.object_sha256&&obj.bytes===result.object_bytes,"Original object identity "+i);
    const entry=tree.get(obj.path);
    require(entry&&entry.sha===obj.git_blob_sha1&&entry.size===obj.bytes,"Actual committed original object "+i);
    require(projected.trace===null,"Absent original trace retained "+i);
    require(projected.stages.length===3&&same(projected.stages.map(x=>x.stage),["compile","replay","audit"]),"Exactly original three-stage records "+i);
    for(const stage of projected.stages) {
      const record=stage.record;
      require(stage.receipt_custody==="PRESENT_EXACT"&&stage.log_custody==="PRESENT_EXACT","Existing original receipt/log custody "+i+" "+stage.stage);
      require(record&&record.status==="PASS"&&record.exit_code===0,"Original stage success "+i+" "+stage.stage);
      require(record.source_sha256===row.source_sha256&&record.audit_source_sha256===row.audit_sha256,"Original stage source/audit "+i+" "+stage.stage);
      require(record.object_sha256===obj.sha256&&record.object_bytes===obj.bytes,"Original same-object identity "+i+" "+stage.stage);
      require(record.LEAN_NUM_THREADS==="1"&&same(record.limits,{cpu_seconds:1200,memory_bytes:8589934592,wall_seconds:1200}),"Original bounded stage limits "+i+" "+stage.stage);
      if(stage.stage!=="compile")require(record.input_object_sha256===obj.sha256,"Original replay/audit input object "+i+" "+stage.stage);
    }
    descriptors.push({
      index:i,module:row.module,endpoint_count:row.endpoints.length,
      source:{bytes:row.source_bytes,sha256:row.source_sha256,git_blob:row.source_origin.source_blob},
      audit:{bytes:row.audit_bytes,sha256:row.audit_sha256,git_blob:row.source_origin.audit_blob},
      object:{bytes:obj.bytes,sha256:obj.sha256,git_blob:obj.git_blob_sha1,custody_commit:"8389b8bc733380cf35d3370f4a40a9b23a554e86",path:"research/checkpoints/serotine91-native15-original-archive-interpretation-20261224/actual_51948832002_1/original/"+obj.path,actual_tree_entry_match:true},
      original_trace_status:"ABSENT_FROM_ORIGINAL_ARCHIVE",Root_acceptance:null,copy_admission_ready:false
    });
  }
  const failed=projection.modules[14];
  require(failed.object===null&&failed.trace===null,"Failed target original object/trace absent");
  require(failed.stages[0].record.status==="FAIL"&&failed.stages[0].record.exit_code===1&&failed.stages.slice(1).every(x=>x.record===null),"Original final compile failure and unstarted replay/audit preserved");
  require(projection.modules.reduce((n,m)=>n+m.stages.filter(s=>s.record).length,0)===43,"Original records contain42 successful stages plus1 failed compile");
  const originalFiles=Object.values(prior.materials).reduce((n,m)=>n+Object.keys(m.material).length,0);
  require(originalFiles===91,"Old43 copy inventory is43 sources43 objects5 traces");
  for(const [name,pin] of Object.entries(input.controller_pins))exact(input.controller_files[name],pin,"Original controller component "+name);
  const inherited = {};
  for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","accepted_context_binding.py"]) inherited[name]=input.controller_pins[name];
  const report={
    schema:"p196-native15-last-module-bounded-inventory-v1",
    status:"COMPLETE_INVENTORY_PREFIX_ACCEPTANCE_AND_SOURCE_REVIEW_PENDING",
    author:"verification_route",
    original_run:{candidate:"5f4d64d5b56c921a2e21beba0ed86e087d231f70",run_id:51948832002,job_id:160615882341,attempt:1,original_modules:15,original_full_endpoints:19,original_old_modules:43,reported_complete_prefix:14,reported_prefix_full_endpoints:18,original_recorded_native_stages:43,collector_new_acceptance:0,final_Root_prefix_acceptance:null},
    current_target:{module:target,endpoint:repair.endpoint,source:repair.source,audit:repair.audit,packet:P(input.repair_raw),independent_R1_source_review:null,original_authority:originalTarget.source_origin,literal_imports:graph[target]},
    proposed_scope:{new_modules:1,new_full_endpoints:1,new_native_stages:3,old_semantic_modules:57,old_native_stages:0,project_import_closure:58,old_source_files:57,old_object_files:57,old_trace_files:5,old_material_files:119},
    closure:{minimal_semantic_old_order:order.filter(m=>m!==target),old43_semantic:prior.semantic_order,prefix14_semantic:prefix.map(m=>m.module),restoration_only_staged_object_modules:[],historical_validation_only_source_modules:prior.validation_only_source_modules,toolchain_external_imports:[...external].sort(),literal_import_graph:graph,source_pins:sourcePins},
    prefix_material_inventory:descriptors,
    authority_pins:{original_control:P(input.control_raw),original_projection:P(input.projection_raw),original_old43_spec:P(input.old_spec_raw),original_input:P(input.controller_files["input.json"])},
    unchanged_components:inherited,
    controller_baseline:{candidate:"5f4d64d5b56c921a2e21beba0ed86e087d231f70",directory:"research/checkpoints/serotine91-q5-whole-parent-fifteen-verification-20261224",subtree:"2155c216aa8cc9d44c3f7bc0b876183ef1189017",file_count:548,driver:input.controller_pins["whole_parent_fifteen_gate.py"],preparer:input.controller_pins["prepare_whole_parent_fifteen.py"],workflow_template:input.controller_pins["workflow.template.yml"]},
    adapter_plan:{
      kind:"NEW_DATA_ONLY_PREFIX_WRAPPER_AROUND_UNCHANGED_OLD43_BINDER",
      preserve_old43_binder:true,
      admission_requires:"Exact actual Root prefix approval with14 modules/full18, pinned raw original result/control/input/runtime, all42 original receipts/logs, object readbacks and original43-plus-earlier-prefix dependency contexts.",
      validation_order:["Validate the unchanged original old43 authority with the unchanged accepted_context_binding.py.","Validate actual Root admission and original mixed-run context for exactly indices0..13; keep final index14 failure unchanged.","Copy those14 exact source/object pairs from committed Git material, retain absent traces, validate all same-object receipts/full18 audits.","Combine43 old suppliers and14 accepted original-prefix suppliers into the exact57 semantic dependency map; preserve7 additional source-only validation records.","Allow only repaired TenSeven to enter compile/replay/full1 audit through unchanged run_stage, limits, parse_axioms and hydration."],
      data_gate_status:"WAITING_FOR_ACTUAL_ROOT_ADMISSION_AND_INDEPENDENT_R1_REVIEW",
      pending_bindings:{Root_prefix_approval:null,independent_R1_source_review:null,ready_payload_manifest:null,expected_prepared_control:null,installed_workflow:null,candidate:null},
      planned_control_delta:{new_module_rows:[target],endpoint_counts:[1],old_module_order:expectedOld,original_scope:"15/full19/45 new stages/43 old",retry_scope:"1/full1/3 new stages/57 old",original_context_remains:"15/full19 with14 accepted-prefix slots and the actual failed final target",change_model_ordering:"Use path-component ordering for prepared files; bind actual prepared bytes before activation."},
      no_native_on_original43_or_completed14:true
    },
    check_count:checks.length,checks,all_checks_pass:true,
    review_scope:"Import/custody/controller-readiness inventory only. No new mathematical review, no independent original acceptance claim, no executable controller or workflow freeze.",
    runnable_controller_ready:false,Python_executions:0,native_executions:0,provider_original_acquisitions:0,ref_mutations:0
  };
  return report;
}
