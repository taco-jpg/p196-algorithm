"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}



function flat(s){return s.replace(/\s+/g," ").trim();}
function theoremHeader(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}

function buildEffectiveNineAnnex(input) {
 const read=x=>JSON.parse(x.text),clone=x=>JSON.parse(JSON.stringify(x));
 const pack="research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-effective-annex";
 const base=Object.fromEntries(Object.entries(input.baseline).filter(([k])=>k!=="notes").map(([k,v])=>[k,read(v)]));
 const subIndex=read(input.supplier_index),delta=read(input.explicit_root_delta),records=input.supplier_records;
 const newApi=read(records.api),compat=read(records.compatibility),deps=read(records.originalDependencies),report=read(records.originalVerification);
 const bodyMap=new Map(input.effective_source_bodies.map(n=>[n.module,n]));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const oldMod3="P196.Agent315Orbit196Residues.Orbit196Mod3",mod3="P196.Agent119EightFamilies.TemporalResidues",foundation="P196.Foundations.LychrelDigitSums",changed=newApi.module,four="P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn";
 const nullAuthority=()=>({original_source_object_binding:null,original_object:null,original_trace:null,accepted_module_key:null,original_artifact:null,original_run:null,same_object_receipt:null});
 const targetOrder=base.sources.files.map(x=>x.module),targetSet=new Set(targetOrder),active=new Set(),seen=new Set(),topo=[];
 function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("Cycle "+m);const n=bodyMap.get(m);if(!n)throw Error("Missing "+m);active.add(m);imports(n.text).filter(x=>x.startsWith("P196.")).forEach(visit);active.delete(m);seen.add(m);topo.push(m);}
 targetOrder.forEach(visit);
 const nodes=topo.map(module=>{
  const b=bodyMap.get(module),old=base.closure.source_nodes.find(n=>n.module===module);
  const n={...(old?clone(old):{module,canonical_path:"lean/"+module.replaceAll(".","/")+".lean",historical_six_category:null}),source_git_blob:b.source_git_blob,source_utf8_bytes:b.utf8_bytes,direct_imports:imports(b.text),project_imports:imports(b.text).filter(x=>x.startsWith("P196.")),source_selection:targetSet.has(module)?"EFFECTIVE_NINE_TARGET":"EFFECTIVE_DEPENDENCY_SOURCE",current_native_authority:nullAuthority()};
  if(module===changed)n.explicit_source_rebind={prior:delta.old_source,selected:delta.new_source,author_index:input.supplier_index.git_blob,source_inverse:delta.source_inverse,independent_source_peer:input.new_full9_independent_source_peer,native_status:"PENDING"};
  if(module===four)n.explicit_source_rebind=clone(delta.explicit_indirect_rebind);
  if(module===mod3)n.historical_original_authority={status:"ROOT_AUTHENTICATED_EXISTING_ACCEPTED_SOURCE_AND_SEVEN_PRODUCTS",compatibility:records.compatibility.git_blob,source:b.source_git_blob,published_zip:clone(compat.published_zip),original_verification:records.originalVerification.git_blob,original_dependencies:records.originalDependencies.git_blob,original_trace:records.originalTrace.git_blob,accepted_module_key:compat.accepted_module_key,current_runtime_admission:null};
  return n;
 });
 const documents={};
 const add=(key,filename,value,raw=false)=>{const content=raw?value:JSON.stringify(value,null,2)+"\n";const descriptor={filename,path:pack+"/"+filename,git_blob:git(content),utf8_bytes:utf8(content).length};documents[key]={descriptor,content};return descriptor;};
 const history={original_six_index:input.frozen_six.git_blob,frozen_nine_index:input.frozen_nine.git_blob,original_six_mutations:0,frozen_nine_mutations:0,root_substitution_index:input.supplier_index.git_blob,explicit_root_delta:input.explicit_root_delta.git_blob};
 const sources=clone(base.sources);sources.schema="p196-effective-nine-source-copies-v1";sources.status="SOURCE_ONLY_EFFECTIVE_SELECTION_RUNTIME_UNBOUND";sources.history=history;
 Object.assign(sources.files.find(f=>f.module===changed),{source:records.source.text,git_blob:records.source.git_blob,utf8_bytes:utf8(records.source.text).length,checkpoint_path:subIndex.records.source.path});
 const sourceDesc=add("sources","SourceCopies.json",sources),auditDesc=add("audits","ImportedAudits.json",input.baseline.audits.text,true);
 const types=clone(base.types);types.schema="p196-effective-nine-public-types-v1";types.status="FULL_TYPES_UNCHANGED_EFFECTIVE_SOURCE_BINDING";types.history=history;
 types.endpoints=types.endpoints.map(e=>e.module===changed?{...e,source_git_blob:delta.new_source}:e);
 types.added_original_type_snapshots=types.added_original_type_snapshots.map(x=>x.module===changed?{...x,git_blob:records.types.git_blob,utf8_bytes:utf8(records.types.text).length,source:records.types.text}:x);
 const typeDesc=add("types","PublicTypes.json",types);
 const closure={schema:"p196-effective-nine-import-closure-v1",status:"EXACT_SOURCE_GRAPH_RUNTIME_UNBOUND",history,source_nodes:nodes,topological_project_order:topo,target_order:targetOrder,topological_target_order:topo.filter(x=>targetSet.has(x)),project_module_count:topo.length,target_module_count:targetOrder.length,non_target_dependency_count:topo.length-targetOrder.length,standard_imports:[...new Set(nodes.flatMap(n=>n.direct_imports.filter(x=>!x.startsWith("P196."))))],explicit_changes:{target_source:{module:changed,before:delta.old_source,after:delta.new_source},dependency_source:clone(delta.explicit_indirect_rebind),replaced_supplier:{old_module:oldMod3,old_source:"90e2cb4a18aa087866b0a8d9447a18132c1a53e7",module:mod3,source:records.originalSupplierSource.git_blob}},current_runtime:clone(input.runtime)};
 const closureDesc=add("closure","ImportClosure.json",closure);
 const dependencyCopies={schema:"p196-effective-nine-dependency-source-copies-v1",status:"SOURCE_BYTES_ONLY_NO_COMPILED_AUTHORITY_INFERENCE",history,files:topo.filter(m=>!targetSet.has(m)).map(m=>{const b=bodyMap.get(m);return{module:m,canonical_path:"lean/"+m.replaceAll(".","/")+".lean",git_blob:b.source_git_blob,utf8_bytes:b.utf8_bytes,source:b.text};})};
 const dependencyDesc=add("dependencySources","DependencySources.json",dependencyCopies);

 const modules=clone(base.api.modules),selected=modules.find(x=>x.module===changed),oldPeer=selected.independent_source_peer_index;
 Object.assign(selected,{source_git_blob:delta.new_source,source_utf8_bytes:utf8(records.source.text).length,direct_imports:imports(records.source.text),project_imports:imports(records.source.text).filter(x=>x.startsWith("P196.")),source_checkpoint_path:subIndex.records.source.path,api_snapshot_path:subIndex.records.api.path,api_git_blob:records.api.git_blob,types_snapshot_path:subIndex.records.types.path,types_git_blob:records.types.git_blob,effective_direct_import_source_pins:Object.fromEntries(imports(records.source.text).filter(x=>x.startsWith("P196.")).map(m=>[m,bodyMap.get(m).source_git_blob])),source_author_index:input.supplier_index.git_blob,independent_source_peer_index:input.new_full9_independent_source_peer,native_status:"PENDING_NO_NEW_NATIVE_EVIDENCE",source_modified_by_this_assembly:false,prior_source_peer_index:oldPeer,explicit_root_source_substitution:input.explicit_root_delta.git_blob});
 const api=clone(base.api);Object.assign(api,{schema:"p196-effective-nine-api-v1",status:"SOURCE_ONLY_EFFECTIVE_NINE_RUNTIME_UNBOUND",history,modules,full_public_types:typeDesc,full_imported_audits:auditDesc,exact_source_copies:sourceDesc,exact_import_closure:closureDesc,dependency_source_copies:dependencyDesc,future_runtime:clone(input.runtime),source_substitution_peer:input.new_full9_independent_source_peer,metadata_rule:"Eight prior target bodies/types/API snapshots remain literal. The ninth uses the explicit root Agent423 substitution; theorem types and all audit sources remain exact. Historical snapshots preserve their original graph; effective ImportClosure supplies the explicit current selection."});
 api.added_api_snapshots=api.added_api_snapshots.map(x=>x.module===changed?{...x,git_blob:records.api.git_blob,utf8_bytes:utf8(records.api.text).length,source:records.api.text}:x);
 const apiDesc=add("api","API.json",api);
 const oldFoundation=deps.records[foundation],oldSupplier=deps.records[mod3];
 const supplierProducts=compat.complete_original_products.map(p=>({path:p.name,suffix:p.name.slice(p.name.lastIndexOf("TemporalResidues")+"TemporalResidues".length),bytes:p.bytes,sha256:p.raw_identity.sha256,computed_git_blob:p.raw_identity.computed_git_blob,authority:records.compatibility.git_blob,original_root_authenticated:true,current_runtime_measurement:null}));
 const foundationProducts=[...Object.entries(oldFoundation.products),...Object.entries(oldFoundation.ir_products)].map(([suffix,sha256])=>({path:"lean/.lake/build/"+(suffix.startsWith(".c")?"ir/":"lib/lean/")+"P196/Foundations/LychrelDigitSums"+suffix,suffix,sha256,current_runtime_measurement:null}));
 const runtimeInputs={
  schema:"p196-effective-nine-runtime-input-requirements-v1",status:"INVENTORY_ONLY_NO_CURRENT_RUNTIME_AUTHORITY",history,
  selected_target_sources:modules.map(m=>({module:m.module,canonical_path:m.canonical_path,source_git_blob:m.source_git_blob,source_utf8_bytes:m.source_utf8_bytes,full_arguments:m.endpoints.map(e=>e.explicit_argument_count),audit_git_blob:m.audit.git_blob})),
  scope:{target_modules:9,full_endpoints:11,full_arguments:120,source_closure:21,non_target_dependencies:12},
  required_exact_source_graph:closureDesc,full_imported_audits:auditDesc,full_public_types:typeDesc,
  pending_native18_parent:{status:"PENDING_NO_ACCEPTANCE_ASSUMED",receipt:null,source_commit:null,run:null,artifact:null,ledger:null,compiled_product_records:null,keys:null,required_modules:nodes.filter(n=>n.historical_six_category==="SELECTED_TARGET"&&!targetSet.has(n.module)).map(n=>({module:n.module,source_git_blob:n.source_git_blob}))},
  existing423:{
   module:mod3,namespace:"Agent423.TemporalResidues",public_export:"Agent423.TemporalResidues.orbit196_mod3_nonzero",exact_public_type:newApi.exact_public_supplier_headers.existing_mod3,
   source:{canonical_path:"lean/P196/Agent119EightFamilies/TemporalResidues.lean",...clone(compat.source)},
   historical_authority:{compatibility:records.compatibility.git_blob,root_author_index:input.supplier_index.git_blob,root_author_checks:subIndex.checks,published_commit:compat.published_commit,published_path:compat.published_path,published_zip:clone(compat.published_zip),original_run:compat.original_run,original_job:compat.original_job,original_source:compat.original_source,original_binding:records.originalBinding.git_blob,original_report:records.originalVerification.git_blob,original_dependencies:records.originalDependencies.git_blob,original_trace:records.originalTrace.git_blob,original_accepted_module_key:compat.accepted_module_key,original_theorem_axioms:clone(compat.original_theorem_axioms),original_independent_review:records.originalIndependentReview.git_blob},
   seven_original_products:supplierProducts,expected_original_dependency_record:clone(oldSupplier),current_runtime_admission:null,current_product_fingerprints:null,current_receipt:null,rebuild_allowed:false,new_kernel_replay_allowed:false,
   historical_audit_scope:"The original seven imported endpoints belong to Incoming1000PredecessorControls. Agent423 has an exact source, source axiom output and accepted module replay; no new full imported audit for this dependency is asserted."
  },
  required_foundation_match:{
   module:foundation,source_git_blob:bodyMap.get(foundation).source_git_blob,original_dependency_record:clone(oldFoundation),expected_accepted_key:oldFoundation.key,expected_source_sha256:oldFoundation.source_sha256,expected_products:foundationProducts,
   compare_every_restored_product_before_supplier_install:true,source_match_alone_is_sufficient:false,
   expected_toolchain:report.toolchain,expected_compiler_version:report.compiler_version,expected_toolchain_file_git_blob:"7aca1d8a939cc24c413eddd793671cdce7070b74",current_measurements:null,current_match_receipt:null
  },
  required_runtime_conditions:[
   "Authenticate the selected original source and seven complete Agent423 product bytes against the published bundle and preserved report/dependency/trace bindings.",
   "Before installing Agent423, compare current restored Foundation source, all seven Foundation product SHA256 values, accepted key and exact compiler/toolchain against original dependencies-after.json. Reject mismatch; no reconstruction or weakened comparison.",
   "Reuse original Agent423 objects/trace and seven products without rebuilding or replaying its accepted proof. Do not synthesize missing companions or accepted keys.",
   "Bind completed native18 dependency evidence to the exact effective source graph, including reviewed d9d1, before a later native9 runtime.",
   "Keep compiled-only provenance distinct from completed FIRST replay and full imported-audit authority; source inspection alone supplies neither.",
   "Preserve all nine imported audit sources and eleven full theorem contracts, including every SAME canonical history condition.",
   "Keep base/run/artifact/ledger/current product/current admission fields NULL until genuine runtime records exist."
  ],
  future_runtime:clone(input.runtime),executed:false,actions:clone(input.actions)
 };
 const runtimeDesc=add("runtimeInputs","RuntimeInputs.json",runtimeInputs);

 const dependencyStatus={
  schema:"p196-effective-nine-dependency-status-v1",status:"EFFECTIVE_SOURCE_SELECTION_ONLY_RUNTIME_PENDING",history,selected_changes:closure.explicit_changes,
  preserved_frozen_graph:{six:input.frozen_six.git_blob,nine:input.frozen_nine.git_blob,mutations:0},
  unavailable315:{module:oldMod3,source:"90e2cb4a18aa087866b0a8d9447a18132c1a53e7",selected:false,original_object_authority:null,original_trace_authority:null,accepted_module_key:null,reported_unavailable:"Root coordination with owner275/event9199; historical selection only."},
  selected423:{module:mod3,source:records.originalSupplierSource.git_blob,original_authority:records.compatibility.git_blob,original_accepted_key:compat.accepted_module_key,original_products:7,current_runtime_admission:null},
  source_peer:{old075_peer:"ba0704e6a4753874bdb25183d57172836331408e",new1bfc_author:input.supplier_index.git_blob,new1bfc_peer:input.new_full9_independent_source_peer,d9_peer:input.d9_peer_index},
  native18_status:"PENDING",current_runtime:clone(input.runtime),actions:clone(input.actions)
 };
 const statusDesc=add("dependencyStatus","DependencyStatus.json",dependencyStatus);
 const inventory={
  schema:"p196-effective-nine-source-runtime-input-inventory-v1",status:"SOURCE_ONLY_EFFECTIVE_NINE_NO_RUNTIME_BINDINGS",repository:"taco-jpg/p196-algorithm",packet:pack,history,
  scope:{target_modules:9,full_endpoints:11,explicit_arguments:120,argument_counts:clone(base.api.argument_counts),recursive_project_modules:21,non_target_dependencies:12,full_imported_audit_files:9,full_support_literal_records:base.types.full_support_literals.length,unchanged_target_sources:8,substituted_target_sources:1,replaced_dependency_source_pins:1,replaced_supplier_modules:1},
  sources:modules,full_api:apiDesc,full_types:typeDesc,full_imported_audits:auditDesc,exact_source_copies:sourceDesc,dependency_source_copies:dependencyDesc,import_closure:closureDesc,runtime_input_requirements:runtimeDesc,dependency_status:statusDesc,
  dependency_authority_requirements:nodes.map(n=>({module:n.module,source_git_blob:n.source_git_blob,current_native_authority:clone(n.current_native_authority),historical_original_authority:n.historical_original_authority||null})),
  original_accepted423_products:7,future_runtime:clone(input.runtime),conditions:runtimeInputs.required_runtime_conditions,actions:clone(input.actions)
 };
 add("inventory","Inventory.json",inventory);
 const notes=[
  "# Effective future9 source and runtime-input annex","",
  "This separate source-only annex selects root's explicit Agent315-to-Agent423 substitution and reviewed d227-to-d9d1 dependency repair. Original six index "+input.frozen_six.git_blob+" and frozen nine index "+input.frozen_nine.git_blob+" remain byte-exact.","",
  "## Exact scope","",
  "Nine target modules, eleven complete endpoints, 120 explicit arguments; ordered arities: "+base.api.argument_counts.join(", ")+". The parsed graph has21 project modules and12 non-target dependencies. Eighteen old graph source bodies remain identical; the changed target, repaired raw return dependency and replacement supplier account for the three explicit changes.","",
  "The first eight target bodies, public types and audits remain literal. The ninth selects "+delta.new_source+" while retaining its complete nine-input theorem and SAME canonical history. All nine imported audit files remain exact, including "+delta.unchanged_audit+". No mathematical proof or census is repeated.","",
  "## Existing Agent423 authority","",
  "Module P196.Agent119EightFamilies.TemporalResidues exports Agent423.TemporalResidues.orbit196_mod3_nonzero. Root compatibility record "+records.compatibility.git_blob+" authenticates its source and seven original products in bundle "+compat.published_zip.computed_git_blob+". This assembly reads saved text metadata; it does not read the ZIP or binary products.","",
  "The original seven imported audit endpoints concern Incoming1000PredecessorControls. Agent423 authority is its original source-bound module replay, source axiom output, dependency products and trace. No new supplier imported audit or replay is claimed.","",
  "RuntimeInputs.json records the seven supplier identities and seven expected Foundation product hashes. Source identity alone is insufficient: the later runtime must compare all restored Foundation products, accepted key and exact compiler/toolchain before supplier installation. Mismatch rejects reuse. Accepted423 rebuild/replay and synthesized companions are prohibited.","",
  "## Current authority boundary","",
  "Native18 acceptance remains pending. Future9 base, source commit, provider, run, job, artifact, ledger, controller, workflow, current product map and current admission receipt are NULL. Historical423 identifiers remain separately labeled.","",
  "Agent315 remains only in immutable history. The d227 failure and reviewed d9d1 source repair are explicit; no repaired dependency is called compiled or accepted. The new source substitution peer is "+(input.new_full9_independent_source_peer||"pending")+".","",
  "## Preservation","",
  "The complete derivation/inverse retains original documents and every effective document. The original source substitution inverse and full root metadata delta are separately referenced. Reproduction uses saved source/input metadata only; no Lean, controller, provider, archive or ref action.",""
 ].join("\n");
 add("notes","Notes.md",notes,true);
 return{documents,packet:pack,history,scope:inventory.scope,topological_project_order:topo,source_target_order:targetOrder};
}
