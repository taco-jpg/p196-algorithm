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

function verifyEffectiveNineAnnex(input,built) {
 const checks=[],ck=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=x=>JSON.parse(x.text),doc=k=>JSON.parse(built.documents[k].content);
 const b=Object.fromEntries(Object.entries(input.baseline).filter(([k])=>k!=="notes").map(([k,v])=>[k,parse(v)])),idx=parse(input.frozen_nine),sidx=parse(input.supplier_index),delta=parse(input.explicit_root_delta),newApi=parse(input.supplier_records.api),newTypes=parse(input.supplier_records.types);
 const records=[["frozen_six",input.frozen_six],["frozen_nine",input.frozen_nine],["baseline_input",input.baseline_input],["supplier_index",input.supplier_index],["explicit_root_delta",input.explicit_root_delta],...Object.entries(input.baseline),...Object.entries(input.supplier_records)];
 for(const [label,x]of records)ck("Exact immutable input "+label,git(x.text)===x.git_blob);
 for(const [key,x]of Object.entries(built.documents))ck("Exact output descriptor "+key,git(x.content)===x.descriptor.git_blob&&utf8(x.content).length===x.descriptor.utf8_bytes);
 ck("Preserve original six and frozen nine identities",input.frozen_six.git_blob==="97dbbaf44f15cea83573823b72a61c05b926714e"&&input.frozen_nine.git_blob==="20d4e1f58b8c74b5feab5a76947c2d11c93065ab"&&built.history.original_six_mutations===0&&built.history.frozen_nine_mutations===0);
 const sourceFiles=doc("sources").files,types=doc("types"),audits=doc("audits"),api=doc("api"),closure=doc("closure"),inventory=doc("inventory"),runtime=doc("runtimeInputs"),status=doc("dependencyStatus"),dependencies=doc("dependencySources").files;
 ck("Nine ordered target modules",sourceFiles.length===9&&same(sourceFiles.map(x=>x.module),b.sources.files.map(x=>x.module)));
 ck("First eight complete source records remain exact",same(sourceFiles.slice(0,8),b.sources.files.slice(0,8)));
 ck("Selected ninth source is exact root substitution",sourceFiles[8].source===input.supplier_records.source.text&&sourceFiles[8].git_blob==="1bfc482b98aa88b317dd38761bd20362504486f0"&&sourceFiles[8].utf8_bytes===5110);
 ck("Nine full audit files remain byte-exact",built.documents.audits.content===input.baseline.audits.text&&git(built.documents.audits.content)==="c1dc56a232cf23f58d462340ecc2c9a31b6c38e0");
 ck("First eight module API descriptors remain exact",same(api.modules.slice(0,8),b.api.modules.slice(0,8)));
 const normal=e=>Object.fromEntries(Object.entries(e).filter(([k])=>k!=="source_git_blob"));
 ck("All eleven full public types and result expressions remain exact",types.endpoints.length===11&&same(types.endpoints.map(normal),b.types.endpoints.map(normal)));
 ck("Thirty complete support definitions remain exact",types.full_support_literals.length===30&&same(types.full_support_literals,b.types.full_support_literals));
 ck("Six original and first two added type snapshots remain literal",same(types.preserved_original_type_snapshots,b.types.preserved_original_type_snapshots)&&same(types.added_original_type_snapshots.slice(0,2),b.types.added_original_type_snapshots.slice(0,2)));
 ck("Selected ninth type snapshot equals root full unchanged type",types.added_original_type_snapshots[2].source===input.supplier_records.types.text&&same(newTypes.endpoints,delta.full_old_types.endpoints)&&newTypes.retained_complete_canonical_definition===delta.full_old_types.retained_complete_canonical_definition);
 ck("First eight original API snapshots remain literal",same(api.original_six_api_snapshots,b.api.original_six_api_snapshots)&&same(api.added_api_snapshots.slice(0,2),b.api.added_api_snapshots.slice(0,2)));
 ck("Ninth API snapshot equals explicit root metadata",api.added_api_snapshots[2].source===input.supplier_records.api.text&&same(newApi,delta.full_new_api)&&same(newTypes,delta.full_new_types));
 ck("Complete 11 endpoint 120 argument scope",same(types.endpoints.map(e=>e.explicit_argument_count),[8,0,10,10,23,9,9,9,9,24,9])&&types.endpoints.reduce((n,e)=>n+e.explicit_argument_count,0)===120&&inventory.scope.explicit_arguments===120);
 for(const e of types.endpoints){
  const src=sourceFiles.find(f=>f.module===e.module),audit=audits.files.find(f=>f.module===e.module);
  ck("Literal full source and imported header "+e.short_name,src.source.includes(e.full_public_type+" := by")&&audit.source.includes(e.full_imported_example_header+" := by"));
  const arity=e.explicit_argument_count===0?(/^theorem \S+ :/.test(e.full_public_type)?0:-1):parenthesisBinders(e.full_public_type).binders.length;
  ck("Full applied argument count "+e.short_name,arity===e.explicit_argument_count&&e.argument_order.length===arity);
 }
 const sourceInv=parse(input.supplier_records.sourceInverse);
 let patched=sourceInv.before.text;
 for(const span of sourceInv.spans){ck("Unique explicit source span "+span.before.slice(0,50),patched.split(span.before).length===2);patched=patched.replace(span.before,span.after);}
 ck("Root three-span complete forward/inverse source",git(sourceInv.before.text)===delta.old_source&&patched===sourceInv.after.text&&patched===sourceFiles[8].source&&sourceInv.spans.reduceRight((s,p)=>s.replace(p.after,p.before),patched)===sourceInv.before.text);
 ck("Full SAME canonical history and caller stay literal",newApi.retained_complete_canonical_definition===delta.full_old_api.retained_complete_canonical_definition&&same(newApi.endpoints,delta.full_old_api.endpoints)&&same(newApi.proof_binding.retained_witnesses,delta.full_old_api.proof_binding.retained_witnesses)&&same(newApi.proof_binding.retained_facts,delta.full_old_api.proof_binding.retained_facts));
 const all=[...sourceFiles,...dependencies],map=new Map(all.map(f=>[f.module,f])),imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 ck("Exact 21 unique sources and twelve dependencies",all.length===21&&map.size===21&&dependencies.length===12);
 for(const n of closure.source_nodes){
  const s=map.get(n.module);
  ck("Source bytes and imports "+n.module,s&&git(s.source)===n.source_git_blob&&utf8(s.source).length===n.source_utf8_bytes&&same(imports(s.source),n.direct_imports)&&same(n.project_imports,n.direct_imports.filter(x=>x.startsWith("P196."))));
 }
 const visited=new Set(),active=new Set(),order=[];
 function walk(m){if(visited.has(m))return;ck("No cycle "+m,!active.has(m));active.add(m);for(const d of imports(map.get(m).source).filter(x=>x.startsWith("P196."))){ck("Complete dependency "+m+" -> "+d,map.has(d));walk(d);}active.delete(m);visited.add(m);order.push(m);}
 sourceFiles.forEach(x=>walk(x.module));
 ck("Complete source-derived topological order",visited.size===21&&same(order,closure.topological_project_order)&&same(order.filter(m=>sourceFiles.some(s=>s.module===m)),closure.topological_target_order));
 ck("Exact standard import boundary",same(closure.standard_imports,["Std"]));
 ck("Agent315 excluded from effective graph",!map.has("P196.Agent315Orbit196Residues.Orbit196Mod3")&&all.every(x=>!imports(x.source).includes("P196.Agent315Orbit196Residues.Orbit196Mod3")));
 ck("Failed d227 explicitly replaced by reviewed d9",map.get("P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn").git_blob==="d9d1b930c997cff1b16d0fdfd2bed1e2713266f6"&&closure.explicit_changes.dependency_source.review==="98569e9f175196f0e3b82da0774d24a45c002d23"&&all.every(x=>x.git_blob!=="d227c29e8c35dca0dee762da684d0b71e40367e7"));
 const previous=parse(input.baseline_input).source_closure;
 ck("Exactly eighteen graph source bodies unchanged",all.filter(f=>previous.some(p=>p.module===f.module&&p.source_git_blob===f.git_blob&&p.text===f.source)).length===18);
 ck("Exact nineteen-node root consumer closure within union",newApi.closure.nodes.length===19&&newApi.closure.nodes.every(n=>map.get(n.module)?.git_blob===n.source_git_blob));

 const compat=parse(input.supplier_records.compatibility),deps=parse(input.supplier_records.originalDependencies),report=parse(input.supplier_records.originalVerification),trace=parse(input.supplier_records.originalTrace);
 const fmod="P196.Foundations.LychrelDigitSums",smod="P196.Agent119EightFamilies.TemporalResidues",origF=deps.records[fmod],origS=deps.records[smod];
 ck("Exact accepted supplier module and namespace boundary",runtime.existing423.module===smod&&runtime.existing423.public_export==="Agent423.TemporalResidues.orbit196_mod3_nonzero"&&map.get(smod).git_blob==="4fb5a951d5ebac9f3d102a3ed1e0a7f67d4c4940"&&same(imports(map.get(smod).source),[fmod])&&map.get(smod).source.includes("theorem orbit196_mod3_nonzero"));
 ck("Original report passed with supplier same accepted key",report.status==="passed"&&report.phases.kernel_replay.status==="passed"&&report.phases.kernel_replay.accepted_module_keys[smod]===compat.accepted_module_key&&origS.key===compat.accepted_module_key);
 ck("Original source and toolchain agree across records",origS.source_sha256===compat.source.sha256&&report.source_modules_sha256[smod]===origS.source_sha256&&report.toolchain==="leanprover/lean4:v4.19.0"&&runtime.required_foundation_match.expected_toolchain===report.toolchain&&runtime.required_foundation_match.expected_compiler_version===report.compiler_version);
 ck("Supplier trace raw identity remains exact",git(input.supplier_records.originalTrace.text)==="162cc64def60f9d0af4c044734545b28bb230e4f"&&trace.depHash!==undefined&&runtime.existing423.historical_authority.original_trace===input.supplier_records.originalTrace.git_blob);
 const suffixes=[".c",".c.hash",".ilean",".ilean.hash",".olean",".olean.hash",".trace"];
 ck("Exactly seven historical supplier products",runtime.existing423.seven_original_products.length===7&&same(runtime.existing423.seven_original_products.map(p=>p.suffix).sort(),suffixes));
 for(const p of runtime.existing423.seven_original_products){
  const authority=compat.complete_original_products.find(a=>a.name===p.path);
  ck("Exact historical supplier product "+p.suffix,authority&&p.bytes===authority.bytes&&p.sha256===authority.raw_identity.sha256&&p.computed_git_blob===authority.raw_identity.computed_git_blob&&p.sha256===(origS.products[p.suffix]||origS.ir_products[p.suffix])&&p.current_runtime_measurement===null);
 }
 ck("Foundation dependency record preserved completely",same(runtime.required_foundation_match.original_dependency_record,origF)&&same(compat.foundation,origF));
 ck("Foundation source and accepted key are exact",runtime.required_foundation_match.source_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&runtime.required_foundation_match.expected_accepted_key===origF.key&&runtime.required_foundation_match.expected_source_sha256===origF.source_sha256);
 ck("All seven Foundation products require current comparison",runtime.required_foundation_match.expected_products.length===7&&same(runtime.required_foundation_match.expected_products.map(p=>p.suffix).sort(),suffixes)&&runtime.required_foundation_match.expected_products.every(p=>p.sha256===(origF.products[p.suffix]||origF.ir_products[p.suffix])&&p.current_runtime_measurement===null));
 ck("Current source equality cannot substitute for product equality",runtime.required_foundation_match.compare_every_restored_product_before_supplier_install===true&&runtime.required_foundation_match.source_match_alone_is_sufficient===false&&runtime.required_foundation_match.current_measurements===null&&runtime.required_foundation_match.current_match_receipt===null);
 ck("No accepted423 rebuild or new replay planned",runtime.existing423.rebuild_allowed===false&&runtime.existing423.new_kernel_replay_allowed===false);
 ck("Historical original receipt scope is explicit",runtime.existing423.historical_audit_scope.includes("Incoming1000PredecessorControls")&&runtime.existing423.historical_audit_scope.includes("no new full imported audit"));
 ck("Published carrier only metadata-read by this assembly",runtime.existing423.historical_authority.published_zip.computed_git_blob==="815a447703488a96130f5122e831070b35302f9e"&&input.actions.binary_payload_reads===0&&input.actions.original_archive_acquisition===0&&input.actions.provider===0);
 ck("Nine specific native18 dependency sources remain pending",runtime.pending_native18_parent.required_modules.length===9&&runtime.pending_native18_parent.status==="PENDING_NO_ACCEPTANCE_ASSUMED"&&runtime.pending_native18_parent.receipt===null&&runtime.pending_native18_parent.keys===null&&runtime.pending_native18_parent.compiled_product_records===null);
 ck("Every current graph source-object authority stays NULL",closure.source_nodes.every(n=>Object.values(n.current_native_authority).every(x=>x===null)));
 ck("Every future runtime field stays NULL",Object.values(input.runtime).every(x=>x===null)&&same(runtime.future_runtime,input.runtime)&&same(inventory.future_runtime,input.runtime)&&same(api.future_runtime,input.runtime)&&same(closure.current_runtime,input.runtime)&&same(status.current_runtime,input.runtime));
 ck("Historical accepted423 does not imply current admission",runtime.existing423.current_runtime_admission===null&&runtime.existing423.current_product_fingerprints===null&&runtime.existing423.current_receipt===null&&status.selected423.current_runtime_admission===null);
 ck("Unavailable315 preserved only as historical selection",status.unavailable315.selected===false&&status.unavailable315.original_object_authority===null&&status.unavailable315.accepted_module_key===null);
 ck("New source peer is explicit without borrowed old verdict",api.modules[8].independent_source_peer_index===input.new_full9_independent_source_peer&&api.modules[8].prior_source_peer_index==="ba0704e6a4753874bdb25183d57172836331408e"&&status.source_peer.new1bfc_peer===input.new_full9_independent_source_peer);

 const peer=parse(input.independent_supplier_peer);
 ck("Exact independent37 substitution peer binding",git(input.independent_supplier_peer.text)===input.new_full9_independent_source_peer&&peer.peer.checks===37&&peer.peer.correction_required===false&&peer.selected_source===delta.new_source&&peer.selected_api===delta.new_api&&peer.full_types===delta.new_types&&peer.unchanged_full_imported_audit===delta.unchanged_audit);
 ck("Independent source peer retains NULL runtime authority",peer.status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&peer.scope.current_runtime_admission===null&&peer.scope.frozen6_mutations===0&&peer.scope.frozen9_mutations===0);
 ck("No source proof creation, native, provider or ref actions",Object.values(input.actions).every(x=>x===0)&&runtime.executed===false);
 const descriptors=Object.fromEntries(Object.entries(built.documents).map(([k,v])=>[k,v.descriptor]));
 ck("Every inventory and API file link binds exact output bytes",same(inventory.full_api,descriptors.api)&&same(inventory.full_types,descriptors.types)&&same(inventory.full_imported_audits,descriptors.audits)&&same(inventory.import_closure,descriptors.closure)&&same(inventory.runtime_input_requirements,descriptors.runtimeInputs)&&same(inventory.dependency_status,descriptors.dependencyStatus)&&same(api.full_public_types,descriptors.types)&&same(api.exact_import_closure,descriptors.closure));
 return{schema:"p196-effective-nine-author-checks-v1",status:"PASS_SOURCE_ONLY_EFFECTIVE_SELECTION_RUNTIME_UNBOUND",check_count:checks.length,checks,scope:inventory.scope,source_selection:inventory.sources.map(x=>({module:x.module,source:x.source_git_blob,args:x.endpoints.map(e=>e.explicit_argument_count)})),source_substitution_peer:input.new_full9_independent_source_peer,runtime_authority_bound:false,original423_metadata_authenticated_by_root:true,original423_new_replay:false,actions:input.actions};
}
