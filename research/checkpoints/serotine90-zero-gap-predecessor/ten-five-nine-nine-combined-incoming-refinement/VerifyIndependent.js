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


function binders(h){
 let i=h.indexOf("\n")+1;const names=[];
 while(i<h.length){
  while(/\s/.test(h[i]||""))i++;
  if(h[i]!=="(")break;
  let j=i,depth=0;for(;j<h.length;j++){if(h[j]==="(")depth++;if(h[j]===")"&&--depth===0)break;}
  if(j===h.length)throw Error("unclosed binder");
  const body=h.slice(i+1,j),colon=body.indexOf(":");
  if(colon<0)throw Error("missing binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));i=j+1;
 }return names;
}

function same(a,b) {
 if(a===b)return true;
 if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;
 if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));
 const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
 return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));
}
function pythonFunctions(text) {
 const matches=Array.from(text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)),out={};
 for(let i=0;i<matches.length;i++)out[matches[i][1]]=text.slice(matches[i].index,i+1<matches.length?matches[i+1].index:text.length);
 return out;
}
function importsOf(text){return Array.from(text.matchAll(/^import ([A-Za-z0-9_.]+)/gm),m=>m[1]);}
function verifyCombinedTenIndependent(input) {
 const checks=[],details={};
 const check=(name,ok,evidence={})=>{if(!ok)throw Error(name+": "+JSON.stringify(evidence));checks.push({name,status:"PASS",...evidence});};
 const contains=(s,parts)=>parts.every(p=>s.includes(p));
 const count=(s,t)=>s.split(t).length-1;
 const F=input.files,src=k=>F[k].text;
 const C={};
 for(const n of input.constant_names)C[n]=literalAssignment(src("constants"),n);
 const M=JSON.parse(src("manifest")),S=JSON.parse(src("spec")),K=JSON.parse(src("contract"));
 const core=pythonFunctions(src("core")),admission=pythonFunctions(src("admission")),runner=pythonFunctions(src("runner"));
 const sourceIdentities=[];
 for(const [name,row]of Object.entries(F)){
  check("immutable_file_"+name,typeof row.text==="string"&&git(row.text)===row.pin,{git_blob:row.pin,utf8_bytes:utf8(row.text).length});
  sourceIdentities.push({name,git_blob:row.pin,utf8_bytes:utf8(row.text).length});
 }
 for(const [name,row]of Object.entries(input.authorities)){
  if(git(row.text)!==row.pin)throw Error("Historical authority hash mismatch "+name);
 }
 check("immutable_historical_authorities",true,{count:Object.keys(input.authorities).length});
 check("unbound_manifest_and_exact_scope",Object.keys(M).length===39&&M.base_commit===null&&
 M.expected_fresh_modules===10&&M.expected_fresh_replays===10&&M.expected_audited_endpoints===15&&
 M.expected_imported_project_modules===3&&M.expected_restored_project_modules===45&&
 M.expected_original_product_count===315&&M.expected_installed_file_count===316);
 const expectedArities=[13,10,10,12,9,9,23,10,10,6,11,23,10,10,8];
 check("ten_targets_fifteen_full_headers_174_arguments",C.APPLICATION_MODULES.length===10&&C.APPLICATION_AUDITS.length===15&&
 same(Object.values(C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),expectedArities)&&expectedArities.reduce((a,b)=>a+b,0)===174);
 const full=JSON.parse(src("fulltypes")),registry=JSON.parse(src("registry"));
 check("full_type_record_exact",same(full.ordered_modules,C.APPLICATION_MODULES)&&
 same(full.public_types,C.APPLICATION_PUBLIC_TYPES)&&same(full.result_types,C.APPLICATION_RESULT_TYPES)&&
 same(full.explicit_argument_counts,C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&
 full.total_explicit_arguments===174&&full.selected_full_audit_count===15&&full.source_declaration_delimiter===" := by");
 check("registry_full_ownership_exact",Object.keys(registry).length===1&&!!registry[C.APPLICATION_PROJECT]&&
 same(registry[C.APPLICATION_PROJECT].roots,C.APPLICATION_MODULES)&&same(registry[C.APPLICATION_PROJECT].modules,C.APPLICATION_MODULES)&&
 same(registry[C.APPLICATION_PROJECT].endpoints,C.APPLICATION_AUDITS)&&
 same(registry[C.APPLICATION_PROJECT].endpoint_modules,Object.fromEntries(C.APPLICATION_MODULES.flatMap(m=>C.APPLICATION_ENDPOINTS[m].map(e=>[e,m])))));
 const oldM=JSON.parse(input.six_manifest.text),expected=JSON.parse(JSON.stringify(oldM));
 expected.targets=C.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",
 source_git_blob:C.APPLICATION_BLOBS[m],source_checkpoint_path:C.APPLICATION_PACKET+"/"+m.split(".").at(-1)+".lean.txt",
 imports:C.APPLICATION_IMPORTS[m],endpoints:C.APPLICATION_ENDPOINTS[m]}));
 Object.assign(expected,{
 registry_path:"lean/registry.d/"+C.APPLICATION_PROJECT+".json",registry_key:C.APPLICATION_PROJECT,
 workflow_path:C.APPLICATION_WORKFLOW,endpoints:C.APPLICATION_AUDITS,imported_audit_inputs:C.APPLICATION_IMPORTED_AUDIT_INPUTS,
 audit_explicit_argument_counts:C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:C.APPLICATION_PUBLIC_TYPES,
 audit_result_types:C.APPLICATION_RESULT_TYPES,source_audit_declarations:C.APPLICATION_SOURCE_AUDITS,
 allowed_standard_imports:C.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:C.APPLICATION_FRESH_DEPENDENCIES,
 expected_fresh_modules:10,expected_fresh_replays:10,expected_audited_endpoints:15,
 restorer_source_git_blob:F.core.pin,
 source_peer_indexes:[...literalAssignment(src("core"),"SOURCE_PEER_INDEXES"),literalAssignment(src("core"),"SOURCE_REPAIR_PEER")]
 });
 const oldOwn="research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/target_constants.py";
 delete expected.authority_helper_blobs[oldOwn];
 expected.authority_helper_blobs[C.APPLICATION_PACKET+"/target_constants.py"]=F.constants.pin;
 check("all39_manifest_fields_reconstructed",same(M,expected),{field_count:39,
 inherited_unchanged:Object.keys(M).filter(k=>same(M[k],oldM[k]))});
 const wrong=input.pre_repair_manifest.text;
 const differing=Object.keys(JSON.parse(wrong).authority_helper_blobs).filter(k=>
 JSON.parse(wrong).authority_helper_blobs[k]!==M.authority_helper_blobs[k]);
 const badValue=JSON.parse(wrong).authority_helper_blobs[C.APPLICATION_PACKET+"/target_constants.py"];
 check("concrete_manifest_defect_repaired_exactly",differing.length===1&&differing[0]===C.APPLICATION_PACKET+"/target_constants.py"&&
 count(wrong,badValue)===1&&wrong.replace(badValue,F.constants.pin)===src("manifest")&&
 src("manifest").replace(F.constants.pin,badValue)===wrong,{before:input.pre_repair_manifest.pin,after:F.manifest.pin,old_constant_pin:badValue});
 const baseFunctions=pythonFunctions(input.authorities.reader.text);
 const inherited=Object.keys(core).filter(k=>core[k]===baseFunctions[k]);
 check("seventeen_inherited_core_functions_exact",Object.keys(core).length===20&&inherited.length===17&&
 same(Object.keys(core).filter(k=>!inherited.includes(k)).sort(),["expected_manifest","main","require_application_target_pins"].sort()),
 {inherited});
 for(const name of ["CONTINUATION_PRODUCER","CARRIER211"]){
  check("unchanged_"+name,same(literalAssignment(src("core"),name),literalAssignment(input.authorities.reader.text,name)));
 }
 check("immutable_reader_and_parent_bindings",literalAssignment(src("core"),"PARENT_HELPER_BLOB")===input.authorities.parent.pin&&
 S.reader_authority.git_blob===input.authorities.reader.pin&&S.reader_authority.target_git_blob===input.authorities.reader_constants.pin);
 check("pinned_current_core_constants_registry",same(S.current_core,{git_blob:F.core.pin,target_git_blob:F.constants.pin,registry_git_blob:F.registry.pin})&&
 literalAssignment(src("core"),"TARGET_CONSTANTS_BLOB")===F.constants.pin&&literalAssignment(src("core"),"REGISTRY_BLOB")===F.registry.pin);
 check("frozen_spec_embedded_byte_value",same(literalAssignment(src("admission"),"SPEC"),S));
 check("continuation_scope_exact",same(S.accepted_scope,{modules:45,products:315,installed_with_ledger:316,owners:24,actual_imports:3,genuine_ledger_bytes:7514})&&
 same(S.continuation_scope,{reused_compiled_modules:2,reused_compiled_products:14,remaining_build_modules:8,remaining_build_products:56,
 first_official_replays:10,source_audit_endpoints:15,imported_examples:15,imported_files:10,explicit_arguments:174,before_products:329,final_products:385}));
 const position=Object.fromEntries(C.APPLICATION_MODULES.map((m,i)=>[m,i])),oldClosure=new Set();
 const oldByModule=Object.fromEntries(Object.entries(input.old_sources).map(([m,v])=>[m,v]));
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);
 const im=C.APPLICATION_IMPORTS[m]||(oldByModule[m]&&importsOf(oldByModule[m].text));
 if(!im)throw Error("Missing actual imported source "+m);
 for(const d of im){if(["Std","Lean"].includes(d))continue;if(!position.hasOwnProperty(d))oldClosure.add(d);visit(d);}
 }
 for(const m of C.APPLICATION_MODULES)visit(m);
 check("actual_recursive_old_closure_three",same([...oldClosure].sort(),C.APPLICATION_IMPORTED_MODULES.slice().sort())&&oldClosure.size===3);
 check("fresh_topological_order",C.APPLICATION_MODULES.every(m=>C.APPLICATION_IMPORTS[m].filter(d=>position.hasOwnProperty(d)).every(d=>position[d]<position[m])));
 check("old_source_and_key_coverage",Object.entries(oldByModule).every(([m,row])=>git(row.text)===row.pin&&
 M.accepted_dependencies[m]===M.imported_dependencies[m])&&Object.keys(M.accepted_dependencies).length===45&&
 M.retained_not_imported_modules.length===42&&Object.keys(M.ownership_file_blobs).length===24&&Object.keys(M.authority_helper_blobs).length===12);
 const allAuditRows=[];
 for(const row of C.APPLICATION_IMPORTED_AUDIT_INPUTS){
  const raw=input.audits[row.git_blob];if(typeof raw!=="string"||git(raw)!==row.git_blob)throw Error("Audit byte identity "+row.module);
  if(importsOf(raw)[0]!==row.module)throw Error("Audit import "+row.module);
  if(Array.from(raw.matchAll(/^example\b/gm)).length!==row.endpoints.length)throw Error("Audit count "+row.module);
  for(const ep of row.endpoints){
   const header=C.APPLICATION_PUBLIC_TYPES[ep],example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
   const names=binders(header),short=ep.split(".").at(-1);
   if(count(raw,example+" := by")!==1||names.length!==C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep])throw Error("Full header/arity "+ep);
   const pos=raw.indexOf(example+" := by"),next=raw.indexOf("\nexample",pos+1),body=raw.slice(pos,next<0?raw.length:next);
   const compact=body.replace(/\s+/g," ");
   if(!compact.includes("exact "+short+" "+names.join(" "))&&!compact.includes("exact "+ep+" "+names.join(" ")))throw Error("Full argument application "+ep);
   allAuditRows.push({endpoint:ep,explicit_arguments:names.length,ordered_binders:names,audit_blob:row.git_blob});
  }
 }
 check("all_fifteen_complete_imported_examples",allAuditRows.length===15&&allAuditRows.reduce((n,r)=>n+r.explicit_arguments,0)===174,
 {files:C.APPLICATION_IMPORTED_AUDIT_INPUTS.length,total_arguments:174});
 details.audit_endpoints=allAuditRows;

 const carrier=JSON.parse(input.carrier_locator.text),P=S.future_carrier;
 check("actual218_transport_identity",P.source_commit===carrier.source_commit&&P.base_commit===carrier.base_commit&&
 P.run_id===carrier.run_id&&P.job_id===carrier.job_id&&P.run_attempt===1&&
 P.artifact.id===carrier.artifact.id&&P.artifact.bytes===carrier.artifact.size_in_bytes&&
 P.artifact.sha256===carrier.artifact.digest.replace(/^sha256:/,"")&&same(P.binding_pin,carrier.binding));
 check("full_actual218_inventory_and_nested_views",P.expected_bound_payloads===20482&&same(P.expected_missing,carrier.collector.missing)&&
 P.expected_missing.length===69&&same(P.expected_custody_errors,[])&&
 ["original215_view","original211_view","original208_view"].every(k=>P[k]===carrier[k])&&
 same(P.raw_receipt_pins,carrier.raw_receipt_pins));
 check("failed218_never_proof_authority",P.native_outcomes_required===false&&carrier.current_native_success_required===false&&
 carrier.current_native_success_observed===false&&S.reader_authority.native_success_required===false);
 const report=JSON.parse(input.raw215.text),projection={};
 for(const key of ["schema","status","source_commit","mode","base","toolchain",
 "verification_script_sha256","verification_support_sha256","allowed_axioms","requested_build_modules","requested_audit_projects","phases","errors"])projection[key]=report[key];
 projection.endpoint_audits=report.endpoint_audits||{};
 const reportPin={bytes:utf8(input.raw215.text).length,computed_git_blob:git(input.raw215.text),sha256:sha256Text(input.raw215.text)};
 check("actual_saved215_raw_report_exact",same(reportPin,S.report_review.raw_report_pin)&&reportPin.bytes===832939&&
 same(projection,S.report_review.observed_projection),{raw_pin:reportPin});
 check("original215_only_build_no_FIRST_or_source_audit_acceptance",report.status==="failed"&&report.phases.rules.status==="passed"&&
 report.phases.build.status==="failed"&&report.phases.build.returncode===1&&
 same(Object.keys(report.phases).sort(),["build","rules"])&&Object.keys(report.endpoint_audits||{}).length===0&&
 S.report_review.original_first_replays===0&&S.report_review.original_full_source_audits===0);
 check("exact_two_compilation_notices_and_retained_failure",S.selected_modules.length===2&&S.selected_modules.every(m=>
 report.phases.build.diagnostic_tail.includes("Built "+m))&&report.phases.build.diagnostic_tail.length===8000&&
 report.phases.build.diagnostic_tail.includes("IncomingCases.lean:199:42")&&
 report.phases.build.diagnostic_tail.includes("IncomingCases.lean:206:42")&&
 report.phases.build.diagnostic_tail.includes("sorryAx"));
 const buildPaths=m=>{const rel=m.replaceAll(".","/"),stem="lean/.lake/build/lib/lean/"+rel,ir="lean/.lake/build/ir/"+rel;
 return [stem+".olean",stem+".olean.hash",stem+".ilean",stem+".ilean.hash",stem+".trace",ir+".c",ir+".c.hash"];};
 const fullOriginal=S.original_modules.flatMap(buildPaths),parts=[...S.selected_product_paths,...S.rejected_partial_product_paths,...S.missing_original_products];
 check("original215_product_partition",S.original_modules.length===6&&fullOriginal.length===42&&
 same(S.selected_product_paths,S.selected_modules.flatMap(buildPaths))&&S.selected_product_paths.length===14&&
 S.rejected_partial_product_paths.length===1&&S.missing_original_products.length===27&&S.missing_original_receipts.length===2&&
 new Set(parts).size===42&&same(parts.slice().sort(),fullOriginal.slice().sort()));
 check("no_invented_original_product_bytes_or_keys",Object.values(S.report_review.selected_product_records).every(v=>v===null)&&
 Object.values(S.report_review.original_pending_module_keys).every(v=>v===null)&&
 same(Object.keys(S.report_review.selected_product_records).sort(),S.selected_product_paths.slice().sort())&&
 same(Object.keys(S.report_review.original_pending_module_keys),S.selected_modules)&&
 S.report_review.product_record_authority==="DERIVE_ONLY_FROM_EXACT_PINNED_ORIGINAL215_BINDING_AND_ACTUAL_MEMBER_BYTES"&&
 S.report_review.pending_key_authority==="DERIVE_ONLY_FROM_THE_SAME_ORIGINAL_OLEAN_AND_TRACE_WITHOUT_LEDGER_INSERTION");
 const RP=literalAssignment(src("runner"),"PINS");
 check("runner_and_frontend_exact_current_pins",same(RP,{"restore_inputs.py":F.core.pin,"admit_compiled215.py":F.admission.pin,"target_constants.py":F.constants.pin})&&
 same(literalAssignment(src("preflight"),"extra_pins"),{"admit_compiled215.py":F.admission.pin,"resume_compiled215.py":F.runner.pin})&&
 src("checker").includes('== "'+F.runner.pin+'"')&&src("collector").includes('== "'+F.admission.pin+'"'));
 check("one_authentication_context_pipeline",count(runner.main,"load_context(")===1&&count(runner.load_context,"admission.read_future_carrier(")===1&&
 count(runner.load_context,"admission.validate_original215(")===1&&count(runner.main,"c.main(")===1&&
 contains(runner.main,['"prepare_restore_admit"','verified_context=context','after_native=False','context.update({"intake": accepted_intake, "intake_raw": accepted_intake_raw})'])&&
 !runner.validate_preparation.includes("load_context(")&&!runner.validate_restore_receipt.includes("load_context("));
 check("context_identity_source_and_path_guards",contains(core.main,[
 'verified_context["current"].main is main','verified_context["root"] == root and verified_context["tmp"] == tmp',
 'verified_context["manifest"] == manifest','verified_context["manifest_raw"] == manifest_raw',
 'verified_context["pinned_admission_git_blob"]','admission.SPEC["current_core"]["git_blob"] == git_blob(runner_raw)',
 'bundle["checkout"] == root and bundle["inner211"] == carrier','bundle["inner208"] ==',
 'len(selected) == 45','validated["ledger_raw"] == parent["ledger_raw"]',
 'check_pin(parent["ledger_raw"], CONTINUATION_PRODUCER["ledger_pin"]']));
 check("normal315_restore_source_guards_preserved",contains(core.main,[
 "require_application_target_pins()","require_continuation_producer_pins()","authorities = load_authorities(root)",
 "parser = load_pinned_parser(root)","manifest == expected_manifest(git_blob(runner_raw), base)",
 "regular_bytes(root, target[\"source_checkpoint_path\"]) == data","require_application_audit_contract(manifest, module, data)",
 'text.count(header + " := by") == 1','require(len(install) == 315','require(len(install) == 316',
 'require(len(target_products) == 70','not safe_path(root, name).exists()','installed_file_fingerprint(root, name)']));
 const order=[runner.main.indexOf("context = load_context("),runner.main.indexOf("prepared = expected_preparation("),
 runner.main.indexOf("c.main("),runner.main.indexOf("a.check_current_restore("),runner.main.indexOf("a.validate_copy_plan("),
 runner.main.indexOf("old.install_exact("),runner.main.indexOf("a.snapshot_preservation(")];
 check("prepare_restore_admit_order_and_normal_receipts",order.every((v,i)=>v>=0&&(i===0||v>order[i-1]))&&
 contains(runner.main,['c.write_receipt(prepare_path, prepared)','c.write_receipt(receipt_path, receipt)',
 '"ledger_entries_synthesized": 0, "source_overwrites": 0','plan["ledger_write_permitted"] is plan["source_write_permitted"] is False']));
 check("fresh_after_authentication_not_serialized_trust",contains(runner.main,[
 'after_native=mode == "after"'])&&contains(runner.validate_resume,[
 'context = load_context(root, tmp, current_core=current_core, after_native=after)','expected = completion_result(context, receipt, raw)','assert final == expected'])&&
 src("checker").includes("resume.validate_resume(root, tmp, after=True, current_core=t)")&&
 !/pickle|marshal|joblib/.test(src("runner")+src("admission")));
 check("explicit_before_after_ledger_phase",contains(admission.check_current_restore,[
 "after_native=False",'require(isinstance(after_native, bool)','if not after_native:','ledger_raw == validated["ledger_raw"]',
 'current_ledger == {**validated["ledger"], **new_keys}','len(new_keys) == 10',
 'validated["receipt"]["original_pending_module_keys"].items()']));
 check("actual_current315_stat_and_source_checks",contains(admission.check_current_restore,[
 'len(current_intake["installed_dependency_fingerprints"]) == 315',
 'old.installed_file_fingerprint(root, name) == fingerprint',
 'validated["original_install_records"][name]','current.check_record(current.regular_bytes(root, name), identity',
 'Current instruction absence changed','Current complete manifest is not bound','Current protected-source coverage is incomplete']));
 check("exact14_admission_and_partial_rejection",contains(admission.validate_copy_plan,[
 'len(validated["selected_products"]) == 14','old.LEDGER not in validated["selected_products"]',
 'SPEC["rejected_partial_product_paths"]','"ledger_write_permitted": False, "source_write_permitted": False',
 '"first_replays_pending": list(SPEC["modules"])'])&&
 contains(runner.main,['assert len(plan["files"]) == 14','assert name != old.LEDGER','old.install_exact(root, name, raw)']));
 check("complete_carrier_and_all_nested_inventory_validation",contains(admission.read_future_carrier,[
 "_read_bound_directory(","t.read_carried_completed_continuation(",
 'for name, pin in original_binding["files"].items():','for name, pin in original211_binding["files"].items():',
 'binding["files"][prefix + name] == pin','original_binding["files"][prefix211 + name] == pin',
 'inner208 == directory / p["original208_view"].rstrip("/")'])&&
 count(admission.read_future_carrier,"_read_bound_directory(")===2);
 check("canonical10_FIRST15_source_audits_and_385_products",contains(admission.validate_canonical_completion,[
 'replay["module_count"] == replay["requested_replay_count"] == 10',
 'replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0',
 'report["phases"]["axioms"]["endpoint_entries_checked"] == 15',
 'len(remaining) == 8','len(after["final_product_records"]) == 385',
 'current.APPLICATION_ACCEPTED_MODULES + SPEC["selected_modules"]',
 '"remaining_build_authority": "ALL56_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER"'])&&
 !admission.validate_canonical_completion.includes("require(all("));
 check("exact_token_no_accepted_or_reused_recompilation",contains(admission.validate_canonical_completion,[
 'r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])"',
 '("Built ", "Rebuilt ", "Building ", "Compiling ")','require(not repeated']));
 check("collector_all218_exact_nested_history",contains(src("collector"),[
 'carrier_prefix = "original/compiled215-carrier/"','for name in sorted(set(original_files) | {"artifact-bindings.json"}):',
 't.check_pin(original_raw, carrier_spec["binding_pin"]','copied.get(carrier_prefix + name) != identity',
 'for name, identity in consumed.get("continuation202", {}).items():','"original215": carrier_prefix + carrier_spec["original215_view"]',
 '"original211": carrier_prefix + carrier_spec["original211_view"]','"continuation202": prefix',
 'if custody_errors:','raise RuntimeError("Consumed original authority was not retained exactly']));
 check("collector_failure_receipt_and_all_current_products",contains(src("collector"),[
 '*[row["module"] for row in manifest["targets"]]','*manifest["accepted_dependencies"]',
 '"compiled-prefix-preparation.json", "compiled-prefix-intake.json", "compiled-prefix-after.json"',
 'failure_path.exists() or failure_path.is_symlink()','copy(failure_path, failure_name)',
 'if not source.is_file() or source.is_symlink():','assert destination.is_file() and not destination.is_symlink()']));
 check("raw_data_exports_remain_bounded_lossless",contains(src("collector"),[
 'assert len(raw) <= 512 * 1024','<= 1024 * 1024','chunk_size = 49152',
 'base64.b64encode(chunk).decode("ascii")','"json_reserialization": False','"mathematical_acceptance_claim": False',
 'assert len(future_raw) == 832939','assert len(future_chunks) == 17'])&&
 count(src("collector"),'for name in export_names:')===1&&
 count(src("collector"),'"schema": "p196-original215-selected-raw-base64-chunk-v1"')===1);
 check("checker_preserves315_and14_before329_final385",contains(src("checker"),[
 'resumed["original_compiled_modules"] == 2','resumed["original_compiled_products_unchanged"] == 14',
 'resumed["accepted_products_unchanged"] == 315','resumed["preserved_before_native_products"] == 329',
 'resumed["current_final_products"] == 385','resumed["new_first_replays"] == 10',
 'resumed["unexpected_original_compilations"] == []','len(intake["target_products_absent"]) == len(target_products) == 70',
 'len(intake["installed_original_files"]) == 316']));
 check("checker_genuine7514_plus_exact10_actual_keys",contains(src("checker"),[
 'assert len(original_raw) == 7514','assert t.FOUNDATION not in original_ledger',
 'assert ledger == {**original_ledger, **new_keys}','and len(new_keys) == 10',
 '== key == ledger[module]','assert t.observed_ledger_membership(ledger) == membership']));
 check("checker_complete_imported_outputs_no_additional_products",contains(src("checker"),[
 'full_audits["full_example_count"] == 15 and len(full_audits["results"]) == 10','for ordinal in range(10)',
 'fingerprints == full_audits["all385_product_fingerprints_before"] == full_audits["all385_product_fingerprints_after"]',
 'outcome["command"] == ["lake", "env", "lean", str(audit_work / local_name)]',
 'text.count(header + " := by") == 1','outcome["returncode"] == 0']));
 check("complete_acceptance_then_bounded_compact_stdout",contains(src("checker"),[
 'write_text(json.dumps(result, indent=2) + "\\n")',
 '"schema": "COMPACT_ACCEPTANCE_COMBINED10599_TEN_TARGETS_V1"',
 'len(compact_stdout.encode("utf-8")) < 200000','"computed_git_blob": t.git_blob(raw_receipt)',
 '"explicit_argument_total": 174','"fresh_module_count": 10','"audited_endpoint_count": 15']));
 check("preflight_direct_clean_parent_and_exact_fresh_paths",contains(src("preflight"),[
 'git("rev-parse", "HEAD^") == os.environ["EXPECTED_PARENT"] == base',
 'active == expected','for name in expected:','base + ":" + name',
 'git("diff", "--name-status", base, "HEAD", "--", name).split("\\t", 1)[0] == "A"',
 'not name.endswith(".lean")','"tools/verify.py", "tools/lean_source.py"']));
 check("preflight_full_types_helpers_and_pins",contains(src("preflight"),[
 'assert len(manifest) == 39','assert len(manifest["source_peer_indexes"]) == 7',
 'assert len(t.APPLICATION_AUTHORITY_HELPERS) == 12','assert len(t.APPLICATION_OWNER_PINS) == 24',
 'ast.parse(path.read_text(), filename=str(path))','"admit_compiled215.py", "resume_compiled215.py"',
 'text.count(header + " := by") == 1']));
 check("imported_runner_preserves385_and_ledger",contains(src("imported"),[
 'assert len(before) == 385','assert after == before',
 't.regular_bytes(root,t.LEDGER) == ledger_before','"accepted_input_compilations":0, "kernel_replay_invocations":0',
 'command = ["lake", "env", "lean", str(local)]','assert {path.name for path in work.iterdir()} == expected_files']));
 check("imported_runner_exact_full15_and_900_60_deadlines",contains(src("imported"),[
 'assert len(inputs) == 10','== [13,10,10,12,9,9,23,10,10,6,11,23,10,10,8]',
 '== 174','limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60',
 'timeout=min(limits["audit_file_wall_seconds"], remaining)','assert time.monotonic() <= audit_deadline',
 '"ALL_FIFTEEN_FULL_IMPORTED_EXAMPLES_PASSED"','source.count(header + " := by") == 1']));
 details.immutable_files=sourceIdentities;
 details.manifest={field_count:39,base:null,initial_defect:input.pre_repair_manifest.pin,selected:F.manifest.pin,exact_expected:true};
 details.old_closure=[...oldClosure].sort();
 details.source_only_limits={python_execution:0,lean_execution:0,native_runs:0,provider_requests:0,archive_acquisitions:0,
 binary_intake:0,ref_mutations:0,raw215_saved_text_read:true,physical_carrier_intake_remains_runtime_obligation:true,
 runtime_under_300_seconds_not_claimed:true,ast_execution_not_claimed:true};

 const sourceBindings=[];
 for(const module of C.APPLICATION_MODULES){
  const source=input.source_texts[module];
  if(typeof source!=="string"||git(source)!==C.APPLICATION_BLOBS[module])throw Error("Fresh source identity "+module);
  if(!same(importsOf(source),C.APPLICATION_IMPORTS[module]))throw Error("Fresh source imports "+module);
  const prints=Array.from(source.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1].startsWith(module+".")?m[1]:module+"."+m[1]);
  if(!same(prints,C.APPLICATION_SOURCE_AUDITS[module]))throw Error("Fresh source axiom declarations "+module);
  for(const endpoint of C.APPLICATION_ENDPOINTS[module]){
   const n=count(source,C.APPLICATION_PUBLIC_TYPES[endpoint]+" := by");
   if(n!==1)throw Error("Fresh full public header/result boundary "+endpoint);
   sourceBindings.push({module,source_git_blob:C.APPLICATION_BLOBS[module],endpoint,full_source_header_count:n});
  }
 }
 check("all_ten_actual_source_imports_and_fifteen_full_declarations",sourceBindings.length===15,{sources:10,endpoints:15});
 details.source_bindings=sourceBindings;
 const frontendJournal=JSON.parse(input.frontend_inverse.text),frontendResults=[];
 for(const file of frontendJournal.files){
  if(git(file.before)!==file.baseline_git_blob||git(file.after)!==file.selected_git_blob)throw Error("Frontend inverse endpoints "+file.filename);
  let text=file.before,positions=0;
  for(const stage of file.stages){
   if(git(text)!==stage.before_git_blob)throw Error("Frontend before-stage identity");
   const spans=stage.spans.slice().sort((a,b)=>a.offset-b.offset);let end=-1;
   for(const z of spans){if(z.offset<end||text.slice(z.offset,z.offset+z.before.length)!==z.before)throw Error("Frontend span");end=z.offset+z.before.length;}
   const before=text;
   for(const z of spans.slice().reverse())text=text.slice(0,z.offset)+z.after+text.slice(z.offset+z.before.length);
   if(git(text)!==stage.after_git_blob)throw Error("Frontend after-stage identity");
   let delta=0;const rev=spans.map(z=>{const v={offset:z.offset+delta,before:z.after,after:z.before};delta+=z.after.length-z.before.length;return v;});
   let back=text;for(const z of rev.reverse()){if(back.slice(z.offset,z.offset+z.before.length)!==z.before)throw Error("Frontend inverse span");back=back.slice(0,z.offset)+z.after+back.slice(z.offset+z.before.length);}
   if(back!==before)throw Error("Frontend whole inverse");positions+=spans.length;
  }
  const selected=file.filename==="preflight.py"?src("preflight"):src("imported");
  if(text!==file.after||text!==selected)throw Error("Selected frontend full file");
  frontendResults.push({file:file.filename,baseline:file.baseline_git_blob,selected:file.selected_git_blob,stages:file.stages.length,positions,forward_exact:true,inverse_exact:true});
 }
 check("two_full_frontend_inverses18_stages20_positions",frontendResults.length===2&&frontendResults.reduce((n,r)=>n+r.stages,0)===18&&frontendResults.reduce((n,r)=>n+r.positions,0)===20);
 details.frontend_inverses=frontendResults;

 const fileKeys={"restore_inputs.py":"core","target_constants.py":"constants","candidate-inputs.json":"manifest",
 "admit_compiled215.py":"admission","resume_compiled215.py":"runner","check.py":"checker","collect_evidence.py":"collector",
 "compiled215-admission-spec.json":"spec","registry.json":"registry","preflight.py":"preflight",
 "run_imported_audits.py":"imported","workflow.yml":"workflow","target-and-admission-contract.json":"finalContract","full-literal-types.json":"fulltypes"};
 function fullJournal(j){
  const rows=[];
  for(const f of j.files){
   let x=f.baseline;if(git(x)!==f.before_git_blob||utf8(x).length!==f.before_utf8_bytes)throw Error("Baseline "+f.name);
   const steps=[];
   for(const [i,s]of f.stages.entries()){
    if(git(x)!==s.before_git_blob||s.positions.length!==s.occurrences)throw Error("Stage entry "+f.name);
    const pos=s.positions.slice().sort((a,b)=>a-b);
    if(pos.some((v,k)=>!Number.isSafeInteger(v)||v<0||(k&&v<pos[k-1]+s.old.length)||x.slice(v,v+s.old.length)!==s.old))throw Error("Exact position "+f.name);
    const before=x;for(const v of pos.slice().reverse())x=x.slice(0,v)+s.new+x.slice(v+s.old.length);
    if(git(x)!==s.after_git_blob)throw Error("Forward identity "+f.name);
    let reverse=x;for(const v of pos.map((v,k)=>v+k*(s.new.length-s.old.length)).reverse()){
     if(reverse.slice(v,v+s.new.length)!==s.new)throw Error("Inverse position");
     reverse=reverse.slice(0,v)+s.old+reverse.slice(v+s.new.length);
    }
    if(reverse!==before)throw Error("Inverse exactness "+f.name);
    steps.push({ordinal:i+1,label:s.label,positions:pos.length,before:s.before_git_blob,after:s.after_git_blob,forward:true,inverse:true});
   }
   if(x!==f.selected||x!==src(fileKeys[f.name])||git(x)!==f.after_git_blob||utf8(x).length!==f.after_utf8_bytes)throw Error("Selected full file "+f.name);
   rows.push({file:f.name,baseline:f.before_git_blob,selected:f.after_git_blob,stages:steps,whole_forward:true,whole_inverse:true});
  }return {files:rows,total_stages:rows.reduce((n,r)=>n+r.stages.length,0),total_positions:rows.reduce((n,r)=>n+r.stages.reduce((v,s)=>v+s.positions,0),0)};
 }
 const journal=fullJournal(JSON.parse(input.full_inverse.text));
 check("twelve_whole_inverses303_stages383_positions",journal.files.length===12&&journal.total_stages===303&&journal.total_positions===383);
 details.complete_inverses=journal;
 const metadata=fullJournal(JSON.parse(input.metadata_inverse.text));
 check("two_metadata_whole_inverses14_stages14_positions",metadata.files.length===2&&metadata.total_stages===14&&metadata.total_positions===14);
 details.metadata_inverses=metadata;
 const finalContract=JSON.parse(src("finalContract"));
 check("final_contract_all_selected_pins",same(finalContract.selected_target_files,{
 restore_inputs:F.core.pin,target_constants:F.constants.pin,registry:F.registry.pin,null_manifest:F.manifest.pin,
 full_literal_types:F.fulltypes.pin,admission:F.admission.pin,resume:F.runner.pin,admission_spec:F.spec.pin,
 preflight:F.preflight.pin,checker:F.checker.pin,collector:F.collector.pin,imported_runner:F.imported.pin,workflow_copy:F.workflow.pin})&&
 finalContract.base_commit===null);
 check("frontend_lineage_and_immediate_baselines_distinguished",
 finalContract.companion_interface.preflight_baseline==="748f69e5923c3d3108636caa1015011b24c9479d"&&
 finalContract.companion_interface.imported_runner_baseline==="5b59ead48cddd445bb50a5d5c42e869a287dc7a4"&&
 same(finalContract.companion_interface.immediate_frontend_baselines,{
 preflight:"2fada3497092f8cfb645bc043c42b32eeb72dab3",imported_runner:"f2377f8ef19ad161b5e332ddc75884492a877503"}));
 const W=src("workflow"),match=/pins=(\{[^\n]+\})/.exec(W);
 check("workflow_all_six_companion_pins",!!match&&same(JSON.parse(match[1]),{
 "preflight.py":F.preflight.pin,"check.py":F.checker.pin,"collect_evidence.py":F.collector.pin,
 "run_imported_audits.py":F.imported.pin,"admit_compiled215.py":F.admission.pin,"resume_compiled215.py":F.runner.pin}));
 check("workflow_owned_branch_read_only_serial",contains(W,["branches: [research/serotine90-zero-gap-predecessor-20261224]",
 "contents: read","actions: read","cancel-in-progress: false",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"']));
 check("workflow_one_exact218_acquisition",count(W,"uses: actions/download-artifact@v4")===1&&contains(W,[
 "17898011368,51910873293,160495629929,1","5f1175fbb7bab78a6f8c0b3e811119cfe7e98340","repository: taco-jpg/p196-algorithm",
 "path: $"+"{{ runner.temp }}/"+P.directory_name,"carrier['native_outcomes_required'] is False"]));
 const prepare="timeout 300 python3 -B "+C.APPLICATION_PACKET+"/resume_compiled215.py prepare_restore_admit",
 after="timeout 300 python3 -B "+C.APPLICATION_PACKET+"/resume_compiled215.py after",
 imp="timeout 900 python3 -B "+C.APPLICATION_PACKET+"/run_imported_audits.py",native="timeout 1800 python3 -B tools/verify.py --changed";
 check("workflow_single_restore_process_and_fresh_after_order",count(W,prepare)===1&&count(W,after)===1&&
 W.indexOf(prepare)<W.indexOf(native)&&W.indexOf(native)<W.indexOf(after)&&W.indexOf(after)<W.indexOf(imp)&&W.indexOf(imp)<W.indexOf("/check.py\n"));
 check("workflow_frozen_resource_limits",same(M.resource_limits,oldM.resource_limits)&&
 count(W,"ulimit -v 8388608")===4&&count(W,"ulimit -t 300")===2&&W.includes("timeout-minutes: 60")&&
 M.resource_limits.restore_wall_seconds===300&&M.resource_limits.native_wall_seconds===1800&&M.resource_limits.native_cpu_seconds===1800&&
 M.resource_limits.virtual_memory_kib===8388608&&M.resource_limits.imported_audit_wall_seconds===900&&M.resource_limits.audit_file_wall_seconds===60&&!W.includes("ulimit -s"));
 check("workflow_canonical_and_always_evidence_paths",count(W,"tools/verify.py --changed")===1&&!/\blake\s+build\b/.test(W)&&
 W.includes("set -o pipefail")&&count(W,"if: always()")===2&&W.includes("include-hidden-files: true")&&W.includes("if-no-files-found: error"));
 check("workflow_isolated_host_and_guarded_installer",contains(W,["RUNNER_ENVIRONMENT')=='github-hosted'",
 "RUNNER_OS')=='Linux'","usage.free>=8*1024**3","curl --fail --show-error --location --retry 3 --retry-all-errors",
 'test -x "$HOME/.elan/bin/lake"','test -x "$HOME/.elan/bin/lean"'])&&
 W.indexOf("Require isolated GitHub-hosted storage")<W.indexOf("uses: actions/download-artifact@v4"));
 const exported=new Set(["__file__","__name__",...Object.keys(C),
 ...Array.from(src("core").matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm),m=>m[1])]);
 for(const m of src("core").matchAll(/for _name in \(([\s\S]*?)\):/g))for(const n of m[1].matchAll(/"([A-Za-z_]\w*)"/g))exported.add(n[1]);
 const direct=[...new Set(["preflight","checker","collector","imported"].flatMap(k=>Array.from(src(k).matchAll(/\bt\.([A-Za-z_]\w*)/g),m=>m[1])))].sort();
 check("all67_direct_current_CORE_apis_resolve",direct.length===67&&direct.every(n=>exported.has(n)),{names:direct});
 const init=/state = \{([\s\S]*?)\n    \}/.exec(core.main),assigned=new Set(Array.from(core.main.matchAll(/state\["([^"]+)"\]\s*=/g),m=>m[1]));
 if(init)for(const m of init[1].matchAll(/"([^"]+)"\s*:/g))assigned.add(m[1]);
 const fields=[...new Set(Array.from(src("checker").matchAll(/\bintake\["([^"]+)"\]/g),m=>m[1]))].sort();
 check("all37_final_intake_fields_emitted",fields.length===37&&fields.every(n=>assigned.has(n)),{fields});
 details.workflow={pin:F.workflow.pin,physical_acquisitions:1,same_process_restore:true,fresh_after_authentication:true};
 details.author_reproduction=input.author_reproduction;
 details.frontend_author_reproduction=input.frontend_author_reproduction;

 return {schema:"p196-combined10599-independent-static-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,details};
}
