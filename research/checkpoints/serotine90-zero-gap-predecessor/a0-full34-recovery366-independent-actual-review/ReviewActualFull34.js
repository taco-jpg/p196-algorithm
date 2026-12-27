/* Independent actual-data review. No I/O, Lean, archive access, LOG decoding, or author-verifier invocation.
   Invoke only after Root supplies all four complete genuine output wrappers and their expected identities. */
function reviewA0Full34IndependentOriginals(I,U){
 const checks=[];
 const require=(v,m)=>{if(!v)throw Error("Independent full34: "+m);checks.push(m);};
 const obj=v=>v!==null&&typeof v==="object"&&!Array.isArray(v);
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const same=(a,b,m)=>require(U.equalLosslessValues(a,b),m);
 const keys=(o,ks,m)=>{require(obj(o),m+" object");same(Object.keys(o).sort(),[...ks].sort(),m+" exact fields");};
 const pin=r=>{
   require(obj(r),"Complete identity object");
   const ns=["bytes","size"].filter(k=>own(r,k)).map(k=>r[k]);
   const gs=["git_blob","computed_git_blob"].filter(k=>own(r,k)).map(k=>r[k]);
   require(ns.length>0&&ns.every(x=>Number.isSafeInteger(x)&&x>=0&&x===ns[0]),"Exact consistent byte length");
   require(gs.length>0&&gs.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===gs[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"Exact consistent Git/SHA identity");
   return{bytes:ns[0],computed_git_blob:gs[0],sha256:r.sha256};
 };
 const id=b=>U.rawIdentity(b),utf8=t=>U.utf8Encode(t,33554432);
 const bound=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
 const authenticateText=(x,label)=>{require(obj(x)&&typeof x.body==="string",label+" complete raw text");bound(id(utf8(x.body)),x.record,label+" complete identity");return x.body;};
 const authored=(x,label)=>JSON.parse(authenticateText(x,label));
 const original=(x,label)=>U.parseLosslessJSON(authenticateText(x,label)).value;
 const lex=x=>{
   if(typeof x==="number"){require(Number.isSafeInteger(x)&&!Object.is(x,-0),"Unrounded integer");return String(x);}
   require(obj(x)&&typeof x[U.NUMBER_TAG]==="string"&&typeof x.source==="string","Lossless exact numeric token");return x.source;
 };
 const ratio=x=>{
   const t=lex(x),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(t);
   require(m&&t.length<=128,"Bounded original decimal");
   const power=Number(m[4]||0)-(m[3]||"").length;
   require(Number.isSafeInteger(power)&&Math.abs(power)<=128,"Bounded exact decimal exponent");
   let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;
   return power>=0?[n*10n**BigInt(power),1n]:[n,10n**BigInt(-power)];
 };
 const cmp=(a,b)=>{const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0;};
 const fp=(r,label,max=536870912)=>{
   keys(r,["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"],label+" complete fingerprint");
   pin(r);require(r.bytes===r.size&&r.bytes<=max&&Number.isSafeInteger(r.mode)&&(r.mode&0o170000)===0o100000,label+" regular bounded file");
   for(const k of["device","inode","mtime_ns","ctime_ns","links"])require(/^\d+$/.test(lex(r[k])),label+" exact "+k);
 };
 const reconstruct=(x,expected,label)=>{
   require(obj(x),label+" raw wrapper");bound(x.record,expected,label+" external identity");
   const p=pin(expected);require(p.bytes<=16777216,label+" bounded recovery");let b;
   if(own(x,"base64")){require(!own(x,"parts"),label+" unambiguous encoding");b=U.decodeCanonicalBase64(x.base64);}
   else{
     require(Array.isArray(x.parts)&&x.parts.length<=512,label+" bounded complete parts");
     require(p.bytes===0?x.parts.length===0:x.parts.length>0,label+" empty convention");
     b=new Uint8Array(p.bytes);let at=0;
     for(const part of x.parts){
       require(part.offset===at,label+" contiguous byte offset");
       const piece=U.decodeCanonicalBase64(part.base64);bound(id(piece),part.record,label+" complete part identity");
       require(piece.length>0&&piece.length<=32768&&at+piece.length<=p.bytes,label+" bounded part");
       b.set(piece,at);at+=piece.length;
     }
     require(at===p.bytes,label+" complete final offset");
   }
   bound(id(b),p,label+" whole original bytes");return b;
 };
 require(I&&I.schema==="p196-a0-full34-independent-actual-input-v1","Exact independent input schema");
 require(I.status==="GENUINE_ROOT_SUPPLIED_CURRENT_ORIGINALS","No source-only or synthetic invocation");
 const IF=authored(I.prepared_interface,"Frozen independent interface");
 require(pin(I.prepared_interface.record).computed_git_blob==="a75f2cacf860fcffd91b66f62066532f21dfd1ef","Literal prepared source-only interface");
 require(IF.native_success_members.length===49&&IF.separate_binding_members.length===2,"Independent exact49+2 interface");
 authenticateText(I.utility,"Literal byte utility");
 require(pin(I.utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Pinned utility");
 keys(I.operations,["author_actual_verifier_replays","host_actual_verifier_replays","native_log_protocol_decoder_invocations","binding_log_protocol_decoder_invocations","historical_actual_suite_replays","provider_requests","original_log_requests","archive_requests","native_runs","ref_changes","synthetic_actual_fixtures"],"Forbidden action declarations");
 require(Object.values(I.operations).every(x=>x===0),"No author/decoder/proof/native/provider repetition");
 const fixed={
  native_scope:"59c84b3332703973dd03c252a837763a04d724b5",
  native_controller:"ca84f90bdde5de381222acac8453315bcfb59194",
  native_engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
  parent_helper:"23dae717b3a191fb3300581373dd86eb1bbe8087",
  native_actual_verifier:"1e7866cc90777211e2b192cf1bb18a13e2f89d92",
  native_output_contract:"e2784ed546d969684e9a03f9df41c20d7f0bc8cc",
  host_actual_verifier:"44300d2c93eb7dbad8852ffa8877208da2c7dbc8",
  host_control_index:"a7eba853614b53e3aadd3cc379b3d9b90b7a6a52",
  host_source:"0df9eed1c7f2bbc55cb9832428393ec73e3f04b5",
  host_spec:"d14f6b9ce07ea7ba746e2f19c42df4a81faea2a9",
  host_selector:"9e9fad5d16550a8e980ab5395d53efceacc72656",
  host_workflow:"c81ac8ca066b4b1da45c2f3b5ac6b88802bf1675",
  native_binding_template:"b6f83064ce2be3a83d30e62a45926e4b3bd17ad2",
  accepted_parent_root:"3d16ce659a013504553e4b594dd2531a136f3ecd",
  accepted_parent_peer:"af055d51611849b9d1dc484f0ca585973eaf4b85",
  residue_source:"f300419aeda62c07dac7aaec598aebd7897e952c",
  residue_audit:"c1a39fff0bbc0445ca7d69decc592a274164fc7c",
  palindromic_source:"dee81bee919345cb92bc17c129df1615dbae535a",
  palindromic_audit:"74b1a4f33d2ebc0e70a9b82c5b8750a26f9278fa"
 };
 keys(I.source_authority,Object.keys(fixed),"Complete selected source closure");
 for(const[k,g]of Object.entries(fixed)){
   authenticateText(I.source_authority[k],"Selected "+k);
   require(pin(I.source_authority[k].record).computed_git_blob===g,"Frozen "+k+" selection");
 }
 const scope=JSON.parse(I.source_authority.native_scope.body),hs=JSON.parse(I.source_authority.host_spec.body);
 const targets=scope.targets;
 require(targets.length===2&&scope.counts.explicit_arguments===34&&scope.counts.native_stages===6,"Exact two full17 consumers");
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative native1200 group");
 require(scope.native_prior_debits.wall_seconds===0&&scope.native_prior_debits.cpu_seconds===0,"Zero new-cohort prior debit");
 require(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true,"Unchanged strict recorded native limits");
 same(targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[17],[17]],"Literal two full17 statements");
 const sourceKeys=[["residue_source","residue_audit"],["palindromic_source","palindromic_audit"]];
 for(const[i,row]of targets.entries()){
   const source=I.source_authority[sourceKeys[i][0]],audit=I.source_authority[sourceKeys[i][1]],statement=row.full_statements[0];
   bound(source.record,row.source,"Exact source "+row.module);bound(audit.record,row.audit,"Exact audit "+row.module);
   require(source.body.includes(statement.public_header+" := by\n"),"Full literal public17 header "+row.module);
   require(audit.body.includes(statement.full_header+statement.header_delimiter)&&audit.body.includes(statement.full_call),"Complete imported17 header/call "+row.module);
   same(statement.argument_names,["t","L","m","d","e","ht","hm","hfit","hcan","hc","hfirst","hpal","hp","he","hce","hsource","hwide"],"Every original caller retained "+row.module);
   const imports=[...source.body.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
   same(imports,row.imports,"Literal direct import list "+row.module);
   const split=statement.endpoint.lastIndexOf("."),ns=statement.endpoint.slice(0,split),short=statement.endpoint.slice(split+1);
   require(source.body.includes("namespace "+ns+"\n")&&source.body.includes("#print axioms "+short+"\n")&&source.body.includes("end "+ns)&&audit.body.includes("#print axioms "+statement.endpoint),"Source namespace and qualified imported axiom queries "+row.module);
 }
 require(targets[1].imports.includes(targets[0].module),"Second current consumer uses first current object");
 keys(I.originals,["native_input","native_result","host_input","host_result"],"Four complete Root wrappers");
 keys(I.expected_wrapper_records,Object.keys(I.originals),"Four separately supplied expected wrapper records");
 for(const k of Object.keys(I.originals))bound(I.originals[k].record,I.expected_wrapper_records[k],"Root-supplied wrapper "+k);
 const NI=authored(I.originals.native_input,"Root native input"),NR=authored(I.originals.native_result,"Root native result");
 const HI=authored(I.originals.host_input,"Root host input"),HR=authored(I.originals.host_result,"Root host result");
 require(NI.schema==="p196-a0-full34-actual-input-v1","Literal native input schema");
 const e=NI.external_expected;
 keys(I.expected_execution,["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"],"Expected current execution");
 require(I.expected_execution.terminal_outcome==="SUCCESS"&&I.expected_execution.attempt===1,"Only genuine full-success review");
 const ek=["source_commit","base_commit","run_id","job_id","attempt"];
 for(const k of ek)for(const [label,x]of[["native external",e],["native result",NR.execution],["host input",HI.execution],["host result",HR.execution]])same(x[k],I.expected_execution[k],label+" current "+k);
 require(e.terminal_outcome==="SUCCESS"&&HI.execution.terminal_outcome==="SUCCESS"&&HR.execution.terminal_outcome==="SUCCESS","Terminal success in all external bindings");
 require(e.run_id!==52080664428&&e.job_id!==161036356606&&e.source_commit!=="7ab35a36e2048d2d73598ce7c0e16427434d18a5","Current originals are not accepted349 history");
 require(NR.status==="MATCHED_A0_FULL34_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"&&NR.full_component_originals_matched===true&&NR.full_host_or_archive_admission===false,"Saved native result remains scoped and pending Root");
 require(HR.status==="PASS_GENUINE_FULL34_RECOVERY366_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&HR.native_admission===false,"Saved host result carries custody qualification");

 const failedRoot=authored(HI.parent_custody_review,"Complete historical366 Root diagnostic");
 const failedPeer=authored(HI.parent_custody_peer,"Complete historical366 independent diagnostic");
 const retainedAudit=authored(HI.retained_audit_custody_review,"Complete retained362 custody authority");
 bound(HI.parent_custody_review.record,hs.parent.root_custody_review_record,"Same exact Root366 diagnostic");
 bound(HI.parent_custody_peer.record,hs.parent.independent_custody_review_record,"Same exact independent366 diagnostic");
 bound(HI.retained_audit_custody_review.record,hs.retained_audit.root_custody_review_record,"Same exact retained362 custody authority");
 for(const [k,w]of[["parent_custody_review",HI.parent_custody_review],["parent_custody_peer",HI.parent_custody_peer],["retained_audit_custody_review",HI.retained_audit_custody_review]])bound(HR[k],w.record,"Host result exact historical authority "+k);
 require(failedRoot.status==="VERIFIED_PRE_NATIVE_PATH_FAILURE_COMPLETE_CUSTODY_ZERO_PROOF_CREDIT"&&failedPeer.status==="PASS_INDEPENDENT_PRE_NATIVE_FAILURE_AND_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT","Historical366 remains pre-native failure/custody only");
 for(const k of["source_commit","base_commit","run_id","job_id","attempt"]){same(failedRoot.execution[k],hs.parent[k],"Original366 Root execution "+k);same(failedPeer.execution[k],hs.parent[k],"Original366 peer execution "+k);}
 require(failedRoot.execution.terminal_outcome==="FAILURE"&&failedPeer.execution.terminal_outcome==="FAILURE"&&hs.parent.terminal_outcome==="FAILURE","No historical366 success relabeling");
 require(e.run_id!==hs.parent.run_id&&e.job_id!==hs.parent.job_id&&e.source_commit!==hs.parent.source_commit,"Current successful evidence is distinct from failed366");
 for(const k of["native_stages","source_compiles","replays","full_audits","compiler_observations","native_wall_debit","native_cpu_debit"])require(failedRoot[k]===0,"Original366 Root no native debit "+k);
 for(const k of["current_native_stages","source_compiles","same_object_replays","full_audits","compiler_observations","added_native_wall_debit","added_native_cpu_debit","new_mathematical_endpoints"])require(failedPeer.conclusion[k]===0,"Original366 peer no native debit "+k);
 require(failedRoot.native_acceptance===false&&failedPeer.conclusion.native_acceptance===false,"No proof credit borrowed from failed366");
 same(HR.original366_native_debit,{wall_seconds:0,cpu_seconds:0},"Host result preserves zero failed366 native debit");
 require(failedRoot.output_primary.id===hs.parent.artifact.id&&failedRoot.output_primary.size_in_bytes===hs.parent.artifact.bytes&&failedRoot.output_primary.digest==="sha256:"+hs.parent.artifact.sha256,"New custody input is genuine366 output");
 same(failedPeer.custody.output_primary,failedRoot.output_primary,"Root/peer same genuine366 primary metadata");
 require(retainedAudit.status==="PASS_GENUINE_CURRENT_OLDEST_AUDIT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&retainedAudit.native_admission===false,"Retained362 supplies custody only");
 same(HR.virtual_retained_audit,hs.retained_audit.artifact,"Virtual historical362 identity remains separate from current366");
 const expectedAliases=[];
 for(const [field,leaf,recordKey]of[["root_review_file","root.original.json","root_admission_record"],["peer_review_file","peer.original.json","independent_review_record"]]){
   const path=hs.workflow.packet_directory+"/accepted349/"+leaf;
   require(hs.accepted_next18_input[field]===path,"Corrected current authority path "+field);
   const rows=hs.source_files.filter(x=>x.path===path);
   require(rows.length===1,"One selected authority source "+field);
   bound(rows[0],hs.accepted_next18[recordKey],"Original349 authority bytes remain exact "+field);
   expectedAliases.push({field,path,record:pin(rows[0])});
 }
 same(HR.authority_source_aliases,expectedAliases,"Exact corrected accepted349 authority aliases in saved host result");
 require(Array.isArray(NR.checks)&&NR.check_count===NR.checks.length&&NR.check_count>0&&Array.isArray(HR.checks)&&HR.check_count===HR.checks.length&&HR.check_count>0,"Both existing result records complete");
 require(e.host_actual_output_review===pin(I.originals.host_result.record).computed_git_blob,"Native result bound to exact actual host result");
 bound(NI.fixed_scope.record,I.source_authority.native_scope.record,"Native scope exact");
 require(authenticateText(NI.fixed_scope,"Native scope original")===I.source_authority.native_scope.body,"Native exact whole scope text");
 for(const k of["host_source","host_spec","host_selector","host_workflow"])bound(HI[k].record,I.source_authority[k].record,"Host supplied fixed "+k);
 bound(HI.component_scope.record,I.source_authority.native_scope.record,"Host uses same native scope");
 bound(HI.component_binding_template.record,I.source_authority.native_binding_template.record,"Host uses literal native template");
 const logBody=authenticateText(HI.original_log,"Complete genuine original LOG");
 bound(HI.original_log.record,I.expected_original_log,"Root-pinned current LOG");
 for(const r of[e.original_job_log_record,NR.original_log_record,HR.original_log])bound(r,HI.original_log.record,"Same original LOG provenance");
 bound(e.host_controller_record,HI.host_source.record,"Native external exact host");
 bound(e.host_run_binding_record,HI.activation.record,"Native external current activation");
 bound(e.decoder_record,HI.native_decoder.record,"Native external existing raw decoder result");
 require(e.host_source_review===pin(HI.root_source_review.record).computed_git_blob&&pin(HR.root_source_review).computed_git_blob===e.host_source_review,"Same current Root source review");
 const nativeDecoded=authored(HI.native_decoder,"Saved native decoder result"),bindingDecoded=authored(HI.binding_decoder,"Saved separate binding decoder result");
 for(const x of[nativeDecoded,bindingDecoded])bound(x.original_log,HI.original_log.record,"Saved decoder exact original LOG");
 require(nativeDecoded.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&nativeDecoded.files.length===49&&nativeDecoded.errors.length===0&&nativeDecoded.missing_members.length===0&&nativeDecoded.incomplete_transfers.length===0,"Saved native decoder complete49");
 require(bindingDecoded.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindingDecoded.files.length===2&&bindingDecoded.incomplete.length===0&&bindingDecoded.native31_files_added===0,"Saved binding decoder complete2 and zero native additions");
 const nativeNames=IF.native_success_members,bindings=IF.separate_binding_members;
 same(nativeDecoded.files.map(f=>f.member).sort(),[...nativeNames].sort(),"Complete unique saved native49 set");
 same(bindingDecoded.files.map(f=>f.member).sort(),[...bindings].sort(),"Complete separate current binding set");
 const root=original(e.root_component_binding,"Current Root binding"),effective=original(e.effective_component_binding,"Current materialized binding");
 for(const[i,name]of bindings.entries()){
   const f=bindingDecoded.files.find(x=>x.member===name),w=i===0?e.root_component_binding:e.effective_component_binding;
   require(f.body===w.body,"Exact separate binding bytes "+name);bound(f.record,w.record,"Same binding identity "+name);
 }
 require(root.schema==="p196-a0-full34-run-binding-v1"&&root.state==="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"&&root.supplier_mode==="RESTORE_ACCEPTED27_BUILD_FULL34"&&root.provider_requests_by_component===0,"Bound current native mode");
 const template=JSON.parse(I.source_authority.native_binding_template.body);
 keys(root,Object.keys(template),"Root binding literal fields");keys(effective,Object.keys(root),"Materialized binding literal fields");
 for(const k of[...ek,"workflow_name","job_name"]){same(root[k],e[k],"Root/native execution "+k);same(effective[k],e[k],"Materialized/native execution "+k);}
 require(root.workflow_name===hs.workflow.name&&root.job_name===hs.workflow.job_key&&root.root_input_review===e.host_source_review,"Current workflow and Root source review");
 const changing=["input_root","runtime_root","whole_current_carrier_custody"];
 for(const k of Object.keys(root))if(!changing.includes(k))same(effective[k],root[k],"Only three native path substitutions "+k);
 for(const k of changing)require(root[k]===null,"Root pre-materialization NULL "+k);
 require(e.runner_temp===HI.runner_temp&&typeof e.runner_temp==="string"&&e.runner_temp.startsWith("/")&&!e.runner_temp.endsWith("/"),"Current runner root");
 require(effective.input_root===e.runner_temp+"/"+scope.paths.input_directory&&effective.runtime_root===e.runner_temp+"/"+scope.paths.runtime_directory&&effective.whole_current_carrier_custody===root.whole_compact_carrier_custody,"Exact materialized native paths");
 require(root.whole_compact_carrier_custody===e.runner_temp+"/"+hs.paths.output_directory+"/"+hs.paths.compact_archive&&root.accepted_next18_root===e.runner_temp+"/"+hs.paths.accepted_next18_input_directory&&root.whole_next18_carrier_custody===e.runner_temp+"/"+hs.paths.output_directory+"/"+hs.paths.derived_next18_archive,"Exact protected compact and one temporary349 paths");
 bound(root.controller_record,I.source_authority.native_controller.record,"Selected current native controller");
 bound(root.scope_record,I.source_authority.native_scope.record,"Selected current native scope");
 same(root.parent,scope.admitted_parent,"Literal accepted25 parent");
 same(root.accepted_next18,scope.accepted_next18_requirement.bound_parent,"Literal accepted349 mathematical parent");
 same(root.accepted_next18,e.accepted_next18_expected,"External accepted349 authority");
 same(root.compact_parent,scope.accepted_next18_requirement.bound_compact_parent,"Literal unchanged local compact320");

 const raw={},values={},analyses={},rawRecords={};
 keys(NI.raw_files,nativeNames,"All49 current native original wrappers");
 keys(e.raw_file_records,nativeNames,"All49 external native identities");
 let rawTotal=0;
 for(const name of nativeNames){
   const fromDecoder=nativeDecoded.files.find(x=>x.member===name);
   bound(fromDecoder.record,e.raw_file_records[name],"Decoder/native current pin "+name);
   const b=reconstruct(NI.raw_files[name],e.raw_file_records[name],name);
   raw[name]=b;rawRecords[name]=id(b);rawTotal+=b.length;
   if(name.endsWith(".json")){
     require(b.length<=8388608,name+" native JSON bound");
     const a=U.parseLosslessJSON(U.utf8Decode(b));analyses[name]=a;values[name]=a.value;
   }
 }
 require(rawTotal===nativeDecoded.raw_bytes,"Exact original native byte total");
 const json=n=>{require(own(values,n),"Required original JSON "+n);return values[n];};
 const stageNames=["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"];
 const processNames=["compiler-before-native",...stageNames,"compiler-after-native"];
 const parent=json("full34-parent27-validation.json"),acceptance=json("full34-acceptance.json"),attempt=json("attempt-result.json");
 const next=scope.accepted_next18_requirement,oldAcceptance=original(e.accepted_next18_original_acceptance,"Whole genuine349 acceptance");
 bound(e.accepted_next18_original_acceptance.record,next.actual_acceptance,"Genuine349 complete acceptance pin");
 const admitted=root.accepted_next18,core=next.core,a0=next.known_a0.core;
 bound(I.source_authority.accepted_parent_root.record,admitted.root_admission_record,"Whole admitted349 Root record");
 bound(I.source_authority.accepted_parent_peer.record,admitted.independent_review_record,"Whole admitted349 peer record");
 require(oldAcceptance.schema===next.native_acceptance_schema&&oldAcceptance.status===next.native_acceptance_status,"Original349 remains admitted source/full9+9");
 for(const k of ek)same(oldAcceptance[k],admitted.execution[k],"Original349 execution "+k);
 require(oldAcceptance.final_context_objects===27&&oldAcceptance.final_context_files===66,"Original349 exact27/66");
 same(oldAcceptance.fresh_modules[core.module].full_statements,core.full_statements,"Whole original349 full9+9 preserved");
 bound(oldAcceptance.fresh_modules[core.module].object,admitted.object_record,"Original349 object receipt");
 same(oldAcceptance.accepted_a0_parent,next.known_a0.accepted_binding,"Original349 retained exact346 authority");
 same(oldAcceptance.base_native_parent,scope.admitted_parent,"Original349 retained base25");
 same(oldAcceptance.compact_carrier,root.compact_parent,"Original349 retained compact320");
 require(parent.schema==="p196-full34-parent27-validation-v1"&&parent.status==="EXACT27_PARENT_OBJECTS_AND_FULL66_CONTEXT_RESTORED","Current parent27 restoration status");
 for(const [k,v]of Object.entries({retained_objects:27,retained_context_files:66,new_source_audit_files:4,new_source_compilations:0,accepted_object_recompilations:0,accepted_object_replays:0,runtime_provider_requests:0,provider_requests_by_component:0}))require(parent[k]===v,"Restoration count "+k);
 require(parent.canonical_ledger_written===false&&parent.trace_synthesized===false,"No restoration ledger or trace");
 same(parent.base_native_parent,root.parent,"Restoration base25 authority");
 same(parent.accepted_next18_parent,admitted,"Restoration admitted349 authority");
 same(parent.compact_carrier,root.compact_parent,"Restoration local compact authority");
 same(parent.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Whole genuine original ledger retained");
 fp(parent.whole_compact_record,"Restored compact custody",scope.preparation_limits.archive_cap_bytes);
 require(parent.whole_compact_record.bytes===root.compact_parent.archive_record.bytes&&parent.whole_compact_record.sha256===root.compact_parent.archive_record.sha256,"Literal whole compact bytes/SHA");
 const base=parent.base_parent_context_epoch,parentEpoch=parent.parent_context_epoch;
 keys(base,Object.keys(scope.parent_context),"Exactly60 restored base paths");
 require(Object.keys(base).length===60&&Object.keys(base).filter(p=>p.endsWith(".olean")).length===25,"Restored25/60");
 for(const[p,r]of Object.entries(base)){fp(r,"Restored base "+p);bound(r,scope.parent_context[p],"Exact accepted base bytes "+p);}
 keys(parentEpoch,Object.keys(oldAcceptance.final_context_records),"Exactly66 current parent paths");
 require(Object.keys(parentEpoch).length===66&&Object.keys(parentEpoch).filter(p=>p.endsWith(".olean")).length===27,"Restored27/66");
 for(const[p,r]of Object.entries(parentEpoch)){
   fp(r,"Restored parent "+p);bound(r,oldAcceptance.final_context_records[p],"Original349 byte identity "+p);
   if(own(base,p))same(r,base[p],"Current base epoch preserved "+p);
 }
 const parentModules=[...scope.parent_contract.modules,a0.module,core.module];
 keys(parent.parent_object_epoch,parentModules,"Exactly27 restored accepted module keys");
 for(const m of parentModules)same(parent.parent_object_epoch[m],parentEpoch[m.replace(/\./g,"/")+".olean"],"Accepted module/context epoch "+m);
 const restored=parent.accepted_next18_validation;
 require(restored.schema==="p196-full34-accepted-next18-parent27-validation-v1"&&restored.status==="GENUINE_NEXT18_FULL18_AND_RETAINED_A0_RESTORED_WITHOUT_NATIVE_RERUN","Exact349 restoration schema");
 same(restored.execution,admitted.execution,"Restored historical execution");
 same(restored.carrier,admitted.carrier,"Restored historical349 carrier");
 for(const k of["root_admission_record","independent_review_record","carrier_binding_record"])bound(restored[k],admitted[k],"Restored old authority "+k);
 bound(restored.original_acceptance_record,e.accepted_next18_original_acceptance.record,"Preserved complete historical acceptance");
 same(restored.original_final27_context,oldAcceptance.final_context_records,"Lossless original349 final66 epoch");
 same(restored.original_a0_final26_context,oldAcceptance.accepted_a0_validation.original_final26_context,"Lossless original346 final63 epoch");
 same(restored.new_parent27_context_epoch,parentEpoch,"Distinct complete current restoration epoch");
 same(restored.original_next18_object,oldAcceptance.fresh_modules[core.module].object,"Original349 object full epoch");
 same(restored.original_a0_object,oldAcceptance.accepted_a0_validation.original_object,"Original346 object full epoch");
 same(restored.installed_next18_object,parentEpoch[core.context_object],"Current restored349 object epoch");
 same(restored.installed_a0_object,parentEpoch[a0.context_object],"Current restored346 object epoch");
 bound(restored.installed_next18_object,admitted.object_record,"Accepted349 same object bytes");
 bound(restored.installed_a0_object,next.known_a0.object_record,"Accepted346 same object bytes");
 keys(restored.original_raw31_records,next.raw_members,"Complete31 historical349 original pins");
 for(const n of next.raw_members)bound(restored.original_raw31_records[n],admitted.evidence_members[next.raw_prefix+"/"+n].record,"Historical raw349 identity "+n);
 same(restored.full_statements,core.full_statements,"All historical full9+9 callers retained");
 same(restored.observed_axioms,oldAcceptance.fresh_modules[core.module].observed_axioms,"Historical standard-axiom observations retained");
 same(restored.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"No historical ledger replacement");
 for(const k of["accepted_source_compiles","accepted_object_replays","accepted_full_audit_reruns","new_mathematical_credit"])require(restored[k]===0,"No accepted dependency action "+k);
 require(restored.canonical_replay_key===null&&restored.ledger_written===false&&restored.trace_synthesized===false,"No invented historical replay key");
 for(const k of ek){same(acceptance[k],e[k],"Acceptance current "+k);same(attempt[k],e[k],"Attempt current "+k);}
 require(acceptance.schema==="p196-a0-full34-scoped-acceptance-v1"&&acceptance.status==="A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED","Genuine complete full34 acceptance");
 require(attempt.schema==="p196-a0-full34-attempt-v1"&&attempt.status===acceptance.status&&attempt.failure===null,"Genuine complete final attempt");
 for(const r of[acceptance,attempt]){
   same(r.native_group_caps,scope.native_group_caps,"Exact native cumulative1200 receipt");
   same(r.native_prior_debits,scope.native_prior_debits,"Exact new-cohort zero prior receipt");
 }
 require(attempt.last_started_stage==="compiler-after-native"&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false&&attempt.partial_object_presence_is_not_acceptance===true&&attempt.raw_export_errors.length===0,"Completed raw export and no accepted reruns");
 require(attempt.completed_stage_records.length===6,"Exactly six current stage references");
 const cwd=e.runner_temp+"/"+scope.work_directory+"/context",runtime=effective.runtime_root;
 const lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path;
 const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
 const stageRows=stageNames.map((name,i)=>({name,kind:["compile","replay","audit"][i%3],row:targets[Math.floor(i/3)],number:i+1}));
 const stageByName=Object.fromEntries(stageRows.map(x=>[x.name,x]));
 const commands=Object.fromEntries(stageRows.map(({name,kind,row})=>[name,kind==="compile"?[lean,...flags,"--root="+cwd,"-o",row.context_object,row.context_source]:kind==="replay"?[checker,"-v",row.module]:[lean,...flags,"--root="+cwd,row.context_audit]]));
 commands["compiler-before-native"]=[lean,"--version"];commands["compiler-after-native"]=[lean,"--version"];
 const process={},compilers={},stage={},inputs={},axioms={},processCosts={};
 let environment=null,affinity=null,lastAggregate=null,lastRemaining=null,lastCPU=null;
 for(const name of processNames){
   const prefix="stages/"+name+"/",start=json(prefix+"started.json"),p=json(prefix+"process-result.json");
   require(start.schema==="p196-original18-owned-stage-start-v1"&&start.status==="STARTED"&&p.schema==="p196-original18-owned-stage-result-v1","Owned original process schemas "+name);
   keys(start,["schema","status","name","command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"],"Original start "+name);
   keys(p,[...Object.keys(start),"returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr","elapsed_seconds","aggregate_wall_seconds"],"Original process "+name);
   for(const k of Object.keys(start))if(!["schema","status"].includes(k))same(p[k],start[k],"Original start/process equality "+name+" "+k);
   require(start.name===name&&start.cwd===cwd&&start.source_commit===e.source_commit&&start.raw_stdout==="stdout.bin"&&start.raw_stderr==="stderr.bin","Exact process identity "+name);
   same(start.command,commands[name],"Exact strict original command "+name);
   const env=start.environment;
   keys(env,["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR",...(own(env,"RUNNER_TRACKING_ID")?["RUNNER_TRACKING_ID"]:[])],"Controlled native environment "+name);
   require(env.LEAN_PATH===cwd&&env.LEAN_SYSROOT===runtime+"/runtime/toolchain"&&env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath&&env.LC_ALL==="C"&&env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1"&&env.TMPDIR===e.runner_temp,"Exact native environment values "+name);
   if(environment===null)environment=env;else same(env,environment,"Same native environment "+name);
   require(Array.isArray(start.cpu_affinity)&&start.cpu_affinity.length===1&&Number.isSafeInteger(start.cpu_affinity[0])&&start.cpu_affinity[0]>=0&&start.virtual_memory_bytes===8589934592&&start.default_stack_unchanged===true,"OneCPU8GiB/default-stack "+name);
   if(affinity===null)affinity=start.cpu_affinity;else same(start.cpu_affinity,affinity,"Same CPU affinity "+name);
   require(cmp(start.overall_remaining_seconds,0)>0&&cmp(start.overall_remaining_seconds,1200)<=0&&cmp(start.cpu_remaining_seconds,1)>=0&&cmp(start.cpu_remaining_seconds,1200)<=0,"Cumulative zero-prior remaining budget "+name);
   const cap=name.startsWith("compiler-")?30:stageByName[name].kind==="audit"?60:1800;
   same(cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap),0,"Exact minimum timeout "+name);
   require(cmp(p.elapsed_seconds,0)>=0&&cmp(p.aggregate_wall_seconds,0)>=0&&cmp(p.aggregate_wall_seconds,1200)<0,"Observed process group wall below1200 "+name);
   if(lastAggregate!==null)require(cmp(p.aggregate_wall_seconds,lastAggregate)>=0,"Monotone process aggregate "+name);
   if(lastRemaining!==null)require(cmp(start.overall_remaining_seconds,lastRemaining)<=0,"Monotone wall budget "+name);
   if(lastCPU!==null)require(cmp(start.cpu_remaining_seconds,lastCPU)<=0,"Monotone CPU budget "+name);
   lastAggregate=p.aggregate_wall_seconds;lastRemaining=start.overall_remaining_seconds;lastCPU=start.cpu_remaining_seconds;
   require(p.status==="PASS"&&p.returncode===0&&p.timed_out===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.warning_seen===false,"Clean passing original process "+name);
   for(const k of["stdout","stderr"]){fp(p[k],"Process stream "+name+" "+k);bound(p[k],rawRecords[prefix+k+".bin"],"Complete process stream join "+name+" "+k);}
   const text=U.utf8Decode(raw[prefix+"stdout.bin"])+"\n"+U.utf8Decode(raw[prefix+"stderr.bin"]);
   require(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(text),"No compiler/checker warnings "+name);
   process[name]=p;
   processCosts[name]={elapsed_seconds:p.elapsed_seconds,aggregate_wall_seconds:p.aggregate_wall_seconds,timeout_seconds:start.timeout_seconds,overall_remaining_seconds:start.overall_remaining_seconds,cpu_remaining_seconds:start.cpu_remaining_seconds,original_process_record:rawRecords[prefix+"process-result.json"]};
 }
 for(const phase of["before-native","after-native"]){
   const name="compiler-"+phase,c=json(name+".json"),p=process[name];
   require(c.schema==="p196-original18-exact-compiler-observation-v1"&&c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false,"Exact R95 compiler observation "+phase);
   same(c.process,p,"Compiler whole original process "+phase);same(c.command,commands[name],"Compiler exact command "+phase);
   require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Actual Lean version stdout "+phase);
   fp(c.lean_identity,"Original compiler executable "+phase);
   require(c.lean_identity.sha256===scope.runtime.lean_sha256,"R95 Lean executable byte hash "+phase);
   compilers[phase]=c;
 }
 same(compilers["before-native"].lean_identity,compilers["after-native"].lean_identity,"Both compiler observations same complete executable epoch");
 const parseAxioms=(name,row)=>{
   const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]),map={};
   for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){
     require(!own(map,m[1]),"No duplicate axiom print "+name);
     const list=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
     require(new Set(list).size===list.length,"Unique axiom names "+name);map[m[1]]=list;
   }
   for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g)){require(!own(map,m[1]),"No duplicate axiom-free print "+name);map[m[1]]=[];}
   keys(map,row.endpoints,"Exactly this qualified endpoint printed "+name);
   for(const list of Object.values(map))require(list.every(a=>scope.allowed_axioms.includes(a)),"Only standard axioms "+name);
   return map;
 };
 let epoch=null;const initialExpected=[...Object.keys(parentEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])];
 for(const sr of stageRows){
   const {name,kind,row,number}=sr,r=json("stage-results/"+name+".json"),si=json("stage-inputs/"+name+".json"),p=process[name];
   require(r.schema==="p196-original18-native-stage-v1"&&r.status==="PASS"&&r.module===row.module&&r.classification==="NEW_SOURCE"&&r.kind===kind&&r.error===null,"Exact successful stage "+name);
   require(r.process!==null&&r.context_after!==null,"No missing actual process or context "+name);
   same(r.process,p,"Stage process equals complete original "+name);same(r.command,commands[name],"Stage exact command "+name);
   require(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null,"No stage canonical or fabricated credit "+name);
   require(si.module===row.module&&si.classification==="NEW_SOURCE"&&si.full_interface_count===(kind==="audit"?1:null)&&si.new_mathematical_credit===null,"Full17 input scope "+name);
   same(si.context_before,r.context_before,"Complete input/before epoch "+name);
   same(si.direct_dependency_objects,r.direct_dependency_objects,"Input/direct dependencies "+name);
   keys(r.direct_dependency_objects,row.imports,"Exact direct dependency modules "+name);
   for(const m of row.imports)same(r.direct_dependency_objects[m],r.context_before[m.replace(/\./g,"/")+".olean"],"Same installed dependency "+name+" "+m);
   same(si.source,r.context_before[row.context_source],"Stage source current epoch "+name);
   bound(si.source,row.source,"Exact frozen source bytes "+name);
   bound(r.context_before[row.context_audit],row.audit,"Exact full17 audit bytes "+name);
   if(epoch===null){
     keys(r.context_before,initialExpected,"Initial27/70");
     require(Object.keys(r.context_before).length===70&&Object.keys(r.context_before).filter(x=>x.endsWith(".olean")).length===27,"Exact initial objects/files");
     for(const[k,v]of Object.entries(parentEpoch))same(r.context_before[k],v,"Initial accepted parent epoch "+k);
     for(const t of targets){bound(r.context_before[t.context_source],t.source,"Installed source "+t.module);bound(r.context_before[t.context_audit],t.audit,"Installed full audit "+t.module);}
     epoch=r.context_before;
   }
   same(r.context_before,epoch,"Contiguous original epoch "+name);
   for(const[k,v]of Object.entries(r.context_before))fp(v,"Before "+name+" "+k);
   if(kind==="compile"){
     require(!own(epoch,row.context_object),"Fresh compile cannot overwrite accepted object "+name);
     keys(r.context_after,[...Object.keys(epoch),row.context_object],"One new object only "+name);
     for(const[k,v]of Object.entries(epoch))same(r.context_after[k],v,"Compile preserves prior complete fingerprint "+name+" "+k);
     fp(r.context_after[row.context_object],"New object "+name);
     require(r.context_after[row.context_object].bytes>0&&(r.context_after[row.context_object].mode&0o222)===0,"Nonempty read-only fresh object "+name);
     epoch=r.context_after;
   }else same(r.context_after,epoch,"Same-object full epoch through "+name);
   if(kind==="replay")require(r.observed_axioms===null,"Kernel replay makes no invented axiom query");
   else{const map=parseAxioms(name,row);same(r.observed_axioms,map,"Genuine printed axiom map "+name);axioms[name]=map;}
   const ref=attempt.completed_stage_records[number-1];
   require(ref.name===name&&ref.module===row.module&&ref.kind===kind&&ref.classification==="NEW_SOURCE"&&ref.status==="PASS","Attempt/stage contiguous reference "+name);
   fp(ref.record,"Original stage reference "+name);bound(ref.record,rawRecords["stage-results/"+name+".json"],"Whole stage-result identity "+name);
   stage[name]=r;inputs[name]=si;
 }
 for(const offset of[0,3])same(axioms[stageNames[offset]],axioms[stageNames[offset+2]],"Source/full imported audit same qualified standard axioms "+targets[offset/3].module);
 require(Object.keys(epoch).length===72&&Object.keys(epoch).filter(p=>p.endsWith(".olean")).length===29,"Exact final29/72");
 for(const[p,r]of Object.entries(parentEpoch))same(epoch[p],r,"Every accepted parent fingerprint retained "+p);

 const counts={fresh_module_count:2,fresh_full_endpoint_count:2,fresh_explicit_arguments:34,fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,retained_parent_objects:27,retained_parent_context_files:66,retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,infrastructure_new_mathematical_credit:0,final_context_objects:29,final_context_files:72,canonical_ledger_entries_added:0,provider_requests_by_component:0};
 for(const[k,v]of Object.entries(counts))require(acceptance[k]===v,"Exact scoped acceptance count "+k);
 require(acceptance.whole_genuine_ledger_unchanged===true&&acceptance.canonical_replay_key===null&&acceptance.canonical_ledger_written===false&&acceptance.trace_synthesized===false&&acceptance.historical_full_custody_relocated_or_relabelled===false,"No manufactured ledger trace or custody equivalence");
 same(acceptance.base_native_parent,root.parent,"Acceptance same base25");
 same(acceptance.accepted_next18_parent,admitted,"Acceptance same admitted349");
 same(acceptance.accepted_next18_validation,restored,"Acceptance complete same restoration receipt");
 same(acceptance.compact_carrier,root.compact_parent,"Acceptance same compact320");
 same(acceptance.parent_context_epoch,parentEpoch,"Acceptance full current66 epoch");
 same(acceptance.final_context_records,epoch,"Acceptance full current72 epoch");
 same(acceptance.whole_compact_preserved,parent.whole_compact_record,"Protected whole compact same epoch");
 same(acceptance.whole_genuine_current295_ledger,scope.parent_contract.genuine_current295_ledger,"Complete old ledger identity unchanged");
 same(acceptance.compiler_observations,compilers,"Acceptance retains both original compiler observations");
 same(acceptance.current_stage_records,attempt.completed_stage_records,"Acceptance retains all six original stage references");
 const modules=targets.map(r=>r.module),newObjects={};
 keys(acceptance.fresh_modules,modules,"Exactly two new accepted consumers");
 keys(attempt.accepted_fresh_modules,modules,"Attempt exactly two current accepted consumers");
 keys(attempt.present_fresh_objects,modules,"Attempt exactly two current object observations");
 for(const[i,row]of targets.entries()){
   const f=acceptance.fresh_modules[row.module],auditName=stageNames[3*i+2];
   require(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Same-source same-object full17 qualification "+row.module);
   bound(f.source,row.source,"Accepted exact source "+row.module);
   same(f.endpoints,row.endpoints,"Accepted qualified endpoint "+row.module);
   same(f.full_statements,row.full_statements,"Accepted complete17 binders and conclusion "+row.module);
   same(f.object,epoch[row.context_object],"Final exact compiled/replayed/audited object "+row.module);
   same(f.observed_axioms,stage[auditName].observed_axioms,"Accepted actual standard axioms "+row.module);
   same(attempt.accepted_fresh_modules[row.module],f,"Attempt exact accepted record "+row.module);
   same(attempt.present_fresh_objects[row.module],f.object,"Attempt same object fingerprint "+row.module);
   newObjects[row.module]=pin(f.object);
 }
 require(cmp(acceptance.aggregate_native_wall_seconds,lastAggregate)>=0&&cmp(acceptance.aggregate_native_wall_seconds,1200)<0,"Acceptance whole current native group below1200");
 require(cmp(attempt.aggregate_native_wall_seconds,acceptance.aggregate_native_wall_seconds)>=0,"Final close follows acceptance without resetting costs");
 const jobs=original(HI.terminal_jobs,"Original terminal jobs"),activation=original(HI.activation,"Original current activation");
 const job=jobs.jobs.find(x=>x.id===e.job_id);
 require(jobs.total_count===1&&jobs.jobs.length===1&&job&&job.status==="completed"&&job.conclusion==="success"&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit,"Observed unique current terminal success");
 require(job.workflow_name===hs.workflow.name&&job.name===hs.workflow.job_name&&job.head_branch===hs.branch,"Observed exact current workflow/job/branch");
 for(const n of[2,3,4,5,6])require(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Original mandatory successful workflow step "+n);
 require(activation.schema==="p196-a0-full34-recovery366-activation-v1"&&activation.state==="ROOT_BOUND_ONE_FAILED366_PRIMARY_FOR_FULL34"&&activation.base_commit===e.base_commit,"Exact current two-path activation state");
 require(activation.controller_git_blob===fixed.host_source&&activation.spec_git_blob===fixed.host_spec&&activation.workflow_git_blob===fixed.host_workflow&&activation.selector_git_blob===fixed.host_selector,"Current activated producer pins");
 authenticateText(HI.root_source_review,"Complete Root host source review");
 authenticateText(HI.fresh_clearance,"Complete current intake clearance");
 require(activation.root_host_review===pin(HI.root_source_review.record).computed_git_blob&&activation.fresh_carrier_clearance===pin(HI.fresh_clearance.record).computed_git_blob&&activation.parent_artifact_id===hs.parent.artifact.id,"Actual review and single current-parent clearance");
 require(HI.activation_delta.length===2&&HI.activation_delta.some(x=>x.path===hs.workflow.active_path&&x.before===null&&x.after.sha===fixed.host_workflow)&&HI.activation_delta.some(x=>x.path===hs.workflow.activation_path&&x.before.sha==="aa62e96294daa473c1fee5a4affddc1afe34fa44"&&x.after.sha===pin(HI.activation.record).computed_git_blob),"Exactly reviewed activation paths");
 bound(HR.activation,HI.activation.record,"Host result current activation identity");
 for(const k of["host_source","host_spec","host_workflow","host_selector","root_source_review","fresh_clearance","terminal_jobs"])bound(HR[k],HI[k].record,"Host result original "+k);
 const custody=HR.original_markers.custody,sourceMarker=HR.original_markers.source;
 for(const[name,m]of[["FULL34_RECOVERY366_SOURCE",sourceMarker],["FULL34_RECOVERY366_CUSTODY",custody]]){
   require(m&&typeof m.raw==="string"&&logBody.includes(name+" "+m.raw),"Held original marker bytes "+name);
   bound(id(utf8(m.raw)),m.record,"Original marker byte identity "+name);
   same(U.parseLosslessJSON(m.raw).value,m.value,"Original marker lossless value "+name);
 }
 const c=custody.value;
 require(c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0&&c.whole_current366_verified===true&&c.retained_compact320_verified===true&&c.native_acceptance===false,"Observed complete custody without borrowed native credit");
 require(Number.isSafeInteger(c.files)&&c.files>72&&c.files<=hs.limits.collection_file_limit,"Complete bounded output member count");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"One genuine current parent intake");
 pin(c.binding_record);
 require(sourceMarker.value.status==="EXACT_SOURCE_GATE_PASSED"&&sourceMarker.value.source_commit===e.source_commit&&sourceMarker.value.selected_files===28&&sourceMarker.value.new_modules===2&&sourceMarker.value.full_endpoints===2&&sourceMarker.value.explicit_arguments===34,"Exact original current source gate");
 same(HR.mathematical_parent,admitted,"Host349 mathematical authority");
 same(HR.custody_only_parent,hs.parent.artifact,"Host366 failure-custody identity remains separate");
 require(HR.success_native_file_count===49&&HR.separate_original_bindings===2&&HR.output_zip_body_requests===0&&HR.original_job_log_requests===1&&HR.primary_binding_body==="ARTIFACT_ONLY"&&HR.object_payload==="ARTIFACT_ONLY_NOT_ACQUIRED","Honest original and artifact-only qualifications");
 require(HI.current_output_archive_body_requests===0&&HI.current_output_archive_bodies_held===false&&HI.original_log_acquisition_requests===1,"Reviewer inherits closed one-LOG and unrequested ZIP boundary");
 same(HR.current_original_bindings.map(x=>({member:x.member,record:pin(x.record)})).sort((a,b)=>a.member.localeCompare(b.member)),bindingDecoded.files.map(x=>({member:x.member,record:pin(x.record)})).sort((a,b)=>a.member.localeCompare(b.member)),"Host result both exact current binding identities");
 const artifacts=original(HI.artifacts_metadata_original,"Original current artifact metadata");
 same(artifacts,HI.artifacts_metadata,"Complete current artifact metadata value");
 same(HR.artifacts_metadata,artifacts,"Saved host same artifact metadata");
 require(artifacts.total_count===artifacts.artifacts.length&&artifacts.artifacts.length>=1&&artifacts.artifacts.length<=2,"Primary and optional companion only");
 const primaryName="a0-full34-recovery366-"+e.run_id+"-"+e.attempt,companionName="a0-full34-recovery366-compact-"+e.run_id+"-"+e.attempt;
 require(artifacts.artifacts.every(a=>[primaryName,companionName].includes(a.name))&&artifacts.artifacts.filter(a=>a.name===primaryName).length===1,"Exact observed primary name");
 const primary=artifacts.artifacts.find(a=>a.name===primaryName);
 same(HR.primary_artifact,primary,"Host primary artifact exact metadata");
 for(const a of artifacts.artifacts)require(!a.expired&&a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit&&Number.isSafeInteger(a.size_in_bytes)&&a.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(a.digest)&&logBody.includes("Artifact ID is "+a.id)&&logBody.includes(a.digest.slice(7)),"Original upload identity "+a.name);
 require(HR.optional_companion_upload.does_not_change_native_acceptance===true&&HR.optional_companion_upload.manifest_body_held===false&&HR.optional_companion_upload.manifest_body_in_primary===false,"Optional output after primary does not change native acceptance");
 require(["NO_SELECTED_COMPANION_OR_UPLOAD_OBSERVED","SELECTED_AND_UPLOADED_COMPLETE_COMPANION","SELECTED_BUT_NO_COMPANION_ARTIFACT","OMITTED_NO_PARTIAL_COMPANION_SELECTION"].includes(HR.optional_companion_upload.status),"Explicit optional companion outcome");
 same(NR.raw_records,Object.fromEntries(Object.entries(rawRecords).map(([k,v])=>[k,pin(v)])),"Saved native result complete raw49 identities");
 require(NR.raw_file_count===49&&NR.successful_output_missing_members.length===0&&NR.full_component_originals_matched===true,"Saved native complete input match");
 same(NR.attempted_native_stages,stageNames,"Saved native six-stage sequence");
 same(NR.compiler_observations,["before-native","after-native"],"Saved native both compiler observations");
 same(NR.accepted_modules,modules,"Saved native exactly two modules");
 same(NR.new_object_records,newObjects,"Saved native exact new object identities");
 same(NR.full_statements,targets.flatMap(r=>r.full_statements),"Saved native full17+17 statements");
 same(NR.full_endpoints,targets.flatMap(r=>r.endpoints),"Saved native endpoint list");
 require(NR.explicit_arguments===34&&NR.native_stages===6&&NR.compiler_observation_count===2&&NR.parent_context_files===66&&NR.initial_context_files===70&&NR.final_context_files===72&&NR.parent_objects===27&&NR.final_objects===29,"Saved native exact scope counts");
 bound(NR.actual_acceptance_record,rawRecords["full34-acceptance.json"],"Saved native genuine acceptance identity");
 same(NR.native_group_caps,scope.native_group_caps,"Saved native strict1200 group");
 same(NR.native_prior_debits,scope.native_prior_debits,"Saved native zero prior");
 require(NR.aggregate_native_wall_lexeme===lex(acceptance.aggregate_native_wall_seconds)&&NR.final_cpu_measurement===null&&NR.prior_cpu_debit_is_measurement===false,"Exact wall lexeme and no invented CPU measurement");
 require(NR.old_proof_suites_executed===0&&NR.native_processes_executed_by_verifier===0&&NR.host_custody_or_archive_authenticated_by_this_verifier===false&&NR.binary_payloads_acquired_or_authenticated_by_this_verifier===false,"Saved verifier scopes remain honest");
 const numericTokens=Object.fromEntries(Object.entries(analyses).map(([n,a])=>[n,{record:rawRecords[n],tokens:a.number_tokens}]));
 return{
  schema:"p196-a0-full34-independent-original-data-review-v1",
  status:"PASS_INDEPENDENT_FULL34_GENUINE_ORIGINAL_JOINS_PENDING_ROOT_ADMISSION",
  execution:I.expected_execution,
  original_wrappers:Object.fromEntries(Object.entries(I.originals).map(([k,v])=>[k,pin(v.record)])),
  original_log:pin(HI.original_log.record),source_interface:pin(I.prepared_interface.record),
  source_authority:Object.fromEntries(Object.entries(I.source_authority).map(([k,v])=>[k,pin(v.record)])),
  native_original_count:49,separate_binding_count:2,native_original_records:rawRecords,
  separate_binding_records:bindingDecoded.files.map(f=>({member:f.member,record:pin(f.record)})),
  original_number_tokens:numericTokens,
  scope:{modules:2,full_endpoints:2,explicit_arguments:34,stages:6,compiler_observations:2,parent_objects:27,parent_files:66,initial_objects:27,initial_files:70,final_objects:29,final_files:72},
  full_statements:targets.flatMap(r=>r.full_statements),
  preserved_original349_final_context:oldAcceptance.final_context_records,
  preserved_original346_final_context:oldAcceptance.accepted_a0_validation.original_final26_context,
  restored_current_parent27_epoch:parentEpoch,initial_current70_epoch:stage["01-compile"].context_before,
  final_current29_object72_file_epoch:epoch,
  fresh_modules:acceptance.fresh_modules,
  exact_original_stage_references:attempt.completed_stage_records,
  original_compiler_observations:compilers,
  native_group_caps:scope.native_group_caps,native_prior_debits:scope.native_prior_debits,
  current_process_costs:processCosts,
  acceptance_aggregate_wall_original:acceptance.aggregate_native_wall_seconds,
  final_close_wall_original:attempt.aggregate_native_wall_seconds,
  final_cpu_measurement:null,
  artifact_metadata:HR.artifacts_metadata,primary_artifact:HR.primary_artifact,
  optional_companion:HR.optional_companion_upload,
  root_admission:false,binary_payloads_acquired_or_independently_inspected:false,
  archive_bodies_acquired:false,accepted_dependency_native_reruns:0,
  author_actual_verifier_replays:0,host_actual_verifier_replays:0,log_protocol_decoder_invocations:0,
  provider_requests:0,original_log_requests:0,native_processes_executed:0,ref_changes:0,
  authorship_disclosure:IF.authorship_disclosure,
  mathematics_qualification:"Both results retain their complete17 caller hypotheses; this receipt does not assert an unconditional196 conclusion.",
  checks,check_count:checks.length
 };
}
