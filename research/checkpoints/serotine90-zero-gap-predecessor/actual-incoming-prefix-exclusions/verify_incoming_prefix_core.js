/* Source-only verification of the guarded seven-module incoming-prefix core.
Call verifyIncomingSeven(input). No authority module, controller, Lean source, or census is executed. */
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


function literalAssignment(source,name){
 const re=new RegExp("^"+name+" = ","m"),m=re.exec(source);if(!m)throw new Error("missing assignment "+name);
 let start=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",start)){const a=start+15,b=source.indexOf("''')",a);if(b<0)throw new Error("json literal "+name);return JSON.parse(source.slice(a,b));}
 const first=source[start];if(!"[{".includes(first))throw new Error("non-container "+name);
 let i=start,depth=0,q=null,escaped=false,end=-1;
 for(;i<source.length;i++){const c=source[i];if(q){if(escaped){escaped=false;continue;}if(c==="\\"){escaped=true;continue;}if(c===q)q=null;continue;}if(c==="\""||c==="'"){q=c;continue;}if(c==="["||c==="{")depth++;if(c==="]"||c==="}"){depth--;if(depth===0){end=i+1;break;}}}
 if(end<0)throw new Error("unclosed "+name);
 let raw=source.slice(start,end),out="",inString=false,escape=false;
 for(i=0;i<raw.length;i++){
  const c=raw[i];if(inString){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')inString=false;continue;}
  if(c==='"'){inString=true;out+=c;continue;}
  if(c===","){let j=i+1;while(/\s/.test(raw[j]||"")&&j<raw.length)j++;if("]}".includes(raw[j]))continue;}
  if(/[A-Za-z_]/.test(c)){const mt=/^[A-Za-z_][A-Za-z_0-9]*/.exec(raw.slice(i))[0];out+=({True:"true",False:"false",None:"null"})[mt]||mt;i+=mt.length-1;continue;}out+=c;
 }
 return JSON.parse(out);
}
function headerParts(h) {
 let p=h.indexOf("\n"),names=[];
 while(p<h.length){
  while(p<h.length&&/\s/.test(h[p]))p++;
  if(h[p]!== "(")break;
  let q=p+1,d=1;for(;q<h.length&&d;q++){if(h[q]==="(")d++;else if(h[q]===")")d--;}
  const g=h.slice(p+1,q-1);names.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));p=q;
 }
 while(p<h.length&&/\s/.test(h[p]))p++;
 if(h[p]!==":")throw new Error("result separator");
 return {names,result:h.slice(p+1).trim()};
}
function verifyIncomingSeven(I){
 const C=[],ok=(id,pass,detail)=>{C.push({id,pass:!!pass,detail});if(!pass)throw new Error(id);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,x)=>s.split(x).length-1;
 const functions=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.indexOf("\nif __name__",m.index))]));};
 const constants=s=>{const a=[...s.matchAll(/^(APPLICATION_[A-Z_]+) = /gm)];return Object.fromEntries(a.map((m,i)=>[m[1],JSON.parse(s.slice(m.index+m[0].length,i+1<a.length?a[i+1].index:s.length).trim())]));};
 const imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const sourcePrints=(s,m)=>[...s.matchAll(/^#print axioms\s+(.+)$/gm)].map(x=>x[1].includes(".")?x[1]:m+"."+x[1]);
 const v=constants(I.files.constants),m=JSON.parse(I.files.manifest),b=JSON.parse(I.baselines.manifest),reg=JSON.parse(I.files.registry);
 const bf=functions(I.baselines.wrapper),af=functions(I.files.wrapper),contract=JSON.parse(I.contract);
 ok("01_four_current_immutable_sources",Object.entries(I.selectedPins).every(([k,p])=>git(I.files[k])===p),I.selectedPins);
 ok("02_four_exact_corrected_baselines",Object.entries(I.baselinePins).every(([k,p])=>git(I.baselines[k])===p),I.baselinePins);
 ok("03_all_53_forward_stage_identities",I.inverse.files.every(f=>{let s=f.before;for(const x of f.stages){if(git(s)!==x.before_git_blob||s.slice(x.position,x.position+x.before.length)!==x.before)return false;s=s.slice(0,x.position)+x.after+s.slice(x.position+x.before.length);if(git(s)!==x.after_git_blob)return false;}return s===f.after&&s===I.files[f.label];}),I.inverse.files.map(f=>({file:f.label,stages:f.stages.length})));
 ok("04_all_four_whole_inverse_pairs",I.inverse.files.every(f=>{let s=f.after;for(const x of [...f.stages].reverse()){if(git(s)!==x.after_git_blob||s.slice(x.position,x.position+x.after.length)!==x.after)return false;s=s.slice(0,x.position)+x.before+s.slice(x.position+x.after.length);if(git(s)!==x.before_git_blob)return false;}return s===f.before&&s===I.baselines[f.label];}),4);
 ok("05_exact_positioned_stage_counts",same(I.inverse.files.map(f=>f.stages.length),[17,12,16,8])&&I.inverse.files.reduce((n,f)=>n+f.stages.length,0)===53,[17,12,16,8]);
 ok("06_seven_exact_source_identities",I.targets.every(t=>git(t.sourceText)===t.source),I.targets.map(t=>({module:t.module,pin:t.source})));
 ok("07_seven_exact_API_identities",I.targets.every(t=>git(t.apiText)===t.api),I.targets.map(t=>t.api));
 ok("08_seven_exact_imported_audit_identities",I.targets.every(t=>git(t.auditText)===t.audit),I.targets.map(t=>t.audit));
 const endpoints=[];
 for(const t of I.targets){
  const a=JSON.parse(t.apiText);
  if(a.module!==t.module)throw new Error("API module");
  for(const e of a.endpoints){
   const name=(e.fully_qualified_name||e.qualified||e.name).split(".").pop(),fq=t.module+"."+name;
   const h=e.full_source_header||e.full_declaration||e.full_type,parts=headerParts(h),n=e.explicit_argument_count??e.explicit_arguments;
   endpoints.push({module:t.module,name,fq,header:h,result:parts.result,args:parts.names,arity:n,
    sourceBoundary:count(t.sourceText,h+" := by")===1,
    auditBoundary:count(t.auditText,"example"+h.slice(h.indexOf("\n"))+" := by")===1,
    callOK:[name,fq].some(nm=>count(t.auditText,"  exact "+nm+" "+parts.names.join(" "))===1)});
  }
 }
 ok("09_complete_twenty_source_proof_boundaries",endpoints.length===20&&endpoints.every(e=>e.sourceBoundary&&v.APPLICATION_PUBLIC_TYPES[e.fq]===e.header),20);
 ok("10_complete_twenty_imported_example_boundaries",endpoints.every(e=>e.auditBoundary&&e.callOK),endpoints.map(e=>({name:e.fq,args:e.args})));
 const arities=[8,8,9,10,10,10,10,7,9,9,11,11,11,11,9,9,8,8,10,10];
 ok("11_independent_argument_telescope_count188",same(endpoints.map(e=>e.arity),arities)&&endpoints.every(e=>e.args.length===e.arity)&&arities.reduce((a,b)=>a+b,0)===188,arities);
 ok("12_every_complete_RESULT_and_guard_retained",endpoints.every(e=>v.APPLICATION_RESULT_TYPES[e.fq]===e.result&&m.audit_public_types[e.fq]===e.header&&m.audit_result_types[e.fq]===e.result),Object.fromEntries(endpoints.map(e=>[e.fq,e.result])));
 ok("13_exact_twenty_source_print_declarations",I.targets.every(t=>same(sourcePrints(t.sourceText,t.module),v.APPLICATION_SOURCE_AUDITS[t.module]))&&Object.values(v.APPLICATION_SOURCE_AUDITS).reduce((n,a)=>n+a.length,0)===20,[3,2,2,1,2,4,6]);
 ok("14_exact_direct_imports",I.targets.every(t=>same(imports(t.sourceText),v.APPLICATION_IMPORTS[t.module])),v.APPLICATION_IMPORTS);
 ok("15_seven_ordered_internal_edges",same(v.APPLICATION_FRESH_DEPENDENCIES,Object.fromEntries(v.APPLICATION_MODULES.map(mod=>[mod,v.APPLICATION_IMPORTS[mod].filter(d=>v.APPLICATION_MODULES.includes(d))])))&&Object.values(v.APPLICATION_FRESH_DEPENDENCIES).reduce((n,a)=>n+a.length,0)===7&&v.APPLICATION_MODULES.every((mod,i)=>v.APPLICATION_FRESH_DEPENDENCIES[mod].every(d=>v.APPLICATION_MODULES.indexOf(d)<i)),v.APPLICATION_FRESH_DEPENDENCIES);
 const legacy=I.authoritySources.legacy,extra=I.authoritySources.admission,authority=I.authoritySources.authority;
 ok("16_exact_three_immutable_authority_source_pins",git(legacy)==="a4ba5e14a2b01ba2912f7850bd3df2de289f53a1"&&git(extra)==="41abf702088991b589464ce82e07d11343171f6d"&&git(authority)==="d42e22c4810cc75ebe89d204e182019a331dafa9",I.authorityPins);
 const oldList=literalAssignment(legacy,"APPLICATION_ACCEPTED_MODULES"),extraList=literalAssignment(extra,"ADDITIONAL_MODULES"),accepted=[...oldList,...extraList];
 const oldImports=literalAssignment(legacy,"APPLICATION_ACCEPTED_IMPORTS"),extraImports=literalAssignment(extra,"ADDITIONAL_IMPORTS");
 const allImports={...oldImports,...extraImports,...v.APPLICATION_IMPORTS},todo=[...v.APPLICATION_MODULES],seen=new Set(),closure=new Set();
 while(todo.length){const cur=todo.pop();if(seen.has(cur))continue;seen.add(cur);for(const d of allImports[cur]){if(v.APPLICATION_STANDARD_IMPORTS.includes(d))continue;if(!allImports[d])throw new Error("unresolved "+d);if(accepted.includes(d))closure.add(d);todo.push(d);}}
 ok("17_actual_accepted_Foundation_only_closure",same([...closure],["P196.Foundations.LychrelDigitSums"])&&same(v.APPLICATION_IMPORTED_MODULES,[...closure]),[...closure]);
 ok("18_explicit_Std_only_allowance_unchanged",same(v.APPLICATION_STANDARD_IMPORTS,["Std"])&&same(v.APPLICATION_STANDARD_IMPORTS,b.allowed_standard_imports)&&I.files.wrapper.includes('APPLICATION_STANDARD_IMPORTS == ["Std"]'),["Std"]);
 const retained=accepted.filter(x=>!v.APPLICATION_IMPORTED_MODULES.includes(x));
 const oldProv=literalAssignment(legacy,"APPLICATION_PROVENANCE_ONLY_MODULES"),actualMods=literalAssignment(extra,"ACTUAL1359_PRODUCER").modules,genericMods=literalAssignment(authority,"GENERIC1359_PRODUCER").modules;
 const prov=[...new Set([...oldProv.filter(x=>!v.APPLICATION_IMPORTED_MODULES.includes(x)),...retained,...actualMods.filter(x=>!accepted.includes(x)),...genericMods.filter(x=>!accepted.includes(x))])];
 ok("19_literal38_module_order_preserved",accepted.length===38&&same(accepted,contract.ordered_runtime_authority.accepted_modules),accepted);
 ok("20_exact_retained37_and_provenance47_list_order",retained.length===37&&prov.length===47&&same(retained,m.retained_not_imported_modules)&&same(prov,m.provenance_only_modules)&&same(m.retained_not_imported_modules,b.retained_not_imported_modules)&&same(m.provenance_only_modules,b.provenance_only_modules),{retained,provenance:prov});
 const wrong=Object.keys(m.accepted_dependencies).filter(x=>!v.APPLICATION_IMPORTED_MODULES.includes(x)),wrongProv=[...new Set([...oldProv.filter(x=>!v.APPLICATION_IMPORTED_MODULES.includes(x)),...wrong,...actualMods.filter(x=>!accepted.includes(x)),...genericMods.filter(x=>!accepted.includes(x))])];
 ok("21_prior_dict_order_regression_rejected",!same(wrong,retained)&&!same(wrongProv,prov),{retained_changed_positions:wrong.flatMap((x,i)=>x===retained[i]?[]:[i]),provenance_changed_positions:wrongProv.flatMap((x,i)=>x===prov[i]?[]:[i])});
 const keys={...literalAssignment(legacy,"APPLICATION_ACCEPTED_KEYS"),...literalAssignment(extra,"ADDITIONAL_KEYS")};
 const donors={...literalAssignment(legacy,"APPLICATION_MODULE_DONORS"),...Object.fromEntries(extraList.map(x=>[x,"actual1359"]))};
 const authorities={...literalAssignment(legacy,"APPLICATION_ACCEPTANCE_AUTHORITIES"),...Object.fromEntries(Object.entries(literalAssignment(extra,"ADDITIONAL_AUTHORITY_PATHS")).map(([x,path])=>[x,{donor:"actual1359",path}]))};
 ok("22_all38_original_keys_and_donor_authorities_exact",same(keys,m.accepted_dependencies)&&same(donors,m.dependency_donors)&&same(authorities,m.acceptance_authorities)&&same(m.accepted_dependencies,b.accepted_dependencies),{keys:38,old34:oldList.length,extra:extraList.length});
 const owners={...literalAssignment(legacy,"APPLICATION_OWNER_PINS"),...literalAssignment(extra,"ADDITIONAL_OWNER_PINS")};
 const ownerDonors={...literalAssignment(legacy,"APPLICATION_OWNER_DONORS"),...Object.fromEntries(Object.keys(literalAssignment(extra,"ADDITIONAL_OWNER_PINS")).map(x=>[x,"actual1359"]))};
 ok("23_all23_owner_identities_and_real_order_exact",Object.keys(owners).length===23&&same(owners,m.ownership_file_blobs)&&same(Object.keys(owners),m.ownership_files)&&same(ownerDonors,m.ownership_file_donors),m.ownership_files);
 ok("24_both_original_archives_and_all_four_producer_metadata_unchanged",same(m.donors,b.donors)&&same(m.donors.map(x=>[x.tag,x.id,x.run_id]),[["uniform",17871324896,51845089764],["history",17850688440,51792252625],["centralone",17881195849,51867597104],["actual1359",17874134064,51854054499]]),m.donors.map(x=>({tag:x.tag,id:x.id,run:x.run_id})));
 ok("25_genuine6535_live_and_archived6517_separation_unchanged",m.live_ledger_donor==="centralone"&&m.additional_ledger_membership==="OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"&&same(m.known_absent_accepted_ledger_keys,b.known_absent_accepted_ledger_keys)&&contract.original_authority.live_ledger_bytes===6535&&I.files.wrapper.includes("archived actual1359 6517 ledgers remain separate"),{live_bytes:6535,archived_bytes:6517});
 ok("26_exact38_266_267_23_scope",m.expected_restored_project_modules===38&&m.expected_original_product_count===266&&m.expected_installed_file_count===267&&m.ownership_files.length===23,{restored:38,products:266,files:267,owners:23});
 ok("27_exact7_7_20_49_315_scope",m.expected_fresh_modules===7&&m.expected_fresh_replays===7&&m.expected_audited_endpoints===20&&7*7===49&&266+49===315,{fresh:7,replay:7,audits:20,fresh_products:49,all_products:315});
 ok("28_all15_function_names_unchanged",Object.keys(af).length===15&&same(Object.keys(af),Object.keys(bf)),Object.keys(af));
 const changed=Object.keys(bf).filter(k=>bf[k]!==af[k]);
 ok("29_exact_four_changed_functions",same(changed,["_import_pinned","require_application_target_pins","expected_manifest","main"]),changed);
 const unchanged=Object.keys(bf).filter(k=>!changed.includes(k));
 ok("30_eleven_original_authentication_and_audit_functions_byte_exact",unchanged.length===11&&unchanged.every(k=>bf[k]===af[k]),unchanged);
 ok("31_loader_only_unique_namespace_delta",bf._import_pinned.replace("serotine90_third_growth_controls_immutable_","serotine90_actual_incoming_prefix_exclusions_immutable_")===af._import_pinned,"No original main runs.");
 ok("32_main_only_current_intake_schema_and_counts_delta",bf.main.replace("p196-third-growth-local-controls-application","p196-actual-incoming-prefix-exclusions-application").replace('"fresh_modules_pending": 3, "fresh_first_replays_pending": 3, "fresh_audits_pending": 3,','"fresh_modules_pending": 7, "fresh_first_replays_pending": 7, "fresh_audits_pending": 20,')===af.main,"All original histories, receipt fields and installation paths unchanged.");
 ok("33_expected_manifest_only_fresh_count_delta",bf.expected_manifest.replace('"expected_fresh_modules": 3, "expected_fresh_replays": 3,','"expected_fresh_modules": 7, "expected_fresh_replays": 7,').replace('"expected_audited_endpoints": 3, "expected_imported_project_modules": 1,','"expected_audited_endpoints": 20, "expected_imported_project_modules": 1,')===af.expected_manifest,37);
 ok("34_target_guard_exact_complete_arity_vector_and_sum",af.require_application_target_pins.includes("and len(APPLICATION_MODULES) == 7 and len(APPLICATION_AUDITS) == 20")&&af.require_application_target_pins.includes("== [8,8,9,10,10,10,10,7,9,9,11,11,11,11,9,9,8,8,10,10]")&&af.require_application_target_pins.includes("sum(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 188"),arities);
 ok("35_full_header_boundary_guard_byte_exact",af.require_application_audit_contract===bf.require_application_audit_contract&&af.require_application_audit_contract.includes('public_type + " := by"'),"No raw-header prefix count.");
 ok("36_helper_eight_immutable_blobs_plus_new_target_pin",Object.keys(m.authority_helper_blobs).length===9&&same(m.authority_helper_blobs,Object.fromEntries(Object.entries(b.authority_helper_blobs).map(([p,s])=>[p.startsWith(I.oldPacket+"/")?v.APPLICATION_PACKET+p.slice(I.oldPacket.length):p,p===I.oldPacket+"/target_constants.py"?git(I.files.constants):s])))&&I.files.wrapper.includes('"targets": ("target_constants.py", "'+git(I.files.constants)+'")'),m.authority_helper_blobs);
 ok("37_resources_exact_and_base_null",same(m.resource_limits,b.resource_limits)&&m.base_commit===null&&m.restorer_source_git_blob===git(I.files.wrapper),m.resource_limits);
 const epmod=Object.fromEntries(I.targets.flatMap(t=>t.endpoints.map(e=>[e.qualified_name,t.module]))),entry=reg[v.APPLICATION_PROJECT];
 ok("38_registry_full_seven_roots_twenty_endpoints",same(Object.keys(reg),[v.APPLICATION_PROJECT])&&entry.id===v.APPLICATION_PROJECT&&same(entry.roots,v.APPLICATION_MODULES)&&same(entry.modules,v.APPLICATION_MODULES)&&same(entry.endpoints,v.APPLICATION_AUDITS)&&same(entry.endpoint_modules,epmod),{project:v.APPLICATION_PROJECT,roots:7,audits:20});
 const expected=JSON.parse(JSON.stringify(b));
 Object.assign(expected,{
  targets:I.targets.map(t=>({module:t.module,source_path:"lean/"+t.module.replace(/\./g,"/")+".lean",source_git_blob:t.source,source_checkpoint_path:v.APPLICATION_PACKET+"/"+t.module.split(".").pop()+".lean.txt",imports:v.APPLICATION_IMPORTS[t.module],endpoints:v.APPLICATION_ENDPOINTS[t.module]})),
  registry_path:"lean/registry.d/"+v.APPLICATION_PROJECT+".json",registry_key:v.APPLICATION_PROJECT,workflow_path:v.APPLICATION_WORKFLOW,endpoints:v.APPLICATION_AUDITS,
  imported_audit_inputs:v.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:v.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:v.APPLICATION_PUBLIC_TYPES,audit_result_types:v.APPLICATION_RESULT_TYPES,
  source_audit_declarations:v.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:v.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:v.APPLICATION_FRESH_DEPENDENCIES,
  expected_fresh_modules:7,expected_fresh_replays:7,expected_audited_endpoints:20,accepted_dependencies:keys,dependency_donors:donors,acceptance_authorities:authorities,
  retained_not_imported_modules:retained,provenance_only_modules:prov,ownership_files:Object.keys(owners),ownership_file_blobs:owners,ownership_file_donors:ownerDonors,
  authority_helper_blobs:Object.fromEntries(Object.entries(b.authority_helper_blobs).map(([p,s])=>[p.startsWith(I.oldPacket+"/")?v.APPLICATION_PACKET+p.slice(I.oldPacket.length):p,p===I.oldPacket+"/target_constants.py"?git(I.files.constants):s])),
  restorer_source_git_blob:git(I.files.wrapper)
 });
 const fields=Object.keys(expected).map(k=>({field:k,match:same(expected[k],m[k])}));
 ok("39_all37_expected_manifest_fields_match_source_projections",fields.length===37&&fields.every(f=>f.match)&&same(Object.keys(expected),Object.keys(m)),fields);
 ok("40_manifest_ONLY_expected16_current_fields_change",same(Object.keys(b).filter(k=>!same(b[k],m[k])),["targets","registry_path","registry_key","workflow_path","endpoints","imported_audit_inputs","audit_explicit_argument_counts","audit_public_types","audit_result_types","source_audit_declarations","fresh_module_dependencies","expected_fresh_modules","expected_fresh_replays","expected_audited_endpoints","authority_helper_blobs","restorer_source_git_blob"]),Object.keys(b).filter(k=>!same(b[k],m[k])));
 ok("41_no_192_194_198_or_control_target_dependency",v.APPLICATION_MODULES.every(x=>!accepted.includes(x))&&I.targets.every(t=>t.imports.every(d=>v.APPLICATION_MODULES.includes(d)||d==="P196.Foundations.LychrelDigitSums"))&&same(contract.no_original_outputs_from,[192,194,198]),"Only the two authenticated original physical archives remain dependencies.");
 ok("42_original_source_readers_and_shared_tags_unchanged",I.files.wrapper.includes('APPLICATION_SHARED_DONOR_TAGS = list(LEGACY_PRODUCER_TAGS)')&&I.files.wrapper.includes('APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]')&&bf.read_original_producer===af.read_original_producer&&bf.validate_original_producer===af.validate_original_producer,"No historical APPLICATION global mutation.");
 ok("43_complete_seven_imported_files_twenty_examples",same(v.APPLICATION_IMPORTED_AUDIT_INPUTS.map(x=>x.module),v.APPLICATION_MODULES)&&same(v.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),v.APPLICATION_AUDITS)&&same(v.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.explicit_arguments),arities)&&I.targets.reduce((n,t)=>n+(t.auditText.match(/^example\b/gm)||[]).length,0)===20,7);
 ok("44_seventh_module_width4_contract_retained",I.targets[6].endpoints.length===6&&I.targets[6].endpoints.slice(4).every(e=>e.full_header.includes("(hL : 4 ≤ L)"))&&I.targets[6].sourceText.includes("have hL3 : L = 3 := by omega")&&I.targets[6].sourceText.includes("columnSum_symmetric (extended q L) (L + 1)"),{source:I.targets[6].source,arities:[9,9,8,8,10,10]});
 ok("45_new_companion_interface_names_and_all315_fields",contract.receipt_contract.intake_schema==="p196-actual-incoming-prefix-exclusions-application"&&contract.receipt_contract.intake_success===v.APPLICATION_SUCCESS&&contract.receipt_contract.imported_receipt_schema==="p196-actual-incoming-prefix-exclusions-full-imported-audits-v1"&&contract.receipt_contract.imported_receipt_success==="ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED"&&same(contract.receipt_contract.imported_fingerprint_fields,["all315_product_fingerprints_before","all315_product_fingerprints_after"]),contract.receipt_contract.CLI);
 ok("46_no_holes_new_authority_exec_or_native_action_in_derivation",I.files.wrapper.includes('if module.__name__ == "__main__":')&&I.files.wrapper.includes('raise RuntimeError("An original main may not run")')&&same(contract.actions,{controller_execution:0,native_execution:0,census:0,provider:0,artifact_payload:0,original_log:0,refs:0}),contract.actions);
 return {schema:"p196-seven-incoming-prefix-core-author-checks-v1",status:"ALL46_SOURCE_CHECKS_PASS_BASE_NULL",check_count:C.length,checks:C,full_manifest_comparison:fields,
  source_arity_vector:arities,total_explicit_arguments:188,whole_inverse_files:4,inverse_stages:53,source_only:true,controller_executions:0,native_executions:0};
}
