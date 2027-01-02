function buildCurrent28Catalog(sources,drivers,selection,sourceReview,claims,H){
 const rows=sources.map((s,i)=>{
  const x=selection[i],driver=drivers[i],module=x.module;
  const namespace=(driver.text.match(/^namespace\s+(\S+)$/m)||[])[1];
  const starts=Array.from(driver.text.matchAll(/^(?:theorem|def)\s+([A-Za-z0-9_]+)/gm));
  const full=starts.map((m,j)=>{
   let end=j+1<starts.length?starts[j+1].index:driver.text.indexOf("#print axioms",m.index);
   if(end<0)throw Error("Missing driver report boundary");
   const command=driver.text.slice(m.index,end).trimEnd(),at=command.indexOf(":=");
   if(at<0)throw Error("Missing complete driver assertion assignment");
   const header=command.slice(0,at).trimEnd();
   return{name:namespace+"."+m[1],header,command,kind:"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER",header_identity:H(header),command_identity:H(command)};
  });
  const directives=Array.from(s.text.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm),m=>m[1]);
  const audits=directives.map(d=>{const n=d.replace(/^#print\s+axioms\s+/,"");return n.includes(".")?n:module+"."+n;});
  const imported=Array.from(driver.text.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm),m=>m[1].includes(".")?m[1]:namespace+"."+m[1]);
  if(JSON.stringify(imported)!==JSON.stringify(x.qualified_imported_audit_names)||JSON.stringify(full.map(x=>x.name))!==JSON.stringify(x.full_type_names))throw Error("Driver namespace/types differ");
  if(JSON.stringify(directives)!==JSON.stringify(x.source_inline_directives)||JSON.stringify(H(s.text))!==JSON.stringify(s.identity)||JSON.stringify(H(driver.text))!==JSON.stringify(driver.identity))throw Error("Source/driver exact identity or directive mismatch");
  const bindings=audits.map((n,j)=>({declaration_visibility:"public",user_qualified_name:n,qualified_name:n,source_directive:directives[j],type_check_command:"#check @"+n,imported_wrapper_qualified_name:imported[j],literal_typed_driver:driver.identity}));
  return{module,relative_source:module.replace(/\./g,"/")+".lean",source_identity:s.identity,full_source_utf8:s.text,imports:x.imports,exact_ordered_audit_names:audits,exact_ordered_imported_audit_names:imported,expected_audit_count:audits.length,expected_imported_audit_count:imported.length,audit_bindings:bindings,literal_audit_directives:directives,imported_api_bindings:[],imported_type_check_names:full.map(x=>x.name),imported_audit_source_utf8:driver.text,imported_audit_source_identity:driver.identity,audit_template_qualification:"LITERAL_REVIEWED_COMPLETE_TYPE_ASSERTIONS_AND_FULLY_QUALIFIED_AUDIT_NAMES",verification_scope:"FRESH_REVIEWED_ORIGINAL196_EVEN_ZERO_AND_COMPLETE_RAW_PROFILE",proof_claim:claims[i],predecessor:null,original_catalog_sequence:null,full_topological_sequence:i+1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",data_only:false,full_imported_type_assertions:full,literal_diagnostic_directives:[],ordered_diagnostic_names:[],source_review:sourceReview.rows[i]};
 });
 const deps=[];rows.forEach((r,i)=>rows.slice(0,i).forEach((p,j)=>{if(r.imports.includes(p.module))deps.push({consumer_index:i+1,provider_index:j+1,module:p.module,source:p.source_identity,required_status:"REQUIRE_FULL_PASS"});}));
 return{schema:"FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1",status:"FOUR_EXACT_REVIEWED_FRESH_SOURCES_CURRENT28_NATIVE_PENDING",source_count:4,sources:rows,copied_context_count:28,actual_selected_required_union:28,retained_unused_providers:0,total_union_after_all_selected_PASS:32,audit_vector:rows.map(x=>x.expected_audit_count),imported_audit_vector:rows.map(x=>x.expected_imported_audit_count),imported_full_type_vector:rows.map(x=>x.full_imported_type_assertions.length),ordered_inline_audits:rows.flatMap(x=>x.exact_ordered_audit_names),ordered_imported_audits:rows.flatMap(x=>x.exact_ordered_imported_audit_names),selected_target_dependencies:deps,source_review:sourceReview,p196_impossibility_claims:0,qualification:"All four mathematical source identities remain literal. EvenZero selects the separately reviewed namespace-only driver overlay; all other drivers are literal. Historical original32 qualifications are retained, only the exact28 selected copies are installed."};
}