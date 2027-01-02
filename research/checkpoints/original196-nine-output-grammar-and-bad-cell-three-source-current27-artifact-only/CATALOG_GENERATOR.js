function buildCurrent27Catalog(sources, drivers, sourceReview, H) {
 const modules=["P196.OriginalCountObserver.NineOutputPortGrammar","P196.OriginalCountObserver.PositiveNineStockInverse","P196.OriginalCountObserver.QuietGapSignatureBadCell"];
 const anonymous=[["Port","portState","nextPorts","PhysicalPort","component","FinishRow","finishRows","NineWalk","NineSuffix","FinishedNineSuffix"],[],["outsideFamilyCells"]];
 const claims=[
  "Complete physical output-nine port grammar, exact positive-length prefix ports, component connection and recurrence, exact terminal finish rows, and original-word realization. No literal196 membership or all-time safety claim.",
  "For any nonempty cap and positive nine stock, exact Ready predecessors are characterized by one SAME original prefix, port walk and terminal finish. Actual center and component constraints are retained.",
  "Every Ready word in the fullRawSignature cell of any quiet-gap family member is Bad. The complement has a genuine safe external predecessor edge into a family cell and is not forward closed. No original196 orbit exclusion is inferred."
 ];
 const rows=sources.map((s,i)=>{
  const module=modules[i],d=drivers[i],namespace=(d.text.match(/^namespace\s+(\S+)$/m)||[])[1];
  if(!namespace||H(s.text).git_blob!==s.identity.git_blob||H(d.text).git_blob!==d.identity.git_blob)throw Error("Complete exact source/driver identity");
  const starts=Array.from(d.text.matchAll(/^(theorem|def|example)\b(?:[ \t]+([A-Za-z0-9_]+))?/gm));
  let ai=0;
  const full=starts.map((m,j)=>{
   const tail=d.text.slice(m.index),stop=tail.slice(1).search(/\n(?:theorem|def|example|#check|#print|end)\b/);
   const end=stop<0?d.text.length:m.index+stop+1;
   const command=d.text.slice(m.index,end).trimEnd(),assign=command.indexOf(":=");
   if(assign<0)throw Error("Complete assertion assignment");
   const header=command.slice(0,assign).trimEnd(),isAnonymous=m[1]==="example";
   const sourceName=isAnonymous?anonymous[i][ai++]:null;
   if(isAnonymous&&!sourceName)throw Error("Unexpected anonymous type assertion");
   const name=isAnonymous?module+"."+sourceName:namespace+"."+m[2];
   return {name,header,command,kind:isAnonymous?"COMPLETE_ANONYMOUS_TYPE_ASSERTION_IN_LITERAL_DRIVER":"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER",anonymous:isAnonymous,driver_declaration_name:isAnonymous?null:namespace+"."+m[2],public_declaration_name:isAnonymous?module+"."+sourceName:null,header_identity:H(header),command_identity:H(command)};
  });
  if(ai!==anonymous[i].length||full.length!==[19,3,5][i])throw Error("All complete named and anonymous public types");
  const directives=Array.from(s.text.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm),m=>m[1]);
  const audits=directives.map(d=>{const n=d.replace(/^#print\s+axioms\s+/,"");return n.includes(".")?n:module+"."+n;});
  const imported=Array.from(d.text.matchAll(/^[ \t]*#print[ \t]+axioms[ \t]+([^\r\n]+)$/gm),m=>m[1].includes(".")?m[1]:namespace+"."+m[1]);
  const importedChecks=Array.from(d.text.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm),m=>m[1]);
  const diagnostics=Array.from(s.text.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm),m=>m[1]);
  if(audits.length!==[9,2,4][i]||imported.length!==audits.length||diagnostics.length!==0||importedChecks.length!==[0,3,0][i])throw Error("Exact audited and diagnostic vectors");
  if(imported.some(n=>!full.some(x=>x.driver_declaration_name===n)))throw Error("Imported audits must name actual named wrappers");
  if(importedChecks.some(q=>!full.some(x=>q==="#check "+x.driver_declaration_name)))throw Error("Literal imported check declaration");
  const bindings=audits.map((n,j)=>({declaration_visibility:"public",user_qualified_name:n,qualified_name:n,source_directive:directives[j],type_check_command:"#check @"+n,imported_wrapper_qualified_name:imported[j],literal_typed_driver:d.identity}));
  return {module,relative_source:module.replace(/\./g,"/")+".lean",source_identity:s.identity,full_source_utf8:s.text,imports:Array.from(s.text.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),exact_ordered_audit_names:audits,exact_ordered_imported_audit_names:imported,expected_audit_count:audits.length,expected_imported_audit_count:imported.length,audit_bindings:bindings,literal_audit_directives:directives,imported_api_bindings:[],imported_type_check_names:full.map(x=>x.name),imported_audit_source_utf8:d.text,imported_audit_source_identity:d.identity,audit_template_qualification:"LITERAL_REVIEWED_COMPLETE_NAMED_AND_ANONYMOUS_TYPE_ASSERTIONS_AND_FULLY_QUALIFIED_AUDIT_NAMES",verification_scope:"FRESH_REVIEWED_ORIGINAL196_NINE_OUTPUT_GRAMMAR_AND_BAD_CELL_PROFILE",proof_claim:claims[i],predecessor:null,original_catalog_sequence:null,full_topological_sequence:i+1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",data_only:false,full_imported_type_assertions:full,literal_diagnostic_directives:diagnostics,ordered_diagnostic_names:[],literal_imported_check_directives:importedChecks,imported_anonymous_type_assertion_count:anonymous[i].length,source_review:sourceReview.rows[i]};
 });
 const deps=[];rows.forEach((r,i)=>rows.slice(0,i).forEach((p,j)=>{if(r.imports.includes(p.module))deps.push({consumer_index:i+1,provider_index:j+1,module:p.module,source:p.source_identity,required_status:"REQUIRE_FULL_PASS"});}));
 if(deps.length!==1||deps[0].consumer_index!==2||deps[0].provider_index!==1)throw Error("Exact one selected edge");
 return {schema:"FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1",status:"THREE_EXACT_REVIEWED_FRESH_SOURCES_CURRENT27_NATIVE_PENDING",source_count:3,sources:rows,copied_context_count:27,actual_selected_required_union:27,retained_unused_providers:0,total_union_after_all_selected_PASS:30,audit_vector:rows.map(x=>x.expected_audit_count),imported_audit_vector:rows.map(x=>x.expected_imported_audit_count),imported_full_type_vector:rows.map(x=>x.full_imported_type_assertions.length),imported_literal_check_vector:rows.map(x=>x.literal_imported_check_directives.length),ordered_inline_audits:rows.flatMap(x=>x.exact_ordered_audit_names),ordered_imported_audits:rows.flatMap(x=>x.exact_ordered_imported_audit_names),selected_target_dependencies:deps,source_review:sourceReview,p196_impossibility_claims:0,qualification:"All three source bytes and complete imported drivers remain literal. Full-type metadata distinguishes anonymous definitional examples from named wrappers and preserves three literal imported #check directives. Only the exact27 accepted copies are installed."};
}
