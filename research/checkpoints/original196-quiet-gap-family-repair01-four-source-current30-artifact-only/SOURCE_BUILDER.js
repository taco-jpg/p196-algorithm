function buildFamilyRepairFourSources(B,H) {
 const selection=JSON.parse(B.selection.text), providers=JSON.parse(B.providers.text);
 const roles=["inverse","second","cap","joint"], typeVector=[6,7,9,8], auditVector=[4,4,5,8];
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
 const rows=[],specs=[],drivers={},reviews=[];
 for(let n=0;n<roles.length;n++){
  const role=roles[n],d=selection.rows[n],s=B[role+"_source"],dr=B[role+"_driver"];
  if(d.role!==role||!eq(d.source,s.identity)||!eq(d.driver,dr.identity)||d.source_review.status!=="CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING")throw Error("Exact selected source/review "+role);
  if(!eq(H(s.text),s.identity)||!eq(H(dr.text),dr.identity))throw Error("Exact complete UTF8 "+role);
  const sourceNs=s.text.match(/^namespace (\S+)$/m)?.[1],driverNs=dr.text.match(/^namespace (\S+)$/m)?.[1];
  if(sourceNs!==d.module||driverNs!==d.module+"Audit")throw Error("Exact namespace "+role);
  const directives=Array.from(s.text.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm),x=>x[1]);
  const inline=directives.map(x=>{const name=x.replace(/^#print\s+axioms\s+/,"");return name.includes(".")?name:sourceNs+"."+name;});
  const imported=Array.from(dr.text.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm),x=>x[1]).map(x=>x.includes(".")?x:driverNs+"."+x);
  if(directives.some(x=>/[\r\n]/.test(x))||directives.length!==auditVector[n]||imported.length!==auditVector[n]||imported.some(x=>!x.startsWith(driverNs+".")))throw Error("Exact audit vector/names "+role);
  const lines=dr.text.split("\n"),types=[];
  for(let j=0;j<lines.length;j++){
   const match=lines[j].match(/^theorem (\w+)/);if(!match)continue;
   let end=j+1;while(end<lines.length&&!/^(?:theorem |#print |end )/.test(lines[end]))end++;
   const command=lines.slice(j,end).join("\n").trimEnd(),at=command.indexOf(":=");
   if(at<0)throw Error("Full assertion body");
   const header=command.slice(0,at).trimEnd();
   types.push({name:driverNs+"."+match[1],header,command,kind:"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER",header_identity:H(header),command_identity:H(command)});
  }
  if(types.length!==typeVector[n])throw Error("Full type count "+role);
  const imports=Array.from(s.text.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]);
  const diagnostics=Array.from(s.text.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm),x=>x[1]);
  if(diagnostics.length!==0)throw Error("Unchanged source diagnostics expected empty "+role);
  const bindings=inline.map((name,k)=>({declaration_visibility:"public",user_qualified_name:name,qualified_name:name,source_directive:directives[k],type_check_command:"#check @"+name,imported_wrapper_qualified_name:imported[k],literal_typed_driver:dr.identity}));
  const review=d.source_review;
  if(!eq(review.source,s.identity)||!eq(review.driver,dr.identity))throw Error("Review source/driver identity "+role);
  const row={module:d.module,relative_source:d.module.replace(/\./g,"/")+".lean",source_identity:s.identity,full_source_utf8:s.text,imports,exact_ordered_audit_names:inline,exact_ordered_imported_audit_names:imported,expected_audit_count:auditVector[n],expected_imported_audit_count:auditVector[n],audit_bindings:bindings,literal_audit_directives:directives,imported_api_bindings:[],imported_type_check_names:types.map(x=>x.name),imported_audit_source_utf8:dr.text,imported_audit_source_identity:dr.identity,audit_template_qualification:"LITERAL_REVIEWED_COMPLETE_TYPE_ASSERTIONS_AND_FULLY_QUALIFIED_AUDIT_NAMES",verification_scope:"FRESH_REVIEWED_ORIGINAL196_QUIET_GAP_FAMILY_BOUNDARY",proof_claim:d.proof_claim,predecessor:d.predecessor,original_catalog_sequence:null,full_topological_sequence:n+1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",data_only:false,full_imported_type_assertions:types,literal_diagnostic_directives:diagnostics,ordered_diagnostic_names:[],source_review:review};
  rows.push(row);reviews.push(review);
  specs.push({module:row.module,source:row.source_identity,imports,audits:inline,imported_audits:imported,verification_scope:row.verification_scope,proof_claim:row.proof_claim,predecessor:row.predecessor,type_checks:row.imported_type_check_names,full_imported_type_assertions:types,imported_driver:dr.identity,diagnostic_directives:[],diagnostic_names:[],data_only:false});
  drivers[row.module]={bindings,text:dr.text,identity:dr.identity,full_type_assertions:types};
 }
 const copies=providers.accepted_pairs.concat(providers.compiled_proof_providers), initial=new Map(copies.map(p=>[p.module,p])), nodes=new Map(copies.concat(rows).map(p=>[p.module,p])), used=new Set();
 function visit(module){if(!module.startsWith("P196.")||used.has(module))return;const p=nodes.get(module);if(!p)throw Error("Missing exact import "+module);used.add(module);for(const dep of p.imports)visit(dep);}
 rows.forEach(r=>visit(r.module));
 if(copies.length!==30||copies.some(p=>!used.has(p.module))||used.size!==34)throw Error("Exact SAME30 required union");
 const edges=rows.flatMap((t,idx)=>rows.slice(0,idx).flatMap((p,pidx)=>t.imports.includes(p.module)?[{consumer_index:idx+1,provider_index:pidx+1,module:p.module,source:p.source_identity,required_status:"REQUIRE_FULL_PASS"}]:[]));
 if(!eq(edges.map(e=>[e.consumer_index,e.provider_index]),[[3,1],[4,2]]))throw Error("Exact two selected edges");
 const sourceReview={status:"FOUR_EXACT_FAMILY_REPAIR01_SOURCES_DISTINCT_REVIEWS_CLOSED_NATIVE_PENDING",selected_source_ids:rows.map(x=>x.source_identity.git_blob),rows:reviews,measured_predecessor_run:selection.measured_predecessor_run,unchanged_children_parent_qualification:selection.unchanged_children_parent_qualification};
 const catalog={schema:"FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1",status:"FOUR_EXACT_PEER_CLOSED_FAMILY_REPAIR01_SOURCES_NATIVE_PENDING",source_count:4,sources:rows,copied_context_count:30,actual_selected_required_union:30,retained_unused_providers:0,total_union_after_all_selected_PASS:34,audit_vector:auditVector,imported_audit_vector:auditVector,imported_full_type_vector:typeVector,ordered_inline_audits:rows.flatMap(x=>x.exact_ordered_audit_names),ordered_imported_audits:rows.flatMap(x=>x.exact_ordered_imported_audit_names),selected_target_dependencies:edges,source_review:sourceReview,p196_impossibility_claims:0,qualification:"Two genuine measured parent repairs and two unchanged, never-entered child sources share the literal accepted30 context. Child3 requires selected parent1 and child4 requires selected parent2, each with SAME-run full three-stage PASS and both immutable carriers before first entry. All four selected source hashes are fresh; no old global source file is overwritten and no held continuation is used."};
 return {catalog,specs,drivers,sourceReview,union:{copied_modules:copies.map(p=>p.module),selected_modules:rows.map(p=>p.module),count:30,full_count:34,edges,all_copies_used:true}};
}
