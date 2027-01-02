function buildFamilySourceCatalog(i,H) {
 const defs=[
  {role:"k4",module:"P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction",types:10,audits:10,proof:"Exact k=4 original Ready-parent obstruction to the stated single-parent uniqueness guard; no H10 membership, literal196 reachability or all-time safety conclusion."},
  {role:"inverse",module:"P196.OriginalCountObserver.QuietGapInverseStock",types:6,audits:4,proof:"Complete immediate original predecessor grammar for positive zero padding, retaining zero and nine-stock branches, and one genuine safe nine-stock parent for every padding; no uniform ancestry cutoff or literal196 conclusion."},
  {role:"second",module:"P196.OriginalCountObserver.QuietGapResidueParentGuard",types:7,audits:4,proof:"A genuine SAME-successor predecessor with exact count, true center and period-two residue is necessary for full raw equality with each padded family member; no joint-fibre uniqueness, H10 membership or literal196 safety conclusion."},
  {role:"child",module:"P196.OriginalCountObserver.QuietGapNineParentObstruction",types:3,audits:3,proof:"Uniform two-original-step ancestry exclusion for nineParent k only. Other overflow-nine caps, the whole quiet-gap family, and literal196 remain unresolved."}
 ];
 const rows=[],specs=[],drivers={},reviews=[];
 for(let n=0;n<defs.length;n++){
  const d=defs[n],s=i[d.role+"_source"],dr=i[d.role+"_driver"],peer=i[d.role+"_peer"],pd=JSON.parse(peer.text);
  if(JSON.stringify(pd.source)!==JSON.stringify(s.identity)||JSON.stringify(pd.driver)!==JSON.stringify(dr.identity))throw Error("Source peer tuple "+d.role);
  const sourceNs=s.text.match(/^namespace (\S+)$/m)?.[1],driverNs=dr.text.match(/^namespace (\S+)$/m)?.[1];
  if(sourceNs!==d.module||driverNs!==d.module+"Audit")throw Error("Exact namespace "+d.role);
  const directives=s.text.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#print axioms "));
  const inline=directives.map(x=>{const name=x.slice(14);return name.includes(".")?name:sourceNs+"."+name;});
  const imported=dr.text.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#print axioms ")).map(x=>{const n=x.slice(14);return n.includes(".")?n:driverNs+"."+n;});
  if(directives.length!==d.audits||imported.length!==d.audits||imported.some(x=>!x.startsWith(driverNs+".")))throw Error("Audit vector "+d.role);
  const lines=dr.text.split("\n"),typeRows=[];
  for(let j=0;j<lines.length;j++){
   const match=lines[j].match(/^theorem (\w+)/);if(!match)continue;
   let end=j+1;while(end<lines.length&&!/^(?:theorem |#print |end )/.test(lines[end]))end++;
   const command=lines.slice(j,end).join("\n").trimEnd(),at=command.indexOf(":=");
   if(at<0)throw Error("Missing complete assertion body");
   const header=command.slice(0,at).trimEnd(),name=driverNs+"."+match[1];
   typeRows.push({name,header,command,kind:"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER",header_identity:H(header),command_identity:H(command)});
  }
  if(typeRows.length!==d.types)throw Error("Full type vector "+d.role);
  const imports=s.text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  const bindings=inline.map((name,k)=>({declaration_visibility:"public",user_qualified_name:name,qualified_name:name,source_directive:directives[k],type_check_command:"#check @"+name,imported_wrapper_qualified_name:imported[k],literal_typed_driver:dr.identity}));
  const review={source:s.identity,driver:dr.identity,peer:peer.identity,status:"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING",reviewer:"Root",complete_source_API:pd.complete_API||pd.complete_api,mandatory_source_route:pd.mandatory_route||(d.role==="child"?JSON.parse(i.child_index.text).mandatory_parent_route:null)};
  const row={module:d.module,relative_source:d.module.replace(/\./g,"/")+".lean",source_identity:s.identity,full_source_utf8:s.text,imports,exact_ordered_audit_names:inline,exact_ordered_imported_audit_names:imported,expected_audit_count:d.audits,expected_imported_audit_count:d.audits,audit_bindings:bindings,literal_audit_directives:directives,imported_api_bindings:[],imported_type_check_names:typeRows.map(x=>x.name),imported_audit_source_utf8:dr.text,imported_audit_source_identity:dr.identity,audit_template_qualification:"LITERAL_REVIEWED_COMPLETE_TYPE_ASSERTIONS_AND_FULLY_QUALIFIED_AUDIT_NAMES",verification_scope:"FRESH_REVIEWED_ORIGINAL196_QUIET_GAP_FAMILY_BOUNDARY",proof_claim:d.proof,predecessor:null,original_catalog_sequence:null,full_topological_sequence:n+1,native_entries_at_preparation:0,entry_kind:"FRESH_ORIGINAL_FIRST_COMPILATION",data_only:false,full_imported_type_assertions:typeRows,literal_diagnostic_directives:[],ordered_diagnostic_names:[],source_review:review};
  rows.push(row);reviews.push(review);
  specs.push({module:row.module,source:row.source_identity,imports,audits:inline,imported_audits:imported,verification_scope:row.verification_scope,proof_claim:d.proof,predecessor:null,type_checks:row.imported_type_check_names,full_imported_type_assertions:typeRows,imported_driver:dr.identity,diagnostic_directives:[],diagnostic_names:[],data_only:false});
  drivers[row.module]={bindings,text:dr.text,identity:dr.identity,full_type_assertions:typeRows};
 }
 const sourceReview={status:"FOUR_EXACT_FAMILY_SOURCES_DISTINCT_REVIEWS_CLOSED_NATIVE_PENDING",selected_source_ids:rows.map(x=>x.source_identity.git_blob),rows:reviews};
 const catalog={schema:"FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1",status:"FOUR_EXACT_PEER_CLOSED_FAMILY_SOURCES_NATIVE_PENDING",source_count:4,sources:rows,copied_context_count:30,actual_selected_required_union:30,retained_unused_providers:0,total_union_after_all_selected_PASS:34,audit_vector:[10,4,4,3],imported_audit_vector:[10,4,4,3],imported_full_type_vector:[10,6,7,3],ordered_inline_audits:rows.flatMap(x=>x.exact_ordered_audit_names),ordered_imported_audits:rows.flatMap(x=>x.exact_ordered_imported_audit_names),selected_target_dependencies:rows.flatMap((t,idx)=>rows.slice(0,idx).flatMap((p,pidx)=>t.imports.includes(p.module)?[{consumer_index:idx+1,provider_index:pidx+1,module:p.module,source:p.source_identity,required_status:"REQUIRE_FULL_PASS"}]:[])),source_review:sourceReview,p196_impossibility_claims:0,qualification:"Four independently reviewed fresh family-boundary sources share the exact accepted30 context. Target4 requires the exact same-run target2 full three-stage PASS and both immutable artifact carriers before its first entry. Every source still requires its own original compiler, same-object official checker, and literal full-type imported audit."};
 return {catalog,specs,drivers,sourceReview};
}
