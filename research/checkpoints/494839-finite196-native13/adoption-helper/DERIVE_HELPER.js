function deriveNative13AdoptionHelper(d,H){
 if(!d.observer_peer||!/^[0-9a-f]{40}$/.test(d.observer_peer.git_blob))throw Error("Final Root observer peer is required before helper assembly");
 const original=d.old_source,mark="function buildFinite196Native12Adoption(input){",pos=original.indexOf(mark);
 if(pos<0)throw Error("Missing exact Native12 data-only donor entry");
 const oldBindings=d.old_bindings,b=JSON.parse(JSON.stringify(oldBindings));
 b.schema="P196_FINITE196_NATIVE13_ADOPTION_BINDINGS_V1";
 b.plan=d.plan.pin;b.observer=d.observer;b.observer_schema=d.observer_schema;b.observer_peer=d.observer_peer;
 b.prior_providers=d.providers.pin;b.prior_consumption=d.current.pin;b.prior_adoption=d.held_adoption.pin;
 b.prior_native12_adoption=d.native12_adoption.pin;
 b.origin={run_id:53162233034,job_id:164625192905,head:"3b1321432fe1808058a2eff4115e945ed863da5d",stage:"f754cf07c7a5568022ea934d211a6ec91b4d389f",attempt:1,run_number:1};
 b.expected_counts=d.plan.data.counts;
 b.parent_schemas={providers:"P196_ACTUAL130_QUALIFIED_PROVIDER_TABLE_V1",current:"P196_CURRENT_ORIGINAL1036_CONSUMPTION_V1",adoption:"P196_HELD_BASE_SAFETY_TYPE1_ROOT_ADOPTION_V1"};
 b.historical_native11_pre_entry=d.plan.data.historical_native11_pre_entry;
 const edits=[];let s=original;
 function one(before,after,label){const at=s.indexOf(before);if(at<0||s.indexOf(before,at+before.length)>=0)throw Error("Nonunique adopter edit "+label);edits.push({label,at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}
 one("const NATIVE12_ADOPTION_BINDINGS="+JSON.stringify(oldBindings)+";","const NATIVE13_ADOPTION_BINDINGS="+JSON.stringify(b)+";","exact final origin and current130 data authority");
 function bodyAll(before,after,label){let cur=s.indexOf(mark),n=0;if(cur<0)cur=s.indexOf("function buildFinite196Native13Adoption(input){");for(;;){const at=s.indexOf(before,cur);if(at<0)break;edits.push({label:label+" #"+(++n),at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);cur=at+after.length;}if(!n)throw Error("Missing adopter body identity "+label);}
 bodyAll("Native12","Native13","current helper entry and label");
 bodyAll("NATIVE12","NATIVE13","current result schema");
 bodyAll("native12","native13","current evidence keys");
 bodyAll("1033","1036","current exact consumption baseline");
 bodyAll("127","130","current exact provider baseline");
 bodyAll("70841304","72790536","current exact object bytes");
 one('const priorAdoption=read(D.prior_adoption,"prior Native10 adoption",B.prior_adoption);','const priorAdoption=read(D.prior_adoption,"prior separate held BaseSafety adoption",B.prior_adoption);',"distinct prior adoption authority");
 one('exact(plan.baseline.native10_adoption,B.prior_adoption,"plan Native10 admission");',
     'exact(plan.baseline.held_base_safety_adoption,B.prior_adoption,"plan separate held BaseSafety admission");\n  exact(prior.native12_adoption,B.prior_native12_adoption,"retained Native12 admission authority");\n  exact(plan.baseline.native12_adoption,B.prior_native12_adoption,"plan retained Native12 authority");\n  exact(priorAdoption.prior_native12_adoption,B.prior_native12_adoption,"held adoption prior Native12 authority");\n  exact(plan.held_base_safety_actual_authority.adoption,B.prior_adoption,"exact separately qualified source and corrected-type origin");\n  exact(plan.held_base_safety_actual_authority.source_consumption_delta,0,"held qualification consumes no additional source");',
     "preserve independent Native12 and held source/type authority");
 one('prior_actual130:B.prior_providers,prior_adoption:B.prior_adoption,',
     'prior_actual130:B.prior_providers,prior_adoption:B.prior_adoption,\n    prior_native12_adoption:B.prior_native12_adoption,',
     "explicit retained Native12 adoption pin");
 one('closed_original_routes:copy(priorAdoption.closed_original_routes),',
     'closed_original_routes:copy(priorAdoption.closed_original_routes),\n    additional_prior_closed_routes:copy(priorAdoption.additional_closed_routes),',
     "retain separate closed Native11 Native12 and held-type history");

 one('targets.length===3','targets.length===B.expected_counts.new_sources',"exact frozen source-list cardinality");
 one('["P196_NATIVE13_COMPLETE_CURRENT_MEMBER_READBACK_V1","ALL_CURRENT_MEMBERS_BYTE_EXACT",refs.inventory]',
     '["P196_FINITE196_NATIVE13_CURRENT_MEMBER_READBACK_V1","ALL_CURRENT_MEMBER_BYTES_HASH_MATCH",refs.inventory]',
     "actual Root current-member readback schema and status");
 one('exact([rb.file_count,rb.unique_blob_count,rb.total_bytes],[inv.file_count,inv.unique_blob_count,inv.total_bytes],"readback totals");',
     'exact([rb.member_count,rb.unique_blob_count,rb.total_bytes],[inv.file_count,inv.unique_blob_count,inv.total_bytes],"readback totals");\n  exact(custody.member_readback,D.member_readback.pin,"Root authenticated exact readback document");\n  exact([rb.run_id,rb.job_id,rb.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"readback original origin");\n  exact([rb.physical_commit,rb.raw_tree],[custody.physical_commit,inv.raw_tree],"readback physical original bytes");',
     "exact actual member_count and authenticated readback origin");
 one('exact(row.actual,row.pin,"complete actual bytes "+row.path);',
     'exact(row.status,"WHOLE_CURRENT_BYTES_MATCH","Root complete actual-byte match "+row.path);',
     "literal Root whole-byte row attestation under exact custody pin");
 let f=original,r=s;for(const e of edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before)throw Error("Adopter forward");f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}for(const e of [...edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after)throw Error("Adopter inverse");r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 if(f!==s||r!==original)throw Error("Adopter whole inversion");
 return {bindings:b,source:s,inverse:{schema:"P196_NATIVE13_ADOPTION_HELPER_COMPLETE_INVERSE_V1",before:H.textPin(original),after:H.textPin(s),before_utf8:original,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true,actual_helper_invocations:0}};
}