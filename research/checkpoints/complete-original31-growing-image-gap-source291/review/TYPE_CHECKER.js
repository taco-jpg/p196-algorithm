function review291(I,R){
 const checks=[];const J=JSON.stringify;
 const check=(name,actual,expected=true)=>checks.push({name,status:J(actual)===J(expected)?"PASS":"FAIL",actual,expected});
 const eq=(a,b)=>J(R.normalizer(I.definitions)(a))===J(R.normalizer(I.definitions)(b));
 const forall=d=>d.groups.reduceRight((a,g)=>["bind","∀",g.name,g.ast,a],d.resultAst);
 const names=["concrete_complete31_growing_image_first_palindrome","complete31_growing_image_is_not_a_lychrel_certificate","concrete_image_outside_actual196_orbit"];
 const publics=names.map(n=>R.declaration(I.source,n));
 check("current_public_arities",publics.map(d=>d.groups.length),[0,1,2]);
 for(const d of publics){
   const l=R.declaration(I.audit,d.name+"_literal");
   check("full_type:"+d.name,eq(forall(d),forall(l)));
   check("literal_body:"+d.name,l.body,"by\n  exact "+d.name+(d.groups.length?" "+d.groups.map(g=>g.name).join(" "):""));
 }
 const old=R.declaration(I.headten,"same_complete_phase_b_transient_reflected_carries");
 const oldLit=R.declaration(I.headtenAudit,"literal_same_complete_phase_b_transient_reflected_carries");
 const current=R.defFrom(I.source,"Original31Data");
 const parts=[];let a=current.ast;
 while(a[0]==="op"&&a[1]==="∧"){parts.push(a[2]);a=a[3];}parts.push(a);
 check("original31_parameter_count",current.params.length,7);
 check("admitted_original31_arity",old.groups.length,31);
 check("admitted_literal31_arity",oldLit.groups.length,31);
 check("complete24_conjuncts",parts.length,24);
 for(let k=0;k<7;k++){
   check("same_original_parameter:"+k,current.params[k],old.groups[k].name);
   check("literal_parameter_type:"+k,eq(old.groups[k].ast,oldLit.groups[k].ast));
 }
 for(let k=0;k<24;k++){
   const g=old.groups[k+7],l=oldLit.groups[k+7];
   check("current_to_original_guard:"+g.name,eq(parts[k],g.ast));
   check("current_to_admitted_literal_guard:"+g.name,eq(parts[k],l.ast));
 }
 for(const [name,body] of Object.entries(I.directDefinitions)){
   const d=R.defFrom(body,name);check("direct_definition:"+name,eq(d.ast,I.definitions[name].ast));
   check("direct_definition_parameters:"+name,d.params,I.definitions[name].params);
 }
 for(const name of ["Original31Data","RealizedOriginal31"]){
   const d=R.defFrom(I.source,name);check("current_definition:"+name,eq(d.ast,I.definitions[name].ast));
   check("current_definition_parameters:"+name,d.params,I.definitions[name].params);
 }
 for(const name of ["admissible_of_fin","next_columns_congr_bounded","transport_table_step"]){
   const d=R.declaration(I.source,name),o=R.declaration(I.source290,name);
   check("zero_credit_copy_header:"+name,d.header,o.header);
   check("zero_credit_copy_body:"+name,d.body,o.body);
 }
 for(const a of I.apis)check("exact_existing_API_header:"+a.name,I.foundation.includes(a.header));
 for(const [label,body] of [["source",I.source],["audit",I.audit]]){
   check(label+"_check_inventory",(body.match(/^#check .+$/gm)||[]).map(s=>s.slice(7)),names.map(n=>n+(label==="audit"?"_literal":"")));
   check(label+"_axiom_inventory",(body.match(/^#print axioms .+$/gm)||[]).map(s=>s.slice(14)),names.map(n=>n+(label==="audit"?"_literal":"")));
   check(label+"_admission_shortcuts_absent",!(/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(R.strip(body))));
 }
 check("source_sole_import",(I.source.match(/^import .+$/gm)||[]),["import HeadTenTransientReflectedCarries"]);
 check("audit_sole_import",(I.audit.match(/^import .+$/gm)||[]),["import OneEightLow111Complete31GrowingImageGapCore"]);
 check("qualified_admissibility",I.source.includes("NormalizationBridge.admissible_congr"));
 check("qualified_orbit_add",I.source.includes("(LychrelCertificates.orbit_add 196 t 6).trans"));
 check("actual_width_argument",I.source.includes("have bounded : t+11≤68"));
 check("finite100_consumed",I.source.includes("exact no_palindrome_through_100 (t+6) timeSmall"));
 check("same_membership_transport",I.source.includes("(congrArg (fun n => orbit n 6) hMembership)"));
 return {schema:"P196_SOURCE291_INDEPENDENT_FULL_TYPE_CHECKS_V1",checks,count:checks.length,failed:checks.filter(x=>x.status!=="PASS").length,author_checker_executed:false,old_suites_executed:0,native:false};
}