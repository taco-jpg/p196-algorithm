function checkComposition(input,u){
 const checks=[], check=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence}); if(!pass)throw Error(name);};
 const {source,audit,sourcePin,auditPin,interfaces,graph,all,parentOriginals,root95Peer}=input;
 const ident=(t,p)=>u.bytes(t)===p.bytes && u.sha256(t)===p.sha256 && u.git(t)===p.blob;
 check("new_source_full_identity",ident(source,sourcePin),sourcePin);
 check("new_audit_full_identity",ident(audit,auditPin),auditPin);
 check("two_full14_full17_endpoints",u.eq(interfaces.map(x=>x.explicit_inputs),[14,17]),interfaces.map(x=>x.name));
 check("full_audit_types",interfaces.every(x=>x.source_audit_type_literal_after_trim),true);
 check("all31_ordered_audit_inputs",interfaces.every(x=>audit.includes(x.complete_audit_application)),interfaces.map(x=>x.ordered_inputs));
 check("qualified_axiom_queries",interfaces.every(x=>audit.includes(x.qualified_axiom_query)),true);
 check("no_proof_escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/).test(source),true);
 check("strict_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"),true);
 check("no_linter_resource_override",!(/set_option\s+(?:max|linter|diagnostics|trace)/).test(source),true);
 check("no_independent_witness_choice",!(/\b(?:choose|Classical\.choose)\b/).test(source),true);
 check("no_scalar_reclassification",!(/^private theorem/m).test(source),true);
 check("no_new_definitions",!(/^(?:def|abbrev|structure|inductive)\b/m).test(source),true);
 check("both_conclusions_false",interfaces.every(x=>x.complete_type.endsWith(": False")),true);
 check("first_same_two_step_bound",source.includes("u v q LU LV L haU uv vq sourcePrefix"),true);
 check("whole_data_retained_consumer",source.includes("q r L N data upper"),true);
 check("both_second_cases_same_chain",source.split("u v w q LU LV LW L haU uv vw wq qPrefix").length===3,true);
 check("complete_profile_supplied",source.includes("profileData columns fourth"),true);
 check("retained_not_eight_applied",source.includes("exact boundedData.2.2.1 qFourth"),true);
 check("graph_exact_size_and_acyclic",graph.project_nodes===13&&graph.project_edges===19&&graph.topological_order.length===13&&graph.external_edges.length===1,graph);
 check("literal_six_historical_suppliers",u.eq(all.slice(0,6).map(x=>({module:x.module,pin:x.pin})),parentOriginals.map(x=>({module:x.module,pin:x.source.pin})))&&graph.historical_original_nodes===6,true);
 check("root95_genuine_peer",root95Peer.status==="PASS"&&root95Peer.checks_failed===0,{passed:root95Peer.checks_passed,failed:root95Peer.checks_failed});
 check("measured72_unmodified",source.includes("excluded from the measured72 native scope"),true);
 for(const x of all) check("source_identity:"+x.module,ident(x.complete_text,x.pin),x.pin);
 return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}
