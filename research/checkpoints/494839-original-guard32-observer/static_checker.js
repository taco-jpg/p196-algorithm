function checkObserver32(X,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=H.equal,P=X.plan,M=X.manifest,S=X.source;
 const between=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error(a);return s.slice(i,j);};
 let f=X.parentSource,r=S;
 for(const q of X.inverse.regions){ok("Forward "+q.label,f.slice(q.start_utf16,q.start_utf16+q.before.length)===q.before);f=f.slice(0,q.start_utf16)+q.after+f.slice(q.start_utf16+q.before.length);}
 for(const q of [...X.inverse.regions].reverse()){ok("Reverse "+q.label,r.slice(q.start_utf16,q.start_utf16+q.after.length)===q.after);r=r.slice(0,q.start_utf16)+q.before+r.slice(q.start_utf16+q.after.length);}
 ok("Whole source inverse",f===S&&r===X.parentSource&&X.inverse.regions.length===30);
 ok("Integrity helpers literal",S.slice(0,S.indexOf("async function observeOriginalGuard32"))===X.parentSource.slice(0,X.parentSource.indexOf("async function observeOriginalGuard31")));
 ok("Byte JSON audit readers literal",between(S," async function bytes("," const expectedCatalogue=")===between(X.parentSource," async function bytes("," const expectedCatalogue="));
 ok("Old49 reader body literal",between(S," const restored=[],ready=new Set();",X.addedBlock)===between(X.parentSource," const restored=[],ready=new Set();"," const savedRestored=[...restored];"));
 const gate=between(X.parentSource," for(const t of P.targets){","\n if(!complete){").replace("/p196-original-guard31-","/p196-original-guard32-").replace("ORIGINAL_GUARD31_SOURCE_BUILD","ORIGINAL_GUARD32_SOURCE_BUILD");
 ok("Whole source type disposition gate",between(S," for(const t of P.targets){","\n if(!complete){")===gate);
 ok("Incomplete evidence branch literal",between(S,"\n if(!complete){",' ok("Batch exact origin/control identities"')===between(X.parentSource,"\n if(!complete){",' ok("Batch exact origin/control identities"'));
 ok("Added31 block exact",S.includes(X.addedBlock));
 const pf=JSON.parse(JSON.stringify(X.parentPlan)),pr=JSON.parse(JSON.stringify(P));
 for(const q of X.planInverse.operations){ok("Plan forward "+q.key,eq(pf[q.key],q.before)&&Object.prototype.hasOwnProperty.call(pf,q.key)===q.before_present);if(q.after_present)pf[q.key]=q.after;else delete pf[q.key];}
 for(const q of [...X.planInverse.operations].reverse()){ok("Plan reverse "+q.key,eq(pr[q.key],q.after)&&Object.prototype.hasOwnProperty.call(pr,q.key)===q.after_present);if(q.before_present)pr[q.key]=q.before;else delete pr[q.key];}
 ok("Whole plan inverse",eq(pf,P)&&eq(pr,X.parentPlan)&&X.planInverse.operations.length===24);
 for(const k of ["providers","prior_descriptor","restoration_helper","prior_carrier_catalog","prior_catalogue_metadata","adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28","saved_affine","adopted_guard30"])ok("Inherited "+k,eq(P[k],X.parentPlan[k]));
 for(const [k,raw]of [["controller",X.controller],["authority",X.authorityRaw],["workflow",X.workflow]])ok("Frozen "+k,eq(P.frozen[k],H.textPin(raw)));
 ok("Exact manifest",eq(P.manifest,H.textPin(X.manifestRaw)));
 ok("Exact counts",eq(P.counts,M.counts)&&P.targets.length===17&&P.counts.restored_qualified_objects===50&&P.counts.new_public_types===89&&P.counts.total_source_ordered_axioms===67);
 ok("Exact byte scope",P.counts.restored_object_bytes===35332896&&P.counts.saved_git_payload_bytes===26033273&&P.counts.source_bytes===224038&&P.counts.driver_bytes===89173);
 for(let j=0;j<P.targets.length;j++){const t=P.targets[j],m=M.build_order[j],d=M.public_type_audits_by_module[m.module];ok(j+" source imports driver",eq(t.source,m.source)&&eq(t.imports,m.imports)&&eq(t.driver,d));ok(j+" complete audit order",eq(t.ordered_audits,m.audits)&&eq(t.literal_ordered_audits,m.literal_ordered_audits));ok(j+" current source API peer",eq(t.source_api,m.author_api)&&eq(t.closed_source_peer,m.independent_peer));}
 ok("Exact added31 result",eq(P.adopted_guard31.expected_result,X.controlApi.output_contract.added31_result));
 ok("One exact Growth provider",eq(P.adopted_guard31.providers,X.descriptor.providers)&&P.adopted_guard31.providers.length===1&&P.adopted_guard31.providers[0].index===49);
 ok("Exact helper descriptor and snapshot",eq(P.adopted_guard31.helper,M.adopted_guard31_helper)&&eq(P.adopted_guard31.descriptor,M.adopted_guard31_descriptor)&&eq(P.guard31_consumption_snapshot,M.guard31_consumption_snapshot));
 ok("Exact original31 partition",P.adopted_guard31.original_partition.admissions.length===1&&P.adopted_guard31.original_partition.rejected.length===1&&P.adopted_guard31.original_partition.consumed.length===2&&P.adopted_guard31.original_partition.uninvoked_sources.length===12);
 ok("Old38 omission only",P.providers.length===38&&P.omission_contract.allowed_payloads===38&&P.omission_contract.payload_bytes===20377817&&P.omission_contract.additional_saved_object_count===12&&P.omission_contract.additional_saved_object_bytes===5655456);
 const a='save(OUT/"INPUTS_VERIFIED.json",',i=X.controller.indexOf(a)+a.length,j=X.controller.indexOf(')\n    return m',i);
 const emitted=JSON.parse(X.controller.slice(i,j).replace(/m\["([^"]+)"\]/g,(_,k)=>JSON.stringify(M[k])));
 const z=' eq("Actual current input verification",iv,',u=S.indexOf(z)+z.length,v=S.indexOf(');',u);
 const expected=Function("m","P","return("+S.slice(u,v)+");")(M,P);
 ok("Whole43-field current input record",Object.keys(emitted).length===43&&eq(emitted,expected));
 ok("Current947 context",P.current_inputs_verified.excluded_source_count===947&&eq(P.current_consumption_context,M.current_consumption_context));
 ok("Schema current input",X.schema.input.schema==="P196_GUARD32_ORIGINAL_RESULT_INPUT_V1"&&eq(X.schema.expected_plan,X.planPin));
 ok("Schema current output",X.schema.output.schema==="P196_GUARD32_RESULT_OBSERVER_REPORT_V1");
 ok("All recorded focused cases pass",X.results.cases.length>=5&&X.results.cases.every(x=>x.pass&&x.actual32_evidence_used===false&&x.source_provider_type_or_endpoint_execution===0));
 return{schema:"P196_GUARD32_OBSERVER_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{text_checks:1,actual32_evidence:0,source_provider_type_endpoint_ref:0}};
}
