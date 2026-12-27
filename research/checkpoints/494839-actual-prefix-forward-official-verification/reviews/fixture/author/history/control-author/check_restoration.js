function verifyForwardOfficialProjection(B, M, C, inverse) {
 const checks=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 check("scope",same(M.scope,C.scope));check("inert",M.ready===false);
 check("schema/status",M.schema===C.restoration_schema&&M.status===C.restoration_status);
 check("one exact source",M.subjects.length===1&&M.subjects[0].source.git_blob==="833866648ac7576893da7d2960736e2f97e4bd41");
 for(const [key,value] of Object.entries(C.subjects[0]))check("subject/"+key,same(M.subjects[0][key],value));
 for(const key of ["foundation_bundle","prior_official","limits","official_success_authentication_basis","qualified_forward_original","external"])check("unchanged/"+key,same(M[key],B[key]));
 check("empty nonfoundation original selection",same(M.original_objects,[]));check("empty selected official",same(M.selected_official_modules,[]));
 check("complete diagnostic history",same(M.prior_forward_diagnostic,C.prior_forward_diagnostic));
 check("preserved previous history",same(M.history.complete_previous_history,B.history));
 check("preserved previous subject",same(M.history.previous_subjects,B.subjects));
 check("preserved previous original row",same(M.history.previous_original_objects,B.original_objects));
 check("checkpoint",M.source_checkpoint===C.source_checkpoint&&M.source_checkpoint_role==="BASE_ONLY");
 check("fixed35",M.required_synthetic_cases===35&&M.stage_needs.required_synthetic_cases===35);
 check("three prints",M.subjects[0].axiom_commands.length===3);
 check("history axiom names",same(M.subjects[0].axiom_commands,M.prior_forward_diagnostic.axioms.map(x=>x.declaration)));
 check("qualified prior status",M.subjects[0].prior_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY");
 check("current official uninvoked",M.subjects[0].current_verification_status==="NOT_INVOKED");
 check("raw subject not imported",!M.foundation_bundle.selected.some(x=>x.module===M.subjects[0].module));
 check("23 foundation rows",M.foundation_bundle.selected.length===23);
 M.foundation_bundle.selected.forEach((row,i)=>check("complete original/"+row.module,same(row,B.foundation_bundle.selected[i])));
 check("24-node import graph",Object.keys(M.imports).length===24);
 for(const [module,imports]of Object.entries(M.imports))check("unchanged imports/"+module,same(imports,B.imports[module]));
 check("late subject excluded",!Object.hasOwn(M.imports,"P196.W20ScalarT240.LatePrefixTransport"));
 const reached=new Set();function visit(module){if(reached.has(module))return;check("known node/"+module,Object.hasOwn(M.imports,module));reached.add(module);M.imports[module].filter(x=>x.startsWith("P196.")).forEach(visit);}visit(M.subjects[0].module);
 check("reachable24",reached.size===24);check("exact graph",Object.keys(M.imports).every(x=>reached.has(x)));
 check("closed source peer",M.source_reviews.length===1&&M.source_reviews[0].git_blob===M.subjects[0].source_peer.git_blob);
 let forward=JSON.parse(JSON.stringify(B));for(const op of inverse.operations){check("inverse before/"+op.field,Object.hasOwn(forward,op.field)===op.before_present&&(!op.before_present||same(forward[op.field],op.before)));if(op.after_present)forward[op.field]=op.after;else delete forward[op.field];}
 check("whole forward",same(forward,M));let restored=JSON.parse(JSON.stringify(M));for(const op of [...inverse.operations].reverse()){if(op.before_present)restored[op.field]=op.before;else delete restored[op.field];}check("whole inverse",same(restored,B));
 return {schema:"p196-forward-official-projection-comparison-v1",status:"PASS",check_count:checks.length,checks,source_execution:0,controller_execution:0,original_payload_reads:0};
}