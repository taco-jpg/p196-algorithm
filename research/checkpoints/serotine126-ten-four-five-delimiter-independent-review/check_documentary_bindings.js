function checkDelimiterDocuments(input,sourceResult,H){
 const checks=[],C=(id,pass)=>checks.push({id,pass:!!pass}),E=(a,b)=>JSON.stringify(a)===JSON.stringify(b),D=input.author_documents,J=n=>JSON.parse(D[n].content);
 for(const[n,r]of Object.entries(D)){const p=H(r.content);C("document pin "+n,E(p,r.pin)&&p.git_blob===r.reported_git&&r.exact===true);}
 const a=J("API_BINDINGS.json"),d=J("SOURCE_DELTA.json"),u=J("AUTHOR_INPUTS.json"),f=J("STATIC_FINDING_AND_PROVENANCE.json"),q=J("AUTHOR_CHECKS.json"),m=J("INPUT_MANIFEST.json"),c=J("CHECKPOINT.json"),r=J("PUBLICATION_READBACK.json"),e=sourceResult.endpoints[0];
 C("current paired API origins",a.source.commit===input.current_source.commit&&a.audit.commit===input.current_audit.commit&&E(a.endpoints,sourceResult.endpoints)&&a.module===sourceResult.module);
 for(const role of["source","audit"]){const x=input["current_"+role];C("current API pin "+role,a[role].path===x.path&&a[role].bytes===x.pin.bytes&&a[role].sha256===x.pin.sha256&&a[role].git_blob===x.pin.git_blob);}
 C("exact author raw maps",a.raw_public_types[e]===sourceResult.raw_public_type&&a.raw_expanded_types[e]===sourceResult.raw_expanded_type);
 C("exact author trimmed maps",a.full_public_types[e]===sourceResult.public_type&&a.full_expanded_types[e]===sourceResult.expanded_type);
 C("author thirteen caller maps",a.explicit_argument_counts[e]===13&&E(a.argument_order[e],sourceResult.argument_names));
 C("author equality flags",a.full_expanded_audit_matches_public_type_byte_for_byte===true&&a.raw_public_and_audit_byte_identical===true);
 C("author no parse/native claim",a.native_acceptance===false&&a.lean_parse_verified===false);
 C("delta exact pairs",d.baseline_pair===input.old_source.commit&&d.current_pair===input.current_source.commit);
 C("two complete delta frames",d.files.length===2&&E(d.files.map(x=>x.role),["source","audit"]));
 for(const t of d.files){const b=input["old_"+t.role],n=input["current_"+t.role],op=t.operations[0];C("complete before "+t.role,t.before.commit===b.commit&&t.before.path===b.path&&t.before.content===b.content&&E(t.before.pin,b.pin));C("complete after "+t.role,t.after.commit===n.commit&&t.after.path===n.path&&t.after.content===n.content&&E(t.after.pin,n.pin));C("one-byte frame "+t.role,t.operations.length===1&&t.byte_delta===1);C("unique forward "+t.role,b.content.split(op.before).length===2&&b.content.replace(op.before,op.after)===n.content);C("unique inverse "+t.role,n.content.split(op.after).length===2&&n.content.replace(op.after,op.before)===b.content);C("author input original text "+t.role,u[t.role].before.content===b.content&&u[t.role].after.content===n.content);}
 C("eighty-one author checks attributed only",q.checks_passed===81&&q.checks_failed===0&&q.native_execution===false&&q.lean_parser_execution===false&&q.scalar_reexecution===false);
 C("author result current type",q.current_raw_type===sourceResult.raw_public_type&&q.current_trimmed_type===sourceResult.public_type);
 C("Root static finding retained",f.finding.reporter==="Root"&&f.finding.original_or_native_failure===false&&f.finding_is_native_diagnostic===false&&f.actual_native_attempt===false);
 C("finding offset retained",f.finding.independently_reproduced.unmatched_openings.length===1&&f.finding.independently_reproduced.unmatched_openings[0].offset===500);
 C("historical review qualified",f.historical_peer.report_commit===input.baseline_review.commit&&f.historical_peer.qualification.includes("did not establish parsing success"));
 C("proof inventory exact",d.unchanged.all_proof_bodies===17&&d.unchanged.other_complete_declarations===16&&d.unchanged.caller_count===13);
 for(const z of m.files){const name=z.path.split("ten-four-five-delimiter-repair1/")[1],x=D[name];C("manifest "+name,!!x&&z.bytes===x.pin.bytes&&z.sha256===x.pin.sha256&&z.git_blob===x.pin.git_blob);}
 C("checkpoint current scope",c.paired_source_commit===input.current_source.commit&&c.baseline_source_commit===input.old_source.commit&&c.full_endpoints===1&&c.explicit_callers===13&&c.native_accepted===false);
 C("final direct doc child",E(input.author_final_metadata.parents.map(x=>x.sha),["13705b89d4529b4b888f33aba0d54b91e0a32f1b"]));
 C("actual receipt-only final delta",input.author_final_comparison.behind_by===0&&input.author_final_comparison.ahead_by===1&&input.author_final_comparison.files.length===1&&input.author_final_comparison.files[0].sha===D["PUBLICATION_READBACK.json"].pin.git_blob&&input.author_final_comparison.files[0].status==="added");
 C("receipt current pair and docs",r.source_pair===input.current_source.commit&&r.documentation_commit==="13705b89d4529b4b888f33aba0d54b91e0a32f1b"&&r.native_accepted===false&&r.lean_parsing_verified===false);
 C("current paired path metadata",input.source_path_metadata.every(x=>{const t=x.name==="ImportedAudit.lean.txt"?input.current_audit:input.current_source;return x.sha===t.pin.git_blob&&x.size===t.pin.bytes&&x.path===t.path;}));
 return{schema:"p196-ten-four-five-delimiter-documentary-review-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,author_checks_attributed_not_reexecuted:81,native_acceptance:false};
}
