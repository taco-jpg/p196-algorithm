
function checkPrivateScalarSplit(files,H){
 const j=p=>JSON.parse(files[p]),d=j("EXACT_PRIVATE_PROOF_SPLIT.json"),scope=j("SOURCE_SCOPE.json"),old=files["reference/BASELINE_SOURCE.lean"],now=files["LowerLongExitAncestorFilter.lean"],records=[];const ck=(name,p)=>records.push({name,pass:!!p});
 const starts=s=>[...s.matchAll(/^(?:private )?theorem (\w+)\b/gm)];
 const a=starts(old),b=starts(now),span=(s,m,i)=>s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length);
 ck("same fourteen declaration names",a.length===14&&JSON.stringify(a.map(x=>x[1]))===JSON.stringify(b.map(x=>x[1])));
 for(let i=0;i<a.length;i++){const x=span(old,a,i),y=span(now,b,i);if(a[i][1]===d.declaration)ck("private statement exact",x.slice(0,x.indexOf(":= by"))===y.slice(0,y.indexOf(":= by")));else ck("whole unchanged declaration "+a[i][1],x===y);}
 ck("baseline whole identity",JSON.stringify(H.fingerprint(old))===JSON.stringify(d.baseline.binding));
 ck("current whole identity",JSON.stringify(H.fingerprint(now))===JSON.stringify(d.current));
 let forward=d.before_declaration;
 for(const e of d.edits){ck("unique forward "+e.label,forward.split(e.from).length===2);forward=forward.replace(e.from,e.to);}
 ck("eight-group exact declaration forward",forward===d.after_declaration&&d.edits.length===8);
 let inverse=d.after_declaration;
 for(const e of [...d.edits].reverse()){ck("unique inverse "+e.label,inverse.split(e.to).length===2);inverse=inverse.replace(e.to,e.from);}
 ck("whole declaration inverse",inverse===d.before_declaration);
 ck("whole source forward",old.split(d.before_declaration).length===2&&old.replace(d.before_declaration,d.after_declaration)===now);
 ck("whole source inverse",now.split(d.after_declaration).length===2&&now.replace(d.after_declaration,d.before_declaration)===old);
 ck("whole literal audit exact",files["LowerLongExitAncestorFilterAudit.lean"]===files["reference/BASELINE_LITERAL_AUDIT.lean"]);
 ck("imports exact",JSON.stringify(old.match(/^import .+$/gm))===JSON.stringify(now.match(/^import .+$/gm)));
 ck("source axiom queries exact",JSON.stringify(old.match(/^#print axioms .+$/gm))===JSON.stringify(now.match(/^#print axioms .+$/gm))&&(now.match(/^#print axioms .+$/gm)||[]).length===4);
 ck("all four literal queries retained",(files["LowerLongExitAncestorFilterAudit.lean"].match(/^#print axioms .+$/gm)||[]).length===4);
 ck("public arities unchanged",JSON.stringify(scope.public_arities)==="[31,30,32,51]"&&scope.all_public_headers_types_bodies_exact===true);
 ck("no theorem premise removed or added",scope.additional_public_premises.length===0&&scope.mathematical_statement_changes===0&&scope.original_theorem_assumptions_unchanged===true);
 ck("all eight guards and actual51 parent retained",scope.entire_actual51_parent_and_eight_guards_retained===true&&scope.same_witnesses===true);
 ck("source only no novel mathematics claimed",scope.status==="SOURCE_ONLY_UNCOMPILED_PROOF_TERM_REPLACEMENT"&&scope.new_mathematical_results===0&&scope.native_calls===0);
 ck("core context operation no import",j("CORE_CLEAR_AVAILABILITY.json").new_import===false&&j("CORE_CLEAR_AVAILABILITY.json").compiler_or_native_probe===false);
 ck("five context reductions explicitly recorded",d.arithmetic_context_narrowings===5&&j("ARITHMETIC_BRANCH_ARGUMENT.json").isolated_contexts.length===5);
 const r=j("reference/CLOSED_DIAGNOSTIC_REPORT.json");
 ck("exact diagnostic boundary",r.last_marker.index===17&&r.last_marker.body==="017 before four_predecessor_pairs_scalar"&&r.next_marker==="after four_predecessor_pairs_scalar");
 ck("closed timeout and no object",r.status==="FAILED"&&r.stages.length===1&&r.stages[0].timed_out===true&&r.stages[0].object===null&&Object.keys(r.diagnostic_objects).length===0);
 ck("current history retained",scope.prior_full_history_lower_bound_seconds===r.full_history_cost_lower_bound_seconds&&scope.prior_comparable_native_seconds===r.comparable_native_history_seconds);
 ck("no cost reset or original153 change",scope.full_history_cost_reset===false&&scope.earliest_overhead==="UNKNOWN"&&scope.original153_unchanged===true);
 ck("performance untested cause unestablished",scope.performance==="UNTESTED"&&scope.timeout_cause==="UNESTABLISHED");
 ck("no new admission or authority",scope.new_native_authority===false&&scope.global_closure===false&&scope.P196==="UNDECIDED");
 return {schema:1,status:records.every(x=>x.pass)?"PASS_CURRENT_PRIVATE_PROOF_SPLIT_SOURCE_DATA":"FAIL",checks:records.length,failed:records.filter(x=>!x.pass).length,records,old_suites_rerun:0,finite_enumerations:0,native_calls:0};
}
return {checkPrivateScalarSplit};
