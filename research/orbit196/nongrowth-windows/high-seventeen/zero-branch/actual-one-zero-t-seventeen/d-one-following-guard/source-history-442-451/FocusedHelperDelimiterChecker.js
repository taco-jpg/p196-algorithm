function checkActualD1FollowingHelperDelimiter433(F,U){
 const checks=[],failures=[],rid=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const ob=(id,ok)=>{const x={id,pass:!!ok};checks.push(x);if(!ok)failures.push(x);};
 for(const name of ["source","audit","donor","prefix","tail","parser"])ob("identity."+name,same(rid(F[name].body),F[name].record));
 const prefix=JSON.parse(F.prefix.body),tail=JSON.parse(F.tail.body);
 ob("first-tail-single-failure",tail.count===217&&tail.passed===216&&tail.failures.length===1&&tail.failures[0].id==="helper.scalar_actual_guard_twenty");
 ob("prefix-readonly-closed",prefix.status==="PASS_LABELED_RECOVERY_PREFIX"&&prefix.count===101&&prefix.failures.length===0);
 ob("selected-literal",F.source.record.computed_git_blob==="9ba865fca86a9d633ceef92081834a5e289f704a"&&F.audit.record.computed_git_blob==="7e5466b1b58aa9982482dbb377ad27f98aac6e7c");
 const parse=Function(F.parser.body+";return declaration;")(),a=parse(F.source.body,F.helper_name),b=parse(F.donor.body,F.helper_name);
 ob("helper.complete-type",a.type===b.type);
 ob("helper.only-following-public-doc",a.proof===b.proof+"\n\n"+F.public_doc);
 ob("helper.scalar_actual_guard_twenty",a.proof.slice(0,-("\n\n"+F.public_doc).length)===b.proof&&F.source.body.includes(F.literal_helper)&&F.donor.body.includes(F.literal_helper));
 ob("helper.unique-literal-bodies",F.source.body.split(F.literal_helper).length===2&&F.donor.body.split(F.literal_helper).length===2);
 ob("no-selected-edit",F.selected_source_changes===0);
 return {schema:"p196-actual13-d1-following-focused-helper-delimiter-checks-v1",status:failures.length?"FAIL_FOCUSED_HELPER_DELIMITER":"PASS_FOCUSED_SINGLE_HELPER_DELIMITER",count:checks.length,passed:checks.length-failures.length,failures,checks,resolved_original_id:"helper.scalar_actual_guard_twenty",selected:{source:F.source.record,audit:F.audit.record},whole_replay:0,native_invocations:0};
}