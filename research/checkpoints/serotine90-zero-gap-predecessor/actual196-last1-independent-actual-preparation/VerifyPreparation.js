"use strict";
function inspectLast1IndependentPreparation(input,U) {
 const checks=[],check=(v,n)=>{if(!v)throw Error("Preparation: "+n);checks.push(n);};
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const hash=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const equal=(a,b)=>U.equalLosslessValues(a,b);
 for(const role of ["checker","template","inverse"]){const w=input[role];check(typeof w.body==="string","Whole "+role+" source");U.assertIdentity(hash(w.body),norm(w.record),"Exact "+role);}
 const T=JSON.parse(input.template.body),I=JSON.parse(input.inverse.body),C=input.checker.body;
 check(T.schema==="p196-actual196-last1-independent-actual-input-v1","Selected input schema");
 check(Object.keys(T.current).length===6&&Object.values(T.current).every(v=>v===null),"All six current roles NULL");
 check(T.fixed.source.record.computed_git_blob==="4dc4fec98b0b7776a426afaec55d3047883ed44a","Unchanged repaired source");
 check(T.fixed.audit.record.computed_git_blob==="7bce6088a565365d6685945c2973455cf070bc16","Unchanged full5 audit");
 check(T.fixed.native_reader_record.computed_git_blob==="31695476311a5b74fef74067fe6604b6be8eb070","Reviewed native reader authority");
 check(T.fixed.outer_reader_record.computed_git_blob==="d5de97fd789f75d931cbcacba46e29f613633241","Final reviewed outer reader authority");
 for(const role of ["scope","source","audit","native_input_template","outer_input_template"]){const w=T.fixed[role];U.assertIdentity(hash(w.body),norm(w.record),"Whole fixed "+role);checks.push("Whole fixed "+role);}
 const S=JSON.parse(T.fixed.scope.body),N=JSON.parse(T.fixed.native_input_template.body),O=JSON.parse(T.fixed.outer_input_template.body),row=S.targets[0];
 check(S.targets.length===1&&row.full_statements.length===1&&row.primary_explicit_arguments===5,"One complete full5 target");
 check(equal(row.full_statements[0].argument_names,["t","d","L","hc","hL"]),"Exact full5 argument order");
 check(T.fixed.source.body.includes(row.full_statements[0].public_header+" := by")&&T.fixed.audit.body.includes(row.full_statements[0].full_block),"Literal public type and imported caller");
 check(Object.keys(N.external_expected).length===22&&Object.values(N.external_expected).every(v=>v===null)&&N.raw_files===null,"Frozen native22 remain unbound");
 check(O.execution===null&&O.original_log===null&&O.native_decoder===null&&O.binding_decoder===null&&O.ray_decoder===null,"Frozen outer originals remain unbound");
 check(equal(S.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157})&&equal(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"Ancestry charge/caps literal");
 check(S.full28_native_costs_included===false&&Object.keys(S.parent395.accepted_context).length===8,"Accepted395 context distinct from current399");
 check(I.counts.pairs===2&&I.counts.stages===3&&I.counts.positions===3,"Full two-creation source construction");
 for(const p of I.pairs){let current=p.before.body;U.assertIdentity(hash(current),p.before.record,p.name+" original body");
   for(const st of p.stages){U.assertIdentity(hash(current),st.before_record,p.name+" stage before");
     const at=st.position_code_units;check(current.slice(at,at+st.old_text.length)===st.old_text,p.name+" exact old span");
     check(U.utf8Encode(current.slice(0,at),33554432).length===st.position_utf8_bytes,p.name+" UTF8 offset");
     const after=current.slice(0,at)+st.new_text+current.slice(at+st.old_text.length);
     U.assertIdentity(hash(after),st.after_record,p.name+" stage after");
     check(after.slice(0,at)+st.old_text+after.slice(at+st.new_text.length)===current,p.name+" full inverse span");current=after;
   }
   check(current===p.after.body,p.name+" complete final body");U.assertIdentity(hash(current),p.after.record,p.name+" exact final identity");
 }
 check(I.pairs[0].after.body===C&&I.pairs[1].after.body===input.template.body,"Selected checker/template are exact construction outputs");
 for(const token of ['e.terminal_outcome==="SUCCESS"','expectedNames.length===31','bindingDecoder.files.length===2','["t","d","L","hc","hL"]','"01-compile","02-replay","03-audit"','"compiler-before-native"','"compiler-after-native"','current_native_prior_attempts===4','wall_seconds:231,cpu_seconds:157','ray.new_mathematical_credit===0','complete_original_final_epoch:epoch'])check(C.includes(token),"Focused actual boundary: "+token);
 check(!/verifyActual196LastOneActual\s*\(|verifyActual196Last1AfterFull28Outer\s*\(|decodeOriginal18NativeRaw\s*\(/.test(C),"No Root reader or decoder invocation");
 check(!/\bfetch\s*\(|\bsubprocess\b|\bexec_command\b|\bchild_process\b/.test(C),"No I/O or native execution interface");
 check(I.actual_invocations===0&&I.fixture_invocations===0&&I.root_reader_replays===0&&I.decoder_invocations===0&&I.native_invocations===0,"Preparation has zero actual/fixture/native calls");
 return {schema:"p196-actual196-last1-independent-preparation-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_EVIDENCE_UNBOUND",checks,check_count:checks.length,selected_checker:input.checker.record,input_template:input.template.record,complete_inverse:input.inverse.record,actual_checker_invocations:0,root_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixtures:0,provider_requests:0,ref_changes:0};
}
