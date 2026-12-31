function reviewRunPairingSingleton(input,H){
 const checks=[];const eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)});const ok=(id,p)=>checks.push({id,pass:Boolean(p)});
 for(const [k,v]of Object.entries(input.texts))eq("whole_text_identity:"+k,H.textPin(v.raw),v.pin);
 const old=input.texts.old_source.raw,cur=input.texts.source.raw,driver=input.texts.driver.raw,api=input.api;
 const inv=JSON.parse(input.texts.inverse.raw),receipt=JSON.parse(input.texts.receipt.raw),op=inv.operations[0];
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 eq("single_region",inv.operations.length,1);eq("previous_pin",pin(inv.previous),input.texts.old_source.pin);
 eq("current_pin",pin(inv.current),input.texts.source.pin);eq("whole_before",inv.previous.text,old);eq("whole_after",inv.current.text,cur);
 eq("old_region",old.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);
 eq("whole_forward",old.slice(0,op.offset_utf16)+op.after+old.slice(op.offset_utf16+op.before.length),cur);
 eq("new_region",cur.slice(op.offset_utf16,op.offset_utf16+op.after.length),op.after);
 eq("whole_reverse",cur.slice(0,op.offset_utf16)+op.before+cur.slice(op.offset_utf16+op.after.length),old);
 eq("previous_api_source",api.subject.source,input.texts.old_source.pin);
 eq("previous_api_driver",api.subject.driver,input.texts.driver.pin);eq("whole_driver_unchanged",api.full_driver_utf8,driver);
 const delta=op.after.length-op.before.length;let changed=0,headers=0;
 for(const [i,d]of api.complete_declarations.entries()){
   eq("old_decl_extent:"+d.name,old.slice(d.start_utf16,d.end_utf16),d.exact_text);
   let start=d.start_utf16,end=d.end_utf16;
   if(start>op.offset_utf16)start+=delta;
   if(end>op.offset_utf16)end+=delta;
   const now=cur.slice(start,end);eq("header_literal:"+d.name,now.slice(0,d.header.length),d.header);headers++;
   if(d.name==="pairedScan_runs"){changed++;ok("sole_changed_body",now!==d.exact_text);ok("patch_inside_pairedScan_runs",d.start_utf16<op.offset_utf16&&op.offset_utf16+op.before.length<d.end_utf16);}
   else eq("other_body_literal:"+d.name,now,d.exact_text);
 }
 eq("headers",headers,24);eq("changed_declarations",changed,1);eq("public_types",api.public_types.length,10);
 const audits=s=>(s.match(/^#print axioms .+$/gm)||[]);
 eq("source_ordered_audits",audits(cur),audits(old));eq("audit_count",audits(cur).length,6);
 eq("imports_literal",cur.match(/^import .+$/gm),old.match(/^import .+$/gm));
 eq("options_literal",cur.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm));
 ok("no_new_axioms_or_admission",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(cur));
 eq("receipt_original_source",receipt.source,input.texts.old_source.pin);
 eq("receipt_status",receipt.status,"REJECTED");eq("receipt_exit",receipt.exit_code,1);
 eq("receipt_original_entry",receipt.original_invocations,1);eq("receipt_new_source_entry",receipt.new_guard_source_compiler_invocations,1);
 eq("receipt_dependency_entry",receipt.dependency_cache_compiler_invocations,0);eq("receipt_no_object_credit",receipt.adoptable_object,false);
 eq("receipt_stdout_identity",receipt.stdout,{bytes:input.texts.stdout.pin.bytes,sha256:input.texts.stdout.pin.sha256});
 eq("inverse_original_stdout",inv.original24.stdout,input.texts.stdout.pin);eq("inverse_original_receipt",inv.original24.receipt,input.texts.receipt.pin);
 ok("measured_singleton_goal",input.texts.stdout.raw.includes("230:21: error: unsolved goals")&&input.texts.stdout.raw.includes("(digits [a].reverse b).reverse"));
 eq("single_actual_error",(input.texts.stdout.raw.match(/: error:/g)||[]).length,1);
 ok("aligned_defining_owner",input.texts.list_owner.raw.includes("def aligned (A : List Nat) (l h : Nat) : List Nat :=\n  List.zipWith (·+·) (digits A l) (digits A.reverse h).reverse"));
 ok("digits_defining_owner",input.texts.digit_owner.raw.includes("def digits : List Nat → Nat → List Nat\n  | [], _ => []\n  | a :: A, c => (a+c)%10 :: digits A ((a+c)/10)"));
 ok("singleton_target_explicit",op.after.includes("change N152CarrySeparation.NeutralRunInverse.aligned [a] l b =\n                    runBlock a 1 l b delay growth"));
 ok("singleton_definitional_equation",op.after.includes("[(a+l)%10+(a+b)%10] := rfl"));
 ok("existing_growth_hypothesis_only",op.after.includes("if_pos hg")&&!op.after.includes("have hg"));
 return{schema:"P196_RUN_PAIRING_SINGLETON_DISTINCT_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,original_endpoint_requests:0};
}
