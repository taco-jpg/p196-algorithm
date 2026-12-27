function verifyRecovery385OuterControlsSource(I,U){
const checks=[];const req=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
const id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const auth=(r,label)=>{req(r&&typeof r.body==="string",label+" whole body");U.assertIdentity(id(r.body),norm(r.record),label);checks.push({label:label+" exact bytes",pass:true});return r.body;};
const same=(a,b,label)=>req(U.equalLosslessValues(a,b),label);
const B=JSON.parse(auth(I.construction,"Complete construction"));
const reader=auth(B.reader,"Final reader"),template=JSON.parse(auth(B.template,"Final template"));
const P=B.reader_pair;let current=auth(P.before,"Whole donor reader");
req(P.stages.length===39,"39 exact reader stages");
let positions=0;
for(const [i,s]of P.stages.entries()){
 U.assertIdentity(id(current),norm(s.before_record),"stage before"+i);
 let next=current;
 for(const p of s.positions.slice().reverse()){req(next.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before,"stage"+i+" exact before span");next=next.slice(0,p.offset_utf16)+p.after+next.slice(p.offset_utf16+p.before.length);positions++;}
 U.assertIdentity(id(next),norm(s.after_record),"stage after"+i);
 let reverse=next,shift=0;const ps=s.positions.map(p=>{const q={...p,after_offset:p.offset_utf16+shift};shift+=p.after.length-p.before.length;return q;});
 for(const p of ps.reverse()){req(reverse.slice(p.after_offset,p.after_offset+p.after.length)===p.after,"stage"+i+" exact inverse span");reverse=reverse.slice(0,p.after_offset)+p.before+reverse.slice(p.after_offset+p.after.length);}
 req(reverse===current,"stage"+i+" full inverse");current=next;
}
req(positions===41&&current===reader&&auth(P.after,"Whole final reader")===reader,"41 positions end at exact final reader");
const old=JSON.parse(auth(B.template_pair.before,"Whole donor template"));
req(auth(B.template_pair.after,"Whole final template")===B.template.body,"Whole template pair closes");
const fixedLine=reader.split("\n").find(l=>l.startsWith("const FIXED="));
const pins=JSON.parse(fixedLine.slice(12,-1));
same(Object.keys(template.fixed).sort(),Object.keys(pins).sort(),"All exact fixed roles");
for(const [role,row]of Object.entries(template.fixed)){auth(row,"Fixed "+role);same(norm(row.record),pins[role],"Embedded fixed pin "+role);}
const updates=["schema","status","fixed","source_verifier","source_entry","qualification","host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"];
for(const key of Object.keys(old))if(!updates.includes(key))same(template[key],old[key],"Unchanged template field "+key);
same(Object.keys(template),Object.keys(old),"No extra current template slots");
req(Object.values(template).filter(v=>v===null).length===15,"15 genuine current NULL fields");
req(template.schema==="p196-critical-ancestry3-recovery385-actual-host-input-v1"&&template.source_entry==="verifyCriticalAncestry3Recovery385ActualHostBoundary(input,U)","Exact current entry and schema");
same(norm(template.source_verifier),norm(B.reader.record),"Reader/template binding");
const S=JSON.parse(template.fixed.host_spec.body),N=JSON.parse(template.fixed.component_scope.body),A=JSON.parse(template.fixed.current_recovery_authority.body);
req(S.source_file_count===29&&S.source_preflight_count===32&&S.source_files.length===29,"29 supplied and32 preflight sources");
req(S.parent.artifact.id===17987990899&&S.retained382.artifact.id===17985147567&&S.retained378.artifact.id===17982840804&&S.retained_companion.artifact.id===17981385223,"Exact physical385 and virtual382/378/376");
same(N.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},"Current cumulative2/171/144");
same(N.retry_history,JSON.parse(old.fixed.component_scope.body).retry_history,"Old378 history literal");
req(!!N.retry_history385,"New385 distinct history");
same(N.source_control.selected_source_native_attempts,[0,0,0],"Selected new source is uncompiled");
req(A.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Final actual385 authority");
req(norm(template.fixed.current_recovery_authority.record).computed_git_blob==="2185c8c4624c0083b922b849e1c0d425774fa139","Exact final385 authority");
req(template.fixed.retained382_recovery_authority.body===old.fixed.current_recovery_authority.body,"Prior382 whole authority retained");
const copyLine=reader.split("\n").find(l=>l.includes('const keys=["schema","status","source_commit","base_commit"'));
const copyKeys=JSON.parse(copyLine.slice(copyLine.indexOf("[")).trim().replace(/;$/,""));
req(copyKeys.length===43&&new Set(copyKeys).size===43,"Exact43 distinct copy fields");
for(const key of ["retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"])req(copyKeys.includes(key),"New copy field "+key);
for(const fragment of ['const p=spec.retained382;','/* RECOVERY385_CURRENT_AUTHORITY */','same(attempt.current_retry_native_history,scope.retry_history385','same(acceptance.current_retry_native_history,scope.retry_history385','"ANCESTRY3_RECOVERY385_SOURCE"','"ANCESTRY3_RECOVERY385_CUSTODY"','"ANCESTRY3_RECOVERY385_HOST_FAILURE"','"effccb8c08c099b07098a923531e3070ae9e0e5b"'])req(reader.includes(fragment),"Required distinct source role "+fragment);
const C=JSON.parse(auth(I.contract,"Contract"));auth(I.recipe,"Recipe");
same(norm(C.reader),norm(B.reader.record),"Contract reader");same(norm(C.template),norm(B.template.record),"Contract template");
same(C.charged_prior,N.prior_native_costs,"Contract cumulative prior");
req(C.scope.copy_fields===43&&C.scope.source_preflight===32&&C.scope.native_originals===67&&C.scope.separate_originals===2&&C.scope.full_endpoints===6,"Unchanged67+2 and6 full target scope");
same(C.virtual_closed_inputs,[17985147567,17982840804,17981385223],"Contract virtual history");
same(C.construction.stages,39,"Contract inverse stages");same(C.construction.positions,41,"Contract inverse positions");
req(B.actual_invocations===0&&B.native_invocations===0&&B.provider_requests===0&&C.actual_invocations===0&&C.native_invocations===0&&C.decoder_invocations===0,"Source operations only");
req(Function(reader+";return verifyCriticalAncestry3Recovery385ActualHostBoundary;")() instanceof Function,"Reader parses without invocation");
return{schema:"p196-recovery385-outer-controls-source-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL_UNINVOKED",checks,check_count:checks.length,complete_pairs:2,stages:39,positions:41,reader:norm(B.reader.record),template:norm(B.template.record),actual_invocations:0,native_invocations:0,decoder_invocations:0,provider_requests:0};
}