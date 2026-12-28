function checkQ14DH14FocusedMetadata(I,U){
 const checks=[];const req=(pass,label,detail=null)=>checks.push({pass:!!pass,label,detail});
 const p=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const old=I.original_input,first=I.first_checks;
 const expected=["whole:25f409a3148d9f5435d2de8fa020334987d627fa","whole:7902508bcee57208c0214c17ac9edaf082f5388b","manual_argument:small_two_zero_low","manual_argument:small_seventeen_eighteen","manual_argument:small_large_u_lower"];
 req(eq(first.failed.map(x=>x.label),expected),"exact_five_original_failures");
 req(first.check_count===222&&first.checks.filter(x=>x.pass).length===217,"original_217_passes_preserved");
 req(old.roles.source==="fdcba949d7a3ed721f66ab181d58734fc1a9a42b"&&old.roles.audit==="2daab6b3e678f871410ef1f542d3555302826a9a","selected_pair_unchanged");
 req(eq(U.rawIdentity(U.utf8Encode(JSON.stringify(old,null,2)+"\n")),I.original_input_record),"whole_original_input_unchanged");
 for(const sha of ["25f409a3148d9f5435d2de8fa020334987d627fa","7902508bcee57208c0214c17ac9edaf082f5388b"]){
   const row=old.pool[sha],got=U.rawIdentity(U.utf8Encode(row.body));
   req(eq(got,p(row.record))&&row.record.git_blob===sha&&row.record.readback==="EXACT","whole:"+sha,got);
 }
 const exact={
 small_two_zero_low:"10c<=r with r<=2 forces c0.",
 small_seventeen_eighteen:"u=17+b with b0/1 gives u17/18.",
 small_large_u_lower:"Either u17 or18 implies u>=17."
 };
 for(const [name,text] of Object.entries(exact)){
   const m=old.manual_helpers.find(x=>x.name===name);
   req(m.manual_argument===text&&m.status==="MANUAL_SOURCE_IMPLICATION_READ_NO_SOLVER_INVOCATION","manual_argument:"+name);
 }
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-q14-dh14-following60-focused-metadata-checks-v1",status:failed.length?"FAIL":"PASS_FOCUSED_METADATA_ONLY_SOURCE_UNCHANGED",checks,failed,check_count:checks.length,replaced_original_labels:expected,original_passes:217,effective_original_checks:222,native:null};
}
