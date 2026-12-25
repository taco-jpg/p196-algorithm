function reviewProfileBinder(I,U,G){
const checks=[],C=(id,ok,details={})=>checks.push({id,status:ok?"PASS":"FAIL",details});
const pin=x=>{const b=U.utf8encode(x.content);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b)};};
const S=I.source.content,O=I.original_source.content,A=I.audit.content,P=I.prior_review.data,E=I.evidence.data;
const M="P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineEightSixArithmetic",N="nine_eight_six_forces_initial_sixth_profile",F=M+"."+N;
const old="(hc0 : c0 ≤ 1) (hc2 : c2 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)",neo="(_hc0 : c0 ≤ 1) (hc2 : c2 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)";
const fixed={
source:[8065,"e7f16b50ad8d0bc0d15a1983c699b96a3fef623df35ea74ad1b9dee86243d445","8c0cac717501876d72a974695667a8bf77d50edd"],
original_source:[8064,"fadf0add259a4ed1c59df10ce6711fc16721dfc0109d357d3bfd9912e0465c54","fa6db0657a562eefdb69a5eafe114419d847fdc9"],
audit:[1621,"14eb9b0a87332a02bb79fff6b7666a9f12ed08b9315a608da894b49bedf8fff6","6e25a2082b0820525013d53ecc91f66a99c1a339"],
prior_review:[19104,"b31cc913bccdea59fc12fd6394fdcc7ced7ddc36705dce99807d85c2a29afcdf","b1b669b34fe0a02cb856fa3af39ccf32245fbf18"],
evidence:[206364,"bf093756b4ebd3b6157a460dbc0458467034cb3821052c1da5fc2f7e6e45d038","e677caad9f18637b3a33e465c484d9e3c6aab0fa"]};
for(const[k,v]of Object.entries(fixed)){const p=pin(I[k]);C(k+".complete_identity",JSON.stringify([p.bytes,p.sha256,p.git_blob])===JSON.stringify(v),p);}
C("paired_source_audit_origins",I.source.commit===I.audit.commit&&I.source.commit==="9474cffdc70e10678cd42ce7f9fababbe1ef4af6"&&I.original_source.commit===I.original_audit.commit&&I.original_source.commit==="f9b2c2cc01d8b16bda75d1b1a14f751e4b0e34cb");
C("complete_audit_unchanged",A===I.original_audit.content);
C("unique_literal_patch",O.split(old).length===2&&S.split(neo).length===2);
C("whole_forward_inverse",O.replace(old,neo)===S&&S.replace(neo,old)===O);
const at=O.indexOf(old)+1;
C("one_ascii_byte_insertion",S===O.slice(0,at)+"_"+O.slice(at)&&U.utf8encode(S).length===U.utf8encode(O).length+1,{utf16_offset:at,utf8_offset:U.utf8encode(O.slice(0,at)).length,inserted:"_"});
C("exact_diagnosed_line45",O.split("\n")[44].includes(old)&&S.split("\n")[44].includes(neo));

const blocks=s=>{const ms=[...s.matchAll(/^(private )?theorem ([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,i)=>({name:m[2],private:!!m[1],text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("#print axioms",m.index))}));};
const ob=blocks(O),nb=blocks(S),oh=ob.find(x=>x.name==="fifth_six_profile").text,nh=nb.find(x=>x.name==="fifth_six_profile").text;
C("all11_declarations_order_privacy_unchanged",JSON.stringify(ob.map(x=>[x.name,x.private]))===JSON.stringify(nb.map(x=>[x.name,x.private]))&&nb.length===11&&nb.filter(x=>x.private).length===10);
C("private_parameter_type_order_unchanged",oh.slice(0,oh.indexOf(" := by"))===nh.slice(0,nh.indexOf(" := by")).replace(neo,old));
C("private_proof_body_unchanged",oh.slice(oh.indexOf(" := by"))===nh.slice(nh.indexOf(" := by")));
C("renamed_binder_not_textually_used",!/\b_?hc0\b/.test(nh.slice(nh.indexOf(" := by"))));
C("all_other_declaration_bytes_unchanged",ob.every((x,i)=>x.name==="fifth_six_profile"||x.text===nb[i].text));
const marker="theorem "+N+"\n",suffix=S.slice(S.indexOf(marker));
C("complete_public_suffix_unchanged",suffix===O.slice(O.indexOf(marker)));
const type=suffix.slice(marker.length,suffix.indexOf(" := by")),atype=A.slice(A.indexOf("example\n")+8,A.indexOf(" :=\n"));
C("complete951_byte_type_and_prior_review",U.utf8encode(type).length===951&&U.sha256(U.utf8encode(type))==="b6dc0c351d406dc26db9d2f440d0f050b6668c525f49cdbb9c53c16c6ac4a73d"&&type===P.full_public_type);
C("full_expanded_audit_equal",type===atype);
const start=A.indexOf("\n  "+F+"\n")+"\n  ".length+F.length+1,args=A.slice(start,A.indexOf("\n\n#print axioms",start)).trim().split(/\s+/);
C("all46_audit_arguments_unchanged",args.length===46&&JSON.stringify(args)===JSON.stringify(P.audit_arguments),{arguments:args});
C("public_hc0_and_positional_call_retained",type.includes("(hc0 : c0 ≤ 1)")&&suffix.includes("fifth_six_profile y5 c0 c2 c4 c5 hc0 hc2 hc4 hc5 hy5 hB5 hy6"));
C("imports_options_intro_unchanged",O.slice(0,O.indexOf("private theorem"))===S.slice(0,S.indexOf("private theorem")));
C("no_axiom_or_admission_declarations",!/^axiom\s|^opaque\s|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(S));
C("genuine_prior_review_binds_original_pair",I.prior_review.commit==="4071af52326fed9ca277dba09901e27599812323"&&P.reviewed_commit===I.original_source.commit&&P.source.sha256===fixed.original_source[1]&&P.audit.sha256===fixed.audit[1]&&P.checks_failed===0&&P.native_acceptance===false&&P.endpoints[0]===F);

C("original_native_attempt_identity",E.run_id===51824040129&&E.job_id===160217377606&&E.attempt===1&&E.head==="9c9d7c8bd22be459aa986beb75c79cffac0fae8f"&&E.whole_run_status==="FAILED");
const stages=E.records.filter(x=>x.kind==="HEAD117_STAGE").map(x=>x.data),st=stages[0];
C("one_failed_compile_no_timeout",stages.length===1&&st.name==="01-compile"&&st.module===M&&st.status==="FAILED"&&st.returncode===1&&!st.timed_out&&!st.interrupted&&E.new_native_stages===1&&E.successful_new_stages===0);
C("original_source_before_after_exact",st.source_hashes_before[M]===fixed.original_source[1]&&st.source_hashes_after[M]===fixed.original_source[1]);
C("no_object_or_acceptance",Object.values(st.object_hashes_before).every(x=>x===null)&&Object.values(st.object_hashes_after).every(x=>x===null)&&Object.values(E.target_objects).every(x=>x===null)&&E.accepted_modules.length===0);
const errors=E.original_full_log.split("\n").filter(x=>/\.lean:\d+:\d+: error:/.test(x));
C("sole_actual_unused_hc0_error",errors.length===1&&errors[0].includes("OuterElevenNineSixthColumnNineEightSixArithmetic.lean:45:5: error: unused variable \u0060hc0\u0060"),{lines:errors});
C("five_remaining_actions_unattempted",JSON.stringify(E.unattempted)===JSON.stringify(["profile official replay","profile imported audit","finite16 compilation","finite16 official replay","finite16 imported audit"]));
C("author_patch_record_matches",I.exact_repair.data.patch.before===old&&I.exact_repair.data.patch.after===neo&&I.exact_repair.data.patch.added_bytes===1&&I.exact_repair.data.failure.line===45);
return{schema:"p196-profile-private-binder-independent-static-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,full_public_type:type,audit_arguments:args,patch:{before:old,after:neo,utf16_offset:at,utf8_offset:U.utf8encode(O.slice(0,at)).length,added_bytes:1},original_stage:st};
}
