"use strict";
function verifyCritical385ScalarRepairSource(I,U){
 const checks=[];const c=(name,pass)=>checks.push({name,pass:!!pass});
 const id=r=>r.computed_git_blob||r.git_blob,pin=r=>({bytes:r.bytes,sha256:r.sha256,git:id(r)});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ident=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 for(const k of ["utility","before","after","unchanged_audit","old_scope","original_stdout","saved_generic_decoder","inverse","argument"])c("complete whole "+k,eq(pin(ident(I[k].body)),pin(I[k].record)));
 c("exact failed source",id(I.before.record)==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec");
 c("exact repair",id(I.after.record)==="70753793a21b5387db94a3e9893a549d782b6ec3");
 c("exact unchanged audit",id(I.unchanged_audit.record)==="6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0");
 c("exact original stdout",id(I.original_stdout.record)==="e6b49b09d1b3fd51da4cfd5cdb5278c895143c00"&&I.original_stdout.record.bytes===676);
 const V=JSON.parse(I.inverse.body),A=JSON.parse(I.argument.body),S=JSON.parse(I.old_scope.body),D=JSON.parse(I.saved_generic_decoder.body);
 const pair=V.pairs[0],st=pair.stages[0],p=st.positions[0],old=I.before.body,neu=I.after.body;
 c("one full pair/stage/span",V.pairs.length===1&&pair.stages.length===1&&st.positions.length===1);
 c("whole inverse bodies",pair.before.body===old&&pair.after.body===neu);
 c("exact old proof",p.before==="  omega\n"&&old.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before);
 c("exact UTF16/UTF8 position",p.offset_utf16===7048&&p.offset_utf8===7328&&U.utf8Encode(old.slice(0,p.offset_utf16),33554432).length===p.offset_utf8);
 c("original line217",old.slice(0,p.offset_utf16).split("\n").length===217&&p.old_line===217);
 const expected="  have h1 : s1 = 0 ∨ s1 = 1 := by omega\n  have h3 : s3 = 0 ∨ s3 = 1 := by omega\n  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega\n";
 c("exact finite bit cases",p.after===expected);
 c("whole forward",old.slice(0,p.offset_utf16)+p.after+old.slice(p.offset_utf16+p.before.length)===neu);
 c("whole reverse",neu.slice(0,p.offset_utf16)+p.before+neu.slice(p.offset_utf16+p.after.length)===old);
 c("unchanged prefix",old.slice(0,p.offset_utf16)===neu.slice(0,p.offset_utf16));
 c("unchanged suffix",old.slice(p.offset_utf16+p.before.length)===neu.slice(p.offset_utf16+p.after.length));
 const pub=old.indexOf("\ntheorem nongrowing_predecessor_prefix"),npub=neu.indexOf("\ntheorem nongrowing_predecessor_prefix");
 c("all public bodies/callers/prints literal",pub>0&&old.slice(pub)===neu.slice(npub));
 const h0=old.indexOf("private theorem scalar_g_hs4"),h1=old.indexOf("private theorem scalar_g_hq3 ",h0);
 c("only failing private helper body",h0>=0&&h0<p.offset_utf16&&p.offset_utf16<h1&&old.slice(h0,p.offset_utf16)===neu.slice(h0,p.offset_utf16));
 c("no carry normalization or assumed proof",!/\b(?:q|carry|backCarry|nextColumns|simp|unfold|admit|sorry)\b/.test(p.after));
 c("imports/options literal",eq(old.split("\n").filter(l=>/^(import|set_option|namespace|open) /.test(l)),neu.split("\n").filter(l=>/^(import|set_option|namespace|open) /.test(l))));
 const row=S.targets[0];c("original scope source/audit",id(row.source)===id(I.before.record)&&id(row.audit)===id(I.unchanged_audit.record));
 c("two full6 interfaces",row.full_statements.length===2&&row.full_statements.every(f=>f.explicit_arguments===6));
 for(const f of row.full_statements){
  c("literal public header "+f.endpoint,old.includes(f.public_header+" := by")&&neu.includes(f.public_header+" := by"));
  c("literal full audit "+f.endpoint,I.unchanged_audit.body.includes(f.full_block)&&I.unchanged_audit.body.includes(f.full_call));
 }
 const sf=D.files.find(f=>f.member==="stages/01-compile/stdout.bin"),raw=U.decodeCanonicalBase64(sf.base64);
 c("saved decoder exact stdout",eq(pin(sf.record),pin(I.original_stdout.record))&&eq(pin(U.rawIdentity(raw)),pin(I.original_stdout.record))&&U.utf8Decode(raw)===I.original_stdout.body);
 c("original failure position",I.original_stdout.body.includes(".lean:217:2: error: omega could not prove the goal:"));
 c("possible constraints qualification",I.original_stdout.body.includes("a possible counterexample may satisfy the constraints"));
 c("growing sorryAx rejected",I.original_stdout.body.includes("growing_predecessor_prefix' depends on axioms: [propext,\n sorryAx,")&&A.diagnostic_qualification.includes("grants no admission"));
 c("saved thirteen originals no acceptance",D.file_count===13&&D.files.length===13&&D.errors.length===0&&D.incomplete_transfers.length===0&&D.native_acceptance===false);

 let n=0,sat=0;const values=[],branches={"0,0":0,"0,1":0,"1,0":0,"1,1":0};
 for(let s0=0;s0<=18;s0++)for(let s1=0;s1<=1;s1++)for(let s2=0;s2<=1;s2++)for(let s3=0;s3<=1;s3++)for(let s4=0;s4<=1;s4++){
  n++;const s5=s2,s6=5+9*s2;
  const h5=10*s1<=s0+s5&&s0+s5<=10*s1+9,h6=10*s3<=s0+s4&&s0+s4<=10*s3+9,h7=4+10*(s1+s2)===s0+s6+s5+s3;
  const prem=h5&&h6&&h7,concl=s0===9&&s1===1&&s2===1&&s3===0&&s4===0;
  c("original scalar implication "+[s0,s1,s2,s3,s4].join(","),!prem||concl);
  if(prem){sat++;values.push({s0,s1,s2,s3,s4,s5,s6});branches[s1+","+s3]++;}
 }
 c("full bounded304 coverage",n===304);
 c("unique satisfying valuation",sat===1&&eq(values,[{s0:9,s1:1,s2:1,s3:0,s4:0,s5:1,s6:14}]));
 c("four explicit branches",eq(branches,{"0,0":0,"0,1":0,"1,0":1,"1,1":0}));
 c("sufficient unchanged premises",A.proof_strategy.premises_added===0&&A.argument.length===4&&eq(A.proof_strategy.selected_split_variables,["s1","s3"]));
 c("arithmetic not native fixture",A.bounded_arithmetic_check.kind==="BOUNDED_MATHEMATICAL_HYPOTHESIS_CHECK_NOT_NATIVE_OR_OBSERVED_FIXTURE"&&eq(A.bounded_arithmetic_check.satisfying,values));
 c("no new acceptance",I.future_native_acceptance===null&&A.native_status.compiled_repaired_source===false&&A.native_status.accepted_objects===0&&A.native_status.accepted_endpoints===0);
 const failed=checks.filter(c=>!c.pass).map(c=>c.name);
 return {schema:"p196-critical385-scalar-repair-source-checks-v1",status:failed.length?"SOURCE_CHECK_FINDINGS":"PASS_SOURCE_ONLY_REPAIR_UNCOMPILED",check_count:checks.length,passed:checks.length-failed.length,failed,checks,selected:I.after.record,unchanged_audit:I.unchanged_audit.record,full_inverse:I.inverse.record,mathematical_check:{candidate_assignments:n,satisfying:values,branch_counts:branches,qualification:"Exact finite arithmetic under original private hypotheses; not native, proof-kernel verification or an observed-output fixture."},operations:{source_checker_invocations:1,native:0,actual_verifiers:0,decoders:0,observed_success_fixtures:0,provider_or_original_requests:0,old_gates:0,ref_mutations:0},native_acceptance:null};
}
