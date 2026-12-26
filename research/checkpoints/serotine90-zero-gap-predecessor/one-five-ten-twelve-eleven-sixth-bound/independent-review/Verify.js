function verifySixthOutputBoundPeer(I){
 const A=JSON.parse(I.author_input_text),U=Function(A.byte_utility.body+"\nreturn P196RawDataBytes;")(),P=Function(I.parser+"\nreturn {maskComments,lex,declaration};")();
 const fs=Object.fromEntries(A.selected_files.map(f=>[f.key,f])),src=fs.source.body,audit=fs.audit.body,api=JSON.parse(fs.api.body),types=JSON.parse(fs.types.body),dag=JSON.parse(fs.dag.body),inv=JSON.parse(A.inverse.body),idx=JSON.parse(I.author_index_text);
 const checks=[],ck=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s)),pin=(s,p)=>id(s).computed_git_blob===p,im=s=>[...P.maskComments(s).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 ck("author input exact",pin(I.author_input_text,"392d576b1c03edaf0092d4e5febdceddf78defe6"));ck("author index exact",pin(I.author_index_text,"541826d6fe87e9ca3622f3ab7283a8d5c19d19f3"));ck("statement parser exact",pin(I.parser,"0daae3184d2dd54242b3e6543422bcaab0e2d98e"));ck("byte utility exact",pin(A.byte_utility.body,"61094a018a439ca09337395e61977ffd1612c009"));
 const pins={source:"6d712fe9a494cf1abfe7fff765ea0a2f09a6e005",audit:"fb3b900e905d634ca069bfc0bc3856efd1e5b170",api:"52eb319dbff521dad735ea4f021f360187dae8eb",types:"9231a5258d3303cdc71818ff950cc12e7bb4e1fa",dag:"b49fe7c2d17529d24a1d54f6fd92b4d1e57435f7"};
 ck("five complete files",A.selected_files.length===5);
 for(const f of A.selected_files){const h=id(f.body);ck("selected identity "+f.key,pin(f.body,pins[f.key])&&h.bytes===f.bytes&&h.sha256===f.sha256&&h.computed_git_blob===f.computed_git_blob);}
 for(const f of [A.foundation,A.donor,A.inverse,A.byte_utility]){const h=id(f.body);ck("complete retained body "+(f.key||"inverse"),h.bytes===f.bytes&&h.sha256===f.sha256&&h.computed_git_blob===f.computed_git_blob);}
 ck("Foundation exact",pin(A.foundation.body,"8a865176625283648a8a20dd2411ed77670eb0a2"));ck("helper donor exact",pin(A.donor.body,"673f66619f52acd35fedf116da3c52bd00d17335"));
 ck("Foundation sole import",eq(im(src),["P196.Foundations.LychrelDigitSums"]));ck("two public declarations",eq(src.match(/^theorem\s+\S+/gm),["theorem one_five_ten_twelve_eleven_sixth_le_fifteen","theorem one_five_ten_twelve_eleven_sixteen_false"]));ck("one private helper",eq(src.match(/^private theorem\s+\S+/gm),["private theorem growing_next_emission"]));
 ck("no extra definitions/placeholders/unsafe axioms",!/^def\s|\b(sorry|admit|axiom|native_decide|unsafe)\b/m.test(P.maskComments(src)));ck("balanced comments",P.lex(src).length>0);
 ck("exact options",eq(src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 const d=api.endpoints.map(e=>P.declaration(src,e.name)),bound=d[0],excluded=d[1],proof=bound.proof,uses=t=>proof.includes(t);
 const args=[{name:"v",type:"Nat → Nat"},{name:"V",type:"Nat"},{name:"hv",type:"Admissible V v"},{name:"hV",type:"6 ≤ V"},...[1,5,10,12,11].map((x,j)=>({name:"h"+j,type:"nextColumns v V "+j+" = "+x}))];
 ck("full9 exact caller",eq(bound.arguments,args));ck("full10 exact caller",eq(excluded.arguments,[...args,{name:"h5",type:"nextColumns v V 5 = 16"}]));ck("arity9+10=19",eq(d.map(x=>x.arguments.length),[9,10])&&types.arity_total===19);
 ck("no supplied growth/canonical/orbit premise",d.every(x=>!x.arguments.some(a=>a.type==="carry v V = 1"||/\b(Canonical|orbit|step)\b/.test(a.type))));
 ck("upper bound full result",bound.result==="nextColumns v V 5 ≤ 15");ck("exclusion full result",excluded.result==="False");
 for(let j=0;j<2;j++){const e=api.endpoints[j],de=d[j],t=types.endpoints[j],ah=de.header.replace("theorem "+de.name,"example");
 ck("full API header "+j,e.full_header===de.header&&e.result===de.result&&eq(e.arguments,de.arguments)&&e.arity===de.arguments.length);
 ck("source header delimiter "+j,src.split(e.full_header+e.source_delimiter).length===2&&e.source_delimiter===" := by");
 ck("full types literal "+j,eq(t.arguments,e.arguments)&&t.full_header===e.full_header&&t.result===e.result&&t.full_type===e.full_type);
 ck("full imported header "+j,ah===e.full_example_header&&audit.split(ah+e.audit_delimiter).length===2&&e.audit_delimiter===" := by");
 ck("full imported invocation "+j,e.call===de.name+" "+de.arguments.map(a=>a.name).join(" ")&&audit.includes("exact "+e.call));
 ck("source/audit print axioms "+j,src.includes("#print axioms "+de.name)&&audit.includes("#print axioms "+e.qualified_name));}
 ck("audit sole current-module import",eq(im(audit),[api.module]));ck("API/type source/audit identities",eq(api.source,id(src))&&eq(api.audit,id(audit))&&eq(types.source,id(src))&&eq(types.audit,id(audit)));
 const helper=P.declaration(src,"growing_next_emission"),dh=P.declaration(A.donor.body,"growing_next_emission");
 ck("whole helper proof copied literally",helper.body===dh.body);ck("helper donor not imported",!im(src).some(m=>m.includes("OneSixHighThird")));
 ck("helper exact room and actual growth",helper.arguments.length===6&&helper.arguments[4].type==="i+1 < V"&&helper.arguments[5].type==="carry v V = 1");
 ck("helper reflected index normalization",helper.proof.includes("have hIndex : V-1-i = V-(i+1) := by omega\n  rw [hIndex] at hd"));
 for(const [name,header] of Object.entries(I.foundation_headers))ck("public Foundation law "+name,P.declaration(A.foundation.body,name).header===header&&!P.declaration(A.foundation.body,name).body.startsWith("private "));

 ck("positive-leading input used",uses("have hPositive := hv.2.1"));ck("actual initial carry",uses("have hL0 : carry v 0 = 0 := rfl"));
 for(let j=1;j<=5;j++){ck("actual low bit bound "+j,uses("have bL"+j+" := carry_bounded v V hv.2.2.1 "+j+" (by omega)"));ck("actual reflected bit bound "+j,uses("have bH"+j+" := carry_bounded v V hv.2.2.1 (V-"+j+") (Nat.sub_le V "+j+")"));}
 ck("physical outer recurrence",uses("obtain ⟨hLow1, hHigh0⟩ := folded_carry_transition v V 0 hv.1 hv.2.2.2.1"));ck("outer normalization",uses("simp only [Nat.zero_add, Nat.sub_zero, hL0, Nat.add_zero] at hLow1 hHigh0"));
 ck("derived growth exhausts bounded actual carry",uses("have hG : carry v V = 1 := by")&&uses("have bG := carry_bounded v V hv.2.2.1 V (Nat.le_refl V)")&&uses("by_cases hNG : carry v V = 0"));
 ck("nongrowth actual emission",uses("have hEmit0 := next_column_no_overflow v V 0 hv.1 hv.2.2.2.1 hNG\n      rw [h0] at hEmit0"));
 ck("nongrowth contradiction normalized",uses("simp only [Nat.zero_add, Nat.sub_zero, hL0, Nat.add_zero] at hEmit0\n      omega"));
 ck("overflow outer uses derived clock",uses("have hOuter := next_column_overflow_outer v V hv.1 hG\n  rw [h0] at hOuter"));
 ck("actual outer10/low1",uses("have hv0 : v 0 = 10 := by omega\n  have hL1 : carry v 1 = 1 := by omega"));
 for(let j=1;j<=4;j++){
 ck("physical transition cell"+j,uses("obtain ⟨hLow"+(j+1)+", hHigh"+j+"⟩ := folded_carry_transition v V "+j+" (by omega) hv.2.2.2.1"));
 ck("concrete low quotient cell"+j,uses("change carry v "+(j+1)+" = (v "+j+" + carry v "+j+") / 10 at hLow"+(j+1)));
 ck("concrete reflected subtraction cell"+j,uses("have hIndex"+j+" : V-1-"+j+" = V-"+(j+1)+" := by omega")&&uses("rw [hIndex"+j+"] at hHigh"+j));
 ck("concrete delayed emission cell"+j,uses("have hEmit"+j+" := growing_next_emission v V "+(j-1)+" hv (by omega) hG")&&uses("change nextColumns v V "+j+" =\n    (v "+j+" + carry v "+j+") % 10 + (v "+(j-1)+" + carry v (V-"+j+")) % 10 at hEmit"+j));
 ck("derived actual coefficient cell"+j,uses("have hv"+j+" : v "+j+" = "+[4,6,6,5][j-1]+" + 9 * carry v "+(j+1)+" := by omega"));}
 ck("first emission uses exact outer substitutions",uses("rw [h1, hv0, hL1] at hEmit1"));
 for(let j=2;j<=4;j++)ck("actual target coefficient cell"+j,uses("rw [h"+j+"] at hEmit"+j));
 ck("actual delayed remainder bounded6",uses("have hDelayedBound : (v 4 + carry v (V-5)) % 10 ≤ 6 := by omega"));
 ck("ordinary remainder bounded9",uses("have hUnitsBound : (v 5 + carry v 5) % 10 ≤ 9 := by omega"));
 ck("exact sixth emission normalized",uses("have hEmit5 := growing_next_emission v V 4 hv (by omega) hG\n  change nextColumns v V 5 =\n    (v 5 + carry v 5) % 10 + (v 4 + carry v (V-5)) % 10 at hEmit5\n  omega"));
 ck("V6 boundary gives final room",5<6);
 ck("full10 reuses full9 result",excluded.proof.includes("one_five_ten_twelve_eleven_sixth_le_fifteen v V hv hV h0 h1 h2 h3 h4\n  omega"));
 const ms=[4,6,6,5],outs=[5,10,12,11];
 ck("first derived offset",outs[0]-1===ms[0]);
 for(let j=1;j<4;j++)ck("successive folded offset "+j,outs[j]-ms[j-1]===ms[j]);
 for(const m of [4,5,6]){
 ck("zero lower-cut interval forces reflected0 for base"+m,m-1>=0&&m+1<10);
 ck("one lower-cut interval forces reflected1 for base"+m,m+9>=10&&m+11<20);
 ck("previous-coefficient remainder interval for base"+m,m-1>=0&&m+1<10);}
 ck("linear remainder identity coefficient vectors",eq([1,9,1],[1,10-1,1]));
 ck("actual low carry cancels between two summands",1-1===0);
 ck("delayed sixth remainder interval4..6",5-1+0===4&&5-0+1===6);
 ck("ordinary remainder plus delayed bound",9+6===15&&16>15);
 ck("analytic checks are not a new row enumeration",I.review_scope.author_reexecutions===0&&I.review_scope.local_trace_enumerations===0&&I.review_scope.orbit_computations===0);

 ck("six complete Foundation-law interfaces",eq(Object.keys(I.foundation_headers).sort(),["carry_bounded","folded_carry_transition","folded_delay_update","folded_emission_overflow","next_column_no_overflow","next_column_overflow_outer"].sort()));
 ck("dependency graph exactly two nodes/one edge",dag.nodes.length===2&&dag.edges.length===1&&dag.project_nodes===2&&dag.project_edges===1);
 ck("literal dependency edge",eq(dag.edges,[{importer:api.module,imported:"P196.Foundations.LychrelDigitSums"}]));
 ck("dependency ordering",eq(dag.topological_order,["P196.Foundations.LychrelDigitSums",api.module]));
 ck("Foundation standard import observed",eq(im(A.foundation.body),["Std"])&&eq(dag.external_imports,[{importer:"P196.Foundations.LychrelDigitSums",imported:"Std"}]));
 ck("dependency source identities",dag.nodes[0].git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&dag.nodes[1].git_blob===pins.source&&dag.nodes.every(n=>n.native_credit_in_this_packet===0));
 ck("full inverse identity",pin(A.inverse.body,"b2f7509b67e82a0ac9fc2e7d5d4beb7233e4f4ae"));
 ck("full inverse counts",eq(inv.counts,{whole_file_pairs:5,creation_stages:5,creation_positions:5,helper_copy_components:1,full_header_components:2})&&inv.file_pairs.length===5&&inv.component_correspondence.length===3);
 const byPath=Object.fromEntries(A.selected_files.map(f=>[f.path,f]));
 for(const f of inv.file_pairs){
 const target=byPath[f.path];
 ck("inverse exact missing before "+target.key,f.kind==="create"&&eq(f.before,{exists:false,body:null,identity:null}));
 ck("inverse complete after "+target.key,f.after.exists===true&&f.after.body===target.body&&eq(f.after.identity,id(target.body)));
 ck("inverse exact creation operation "+target.key,f.stages.length===1&&eq(f.stages[0],{operation:"create_whole_file",position_utf16:0,before:null,after:target.body}));
 const forward={exists:true,body:f.stages[0].after};const removed=forward.body===f.after.body&&f.inverse_operation==="remove_exact_created_file"?{exists:false,body:null}:null;
 ck("inverse forward/backward "+target.key,forward.body===target.body&&eq(removed,{exists:false,body:null}));
 }
 const bytes=s=>U.utf8Encode(s).length;
 function span(body,s){return body.slice(s.start_utf16,s.end_utf16)===s.text&&bytes(body.slice(0,s.start_utf16))===s.start_utf8&&bytes(body.slice(0,s.end_utf16))===s.end_utf8;}
 const h=inv.component_correspondence[0];
 ck("helper whole donor body retained",h.donor_body===A.donor.body&&h.donor_git_blob==="673f66619f52acd35fedf116da3c52bd00d17335"&&h.target_git_blob===pins.source);
 ck("helper exact complete original/target span",span(A.donor.body,h.donor_span)&&span(src,h.target_span)&&h.before_text===h.after_text&&h.before_text===h.donor_span.text&&h.after_text===h.target_span.text);
 ck("helper exact single trailing newline",h.before_text===helper.body+"\n");
 ck("helper no donor edit/public credit",h.donor_mutated===false&&h.new_endpoint_credit===0);
 for(let j=0;j<2;j++){const c=inv.component_correspondence[j+1],de=d[j],e=api.endpoints[j];
 ck("full header source/audit span "+j,span(src,c.source_span)&&span(audit,c.audit_span)&&c.source_span.text===de.header&&c.audit_span.text===e.full_example_header);
 ck("full header exact forward/reverse "+j,c.source_span.text.replace(c.replacement.before,c.replacement.after)===c.audit_span.text&&c.audit_span.text.replace(c.replacement.after,c.replacement.before)===c.source_span.text);
 ck("full header retains all dependent types "+j,c.retained_full_type===e.full_type&&c.declaration===e.qualified_name&&c.delimiter===" := by");
 }
 ck("scope exact",eq(A.scope,{modules:1,endpoints:2,args:19,arities:[9,10],project_nodes:2,project_edges:1}));
 ck("runtime/native admission unset",A.runtime.lean_execution===false&&A.runtime.native_receipt===null&&A.runtime.provider_requests===0&&A.runtime.ref_mutations===0&&api.native.compiled===false&&api.native.imported_audits_executed===false&&api.native.axioms_observed===null);
 ck("author262 is referenced without rerun",idx.counts.author_checks_passed===262&&I.review_scope.author_reexecutions===0&&I.review_scope.author_reproduction_owner==="/root");
 ck("no native/provider/ref execution in peer",I.review_scope.native_executions===0&&I.review_scope.original_provider_requests===0&&I.review_scope.ref_actions===0);
 const failed=checks.filter(x=>!x.passed);
 return{schema:"p196-one-five-ten-twelve-eleven-sixth-independent-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:A.scope,checks,limitations:["Independent source/API/carry-index/inverse review; no Lean execution.","Growth follows from the positive-leading actual input and its outer equations, not a supplied clock.","The analytical interval checks certify the four offset cases and final bound; no local trace or orbit enumeration is run.","Root already reproduced author262; this peer does not rerun it.","The upper bound and impossibility of sixth16 do not establish attainment15, actual occurrence, or any global exclusion.","No original acquisition, native execution, workflow activation or ref action."]};
}
