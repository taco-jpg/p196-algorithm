function reviewFresh27(p,H){
 const checks=[];const ck=(name,ok,details)=>{checks.push({name,ok:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(name);};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const api=p.api,input=p.input,b=p.boundary,src=p.sources,program=p.program,driver=p.driver,iv=p.inverse;
 ck("own7_called51_sources23",api.own.length===7&&api.called.length===51&&api.source_map.length===23);
 for(const s of api.source_map){const t=src[s.pin.git_blob];ck("whole source "+s.module,eq(H.pin(t),s.pin));const im=[...t.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);ck("whole imports "+s.module,eq(im,s.imports));}
 for(const r of [...api.own,...api.called]){
  const whole=src[r.source.git_blob],bytes=H.utf8(whole),full=H.utf8(r.full);
  ck("full interval "+r.qualified_name,eq(bytes.slice(r.start_byte,r.end_byte),full));
  ck("full pin "+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type pin "+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body pin "+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("type/body reconstruction "+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("source module "+r.qualified_name,api.source_map.some(s=>s.module===r.module&&s.pin.git_blob===r.source.git_blob));
 }
 ck("input exact pin",eq(H.pin(p.inputText),b.input));ck("program exact pin",eq(H.pin(program),b.program));ck("api exact pin",eq(H.pin(p.apiText),b.complete_api));
 let inverse=program;ck("18 exact source operations",iv.operations.length===18);
 for(const op of [...iv.operations].reverse()){ck("inverse count "+op.label,inverse.split(op.after).length-1===op.occurrences);inverse=inverse.split(op.after).join(op.before);}
 ck("whole baseline inverse",inverse===p.baseline);ck("baseline integrity",eq(H.pin(inverse),iv.baseline));
 ck("current inverse integrity",eq(H.pin(program),iv.current));
 const left=api.called.find(x=>x.qualified_name==="W20ScalarT240.leftRows");ck("exact160 left coefficients",eq(JSON.parse(left.body.trim()),input.left_rows));
 ck("saved2root layer",eq(input.roots.map(x=>x.prefix),p.saved.layers[2].rows));
 ck("two complete contexts",input.roots.length===2&&input.context_table.length===2);
 for(let i=0;i<2;i++){const r=input.roots[i],c=input.context_table[i];ck("linkedroot"+i,r.id===i&&c.id===i&&c.root===i&&r.endpoint_index===i&&eq(r.context_ids,[i])&&eq(c.prefix,r.prefix));ck("samecodeplaceholder"+i,c.code===null&&c.code_constraint==="code.val/2=1");for(const j of c.source_trace_ordinals){const tr=p.saved.traces[j];ck("savedjoin"+i+"/"+j,tr.phase===26&&eq(tr.target,r.prefix));}}
 ck("depthschedule",eq(input.natural_depths,[12,12,11,11,11,11,10,10,10,10])&&eq(input.natural_depths,b.natural_depths));
 ck("scope27through36",input.source_phase===27&&input.terminal_phase===36&&b.source_phase===27&&b.terminal_phase===36);
 ck("finitebinary bounds",input.limits.max_nodes===2*(2**10-1)&&input.limits.max_bit_obligations===4*(2**9-1)&&input.limits.max_context_witnesses===2*(2**9));
 ck("timeoutputbounds",input.limits.wall_ms===15000&&input.limits.max_output_bytes===8388608&&eq(input.limits,b.limits));
 for(const token of ['for(let s=27;s<36;s++)','for(const eta of [0,1])','edges.length===2*nodes.filter(n=>n.phase<36).length','carried=physical.value&&guard.value?before:[]','const base=q.slice(0,Math.max(0,q.length-1))','const fifth36_ok=t!==36 || getD(base,4)===13','ck(28<=t && t<=36','retain({stage:"PRE_SERIALIZATION",result,text:null})','retain({stage:"SERIALIZED_CANDIDATE",result,text})','adoptable:complete && finalFailure===null'])ck("program control "+token,program.includes(token));
 ck("no stale lateguard",!program.includes("pair53_ok")&&!program.includes("terminal45_domain")&&!program.includes("37<=t"));
 ck("postserialization time",program.indexOf("checkTime();",program.indexOf('text=JSON.stringify(result'))>program.indexOf('text.length<=limits.max_output_bytes'));
 const guard=api.called.find(x=>x.qualified_name.endsWith(".oneGuard_middle_eq"));
 ck("guard exactrange",guard.type.includes("28≤s")&&guard.type.includes("s≤36"));
 ck("guard exactbaseheadandfifth",guard.type.includes("headDigit (q.take (q.length-1))∈headDomain s")&&guard.type.includes("(q.take (q.length-1)).getD 4 0=13"));
 const physical=api.called.find(x=>x.qualified_name.endsWith(".partialEdgeB"));
 for(const token of ["t < 240","0 < src.length","x ≤ 18","inward ≤ 1","(norm src.reverse inward).2 = leftHigh t (cut t)","(leftRow ((t + 1) % 240)).getD (cut t % 20) 0","(partialRaw t src inward).drop 1 = dst","partialRaw t src inward = dst"])ck("full physical definition "+token,physical.full.includes(token));
 const own=api.own.filter(r=>r.source.git_blob===b.conditional_actual_source.git_blob),whole=src[b.conditional_actual_source.git_blob];
 ck("conditional source pin",eq(H.pin(whole),b.conditional_actual_source));
 ck("exact physical ShorterGuardSupport import",whole.includes("import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport\n"));
 ck("explicit certificate argument",whole.includes("(cert : Certificate)")&&whole.includes("seed_cover : ∀ q : List Nat, q∈seedRows → q∈forestMembers (forest 27)")&&whole.includes("steps : ∀ s : Nat, 27≤s → s≤35 →"));
 const endpoint=own.find(x=>x.name==="caps_certificate_endpoint");
 for(let s=27;s<=35;s++){
  const k=input.natural_depths[s-27],dst=input.natural_depths[s-26];
  ck("actual step "+s,endpoint.body.includes("caps_forest_forward_mem width rows hc b hb\n      "+s+" (by decide) "+k+" (by decide) (by omega)"));
  ck("sameforest actual step "+s,endpoint.body.includes("(forestMembers (cert.forest "+s+")) (cert.forest "+(s+1)+") (oneGuard "+(s+1)+")"));
  ck("certificate step "+s,endpoint.body.includes("(cert.steps "+s+" (by decide) (by decide))"));
  ck("actual targetdepth "+(s+1),endpoint.body.includes("have hg"+(s+1)+" : oneGuard "+(s+1)+" ((rows.getD (b+"+(s+1)+") []).take "+dst+")=true"));
 }
 const consumer=own.find(x=>x.name==="caps_residual24_certificate_endpoint"),empty=own.find(x=>x.name==="caps_residual24_excluded_of_empty");
 for(const r of [consumer,empty])for(const token of ["(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)","(b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)","(code : Fin 8)","(hremaining : code.val/2=1)","Terminal22Selected16FreshPhase23Code1Residual.residual24Rows"])ck("sameactual "+r.name+" "+token,r.type.includes(token));
 ck("sameactualentrycall",consumer.body.includes("width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc"));
 ck("terminal emptyexplicit",empty.type.includes("(hempty : forestMembers (cert.forest 36)=[])"));
 ck("no axiomatic gap",!/\b(?:sorry|admit|axiom)\b/.test(whole.replace(/#print axioms[^\n]*/g,"")));
 const prints=[...whole.matchAll(/^#print axioms /gm)].length;ck("consumer3prints",prints===3);
 for(const token of ['expected.boundary','expected.program','expected.input','release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION"','consumed.status==="CONSUMED_BEFORE_INVOCATION"','samePin(release.driver||{},bundle.driver_artifact)','samePin(consumed.activation_artifact||{},bundle.activation_artifact)','bundle.calls_before===0 && bundle.retries===0','const outcome=evaluator(JSON.parse(bundle.input_text),retain)','retain({stage:"FINAL_OUTCOME",outcome})','FAILED_NO_AUTOMATIC_RETRY'])ck("driver "+token,driver.includes(token));
 for(const sha of [b.program.git_blob,b.input.git_blob,p.boundaryPin.git_blob])ck("driver exact frozenhash "+sha,driver.includes(sha));
 const old=p.overlap;ck("overlapnewroots",eq(old.new_rows,input.roots.map(x=>x.prefix)));ck("old6distinct coordinate",old.original_six_rows.every(x=>x[10]===9)&&input.roots.every(x=>x.prefix[10]===7)&&old.prior_pending_third_head27[10]===8);
 ck("no invented old4238 conclusion",old.input_one_phase27_keys.length===0&&old.input_qualification.includes("4239")&&old.input_qualification.includes("4238")&&old.old4238_attempt==="CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED");
 return {schema:"p196-fresh27-root-source-input-api-comparison-v1",status:"ALL_CHECKS_PASS",count:checks.length,checks,program_invocations:0,driver_invocations:0,transition_calls:0,guard_calls:0,native_calls:0};
}