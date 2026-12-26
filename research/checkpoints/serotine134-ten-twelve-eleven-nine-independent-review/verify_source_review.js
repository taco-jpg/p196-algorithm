function review(input,H){
const C=[];const check=(name,ok,detail)=>C.push({name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob??b.git_blob_sha1);
const R=input.records,s=R.source.content,a=R.audit.content,old=R.baseline_source.content,oldAudit=R.baseline_audit.content,api=JSON.parse(R.api.content),delta=JSON.parse(R.delta.content),reuse=JSON.parse(R.reuse.content),deps=JSON.parse(R.dependencies.content);
for(const [key,r]of Object.entries(R))check("input_pin:"+key,eq(H(r.content),r.pin));
const M="P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile",names=["actual196_ten_twelve_eleven_nine_first_incoming_profile","actual196_ten_twelve_eleven_nine_two_predecessor_profile"],endpoints=names.map(x=>M+"."+x);
check("paired_source_and_audit",R.source.commit===input.reviewed_commit&&R.audit.commit===input.reviewed_commit);
check("two_exact_imports",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"]));
check("single_audit_import",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+M]));
const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
check("source_resource_options",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(opts));
check("audit_preserves_existing_header_options",a.slice(0,a.indexOf("example"))===oldAudit.slice(0,oldAudit.indexOf("example")));
const clean=(s+"\n"+a).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no_holes_axioms_unsafe_native_decide",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
check("no_unsupported_tactic_or_linter_escape",!/\b(by_contra|run_tac|macro|elab|syntax)\b|#eval|linter\./.test(clean));
check("two_public_inventory",JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names));
check("44_private_inventory",[...s.matchAll(/^private (?:theorem|def) /gm)].length===44);
check("source_namespace",s.includes("namespace "+M+"\n")&&s.trimEnd().endsWith("end "+M));
const sp=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),ap=[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
check("source_prints_FQN",JSON.stringify(sp)===JSON.stringify(endpoints));check("audit_prints_FQN",JSON.stringify(ap)===JSON.stringify(endpoints));
check("source_prints_inside_namespace",endpoints.every(f=>s.indexOf("#print axioms "+f)<s.lastIndexOf("end "+M)));
const examples=[...a.matchAll(/^example\b/gm)];check("two_full_audits",examples.length===2);
const types=names.map((n,i)=>{const ps=s.indexOf("theorem "+n)+8+n.length,as=examples[i].index+7,raw=s.slice(ps,s.indexOf(":=",ps)),araw=a.slice(as,a.indexOf(":=",as)),full=raw.trim(),expanded=araw.trim(),f=endpoints[i];const args=[];let q=0;while(q<full.length){while(q<full.length&&/\s/.test(full[q]))q++;if(full[q]!=="(")break;let d=0,e=q;for(;e<full.length;e++){if(full[e]==="(")d++;if(full[e]===")"&&--d===0)break;}const b=full.slice(q+1,e);args.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));q=e+1;}
check("full_type_equal:"+n,full===expanded);check("ten_callers:"+n,JSON.stringify(args)===JSON.stringify(["k","W","d","hk","hc","hW","h0","h1","h2","h3"]));check("exact_audit_application:"+n,a.includes(f+" k W d hk hc hW h0 h1 h2 h3"));check("API_full_maps:"+n,api.full_public_types[f]===full&&api.full_expanded_types[f]===expanded);
return{fqn:f,raw_source:raw,raw_audit:araw,full_source:full,full_audit:expanded,raw_equal:raw===araw,pin:H(full),arguments:args};});
check("first_positive_time_preserved",types[0].full_source.includes("(hk : 0 < k)"));check("second_four_time_guard",types[1].full_source.includes("(hk : 4 ≤ k)"));check("both_W5_same_canonical",types.every(x=>x.full_source.includes("(hc : Canonical (orbit 196 k) d W)")&&x.full_source.includes("(hW : 5 ≤ W)")));
check("API_pair_pins",eq(H(s),api.source)&&eq(H(a),api.audit)&&api.source.commit===input.reviewed_commit&&api.audit.commit===input.reviewed_commit);
let forward=old;const patches=[];
for(const p of delta.source_patches){const count=forward.split(p.before).length-1;check("patch_unique:"+p.name,count===1);if(count!==1)throw Error("Patch nonunique");forward=forward.replace(p.before,p.after);patches.push({name:p.name,before:H(p.before),after:H(p.after)});}
check("four_source_patches",patches.length===4);check("whole_source_forward",forward===s);
let inverse=s;for(const p of [...delta.source_patches].reverse()){const count=inverse.split(p.after).length-1;check("inverse_unique:"+p.name,count===1);if(count!==1)throw Error("Inverse nonunique");inverse=inverse.replace(p.after,p.before);}check("whole_source_inverse",inverse===old);
check("audit_exact_prefix_and_append",oldAudit+delta.audit_append===a);
function block(text,name){const m=[...text.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].find(x=>x[1]===name);if(!m)return null;const tail=text.slice(m.index),next=tail.slice(1).search(/^(?:private (?:theorem|def)|theorem|#print|end)\b/m);let body=next<0?tail:tail.slice(0,next+1);const doc=body.indexOf("\n/--");if(doc>=0)body=body.slice(0,doc);return body.trimEnd();}
const baselineNames=[...old.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]);
check("baseline12_private_plus_first_public",baselineNames.length===13);
for(const n of baselineNames)check("baseline_body_preserved:"+n,block(old,n)===block(s,n));
const donor=R.donor_source.content,reused=[];
for(const h of reuse.exact_reused_helpers){const exact=s.includes(h.complete_body)&&donor.includes(h.complete_body);check("donor_helper:"+h.name,exact&&eq(H(h.complete_body),h));reused.push({name:h.name,...H(h.complete_body),byte_identical:exact});}
check("15_exact_donor_helpers",reused.length===15);
const donorPeer=JSON.parse(R.donor_peer.content),boundaryPeer=JSON.parse(R.boundary_peer.content);
check("donor_genuine_review",donorPeer.schema==="p196-independent-source-api-review-v1"&&donorPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorPeer.checks_failed===0&&donorPeer.reviewed_commit===R.donor_source.commit&&eq(H(donor),donorPeer.source));
check("boundary_genuine_review",boundaryPeer.schema==="p196-independent-source-api-review-v1"&&boundaryPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&boundaryPeer.checks_failed===0&&boundaryPeer.reviewed_commit===R.boundary_source.commit&&eq(H(R.boundary_source.content),boundaryPeer.source));
check("adapted_obstruction_disclosed",donor.includes(reuse.adapted_obstruction.baseline_body)&&s.includes(reuse.adapted_obstruction.new_body));


const common=["NgCell","ng_cell","same_canonical_columns","actual_predecessor","ng_0_0_10","actual_nongrowing_pullback"];
for(const n of common)check("common_canonical_helper:"+n,block(s,n)===block(R.common_source.content,n));
const commonPeer=JSON.parse(R.common_peer.content);
check("common_genuine_review",commonPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&commonPeer.reviewed_commit===R.common_source.commit&&commonPeer.checks_failed===0&&eq(H(R.common_source.content),commonPeer.source));
function signature(text,name){const i=text.indexOf("theorem "+name)+8+name.length;return text.slice(i,text.indexOf(":=",i)).trim();}
const boundaryName="growing_nine_zero_low_upper_one_forces_next_upper_zero";
const boundaryType=signature(R.boundary_source.content,boundaryName);
check("accepted_boundary_exact_type",boundaryType===deps.growing_boundary.full_type);
const ba=R.boundary_audit.content,bi=ba.indexOf("example")+7;
check("boundary_full_audit_type",ba.slice(bi,ba.indexOf(":=",bi)).trim()===boundaryType);
check("boundary_source_hash",eq(H(R.boundary_source.content),deps.growing_boundary.source));
check("boundary_audit_hash",eq(H(R.boundary_audit.content),deps.growing_boundary.audit));
const carrySignature=signature(R.foundation.content,"carry_congr_upto");
check("Foundation_carry_congruence_signature",carrySignature==="(q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, i ≤ L → carry q i = carry r i");
check("Foundation_identity",H(R.foundation.content).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
const B={};for(const m of s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm))B[m[1]]=block(s,m[1]);
check("first_growing_rejection_uses_exact_emissions",B.growing_ten_twelve_impossible.includes("next_column_overflow_outer p L ha.1 hg")&&B.growing_ten_twelve_impossible.includes("folded_delay_update p L 0 ha.1 ha.2.2.2.1")&&B.growing_ten_twelve_impossible.includes("folded_emission_overflow p L 1"));
check("first_edge_retains_actual_c0",B.incoming_ten_twelve_eleven_nine.includes("refine ⟨hng, carry p 4")&&types[0].full_source.includes("c = carry (columnSum a W) 4"));
check("first_edge_upper4_one",types[0].full_source.includes("[0, 0, 0, 1, 1]"));
check("new_nongrowing_chain_correlation",B.nongrowing_five_six_five_returned.includes("p 3 = 4+3*c")&&B.incoming_two_thirteen_two_returned.includes("p 3 = 1+2*c"));
check("chain_second_clock_not_assumed",B.incoming_two_thirteen_two_returned.includes("by_cases hng : carry p L = 0")&&B.incoming_two_thirteen_two_returned.includes("growing_two_thirteen_impossible"));
check("last_small_fourth_obstruction_both_clocks",B.one_six_eleven_small_impossible.includes("ng_outer_one_impossible")&&B.one_six_eleven_small_impossible.includes("have hthird : p 2 = 6 ∨ p 2 = 15")&&B.one_six_eleven_small_impossible.includes("have hdelay : 5 ≤"));
const fg=B.actual_five_six_five_returned_growing_predecessor;
check("forced_growth_actual_time_guard",fg.includes("(hk : 3 ≤ k)")&&fg.includes("actual_predecessor k W d (by omega) hc hW"));
check("counterfactual_NG_width_derived",fg.includes("simpa only [nextWidth, if_pos hng] using hw")&&fg.includes("subst L"));
check("counterfactual_actual_joins",fg.includes("actual_nongrowing_pullback (k-1) W a 2 13 2 (4+3*c)")&&fg.includes("actual_predecessor (k-1-1) W a2 (by omega) hca2 hW"));
check("counterfactual_bound_retains_c0",fg.includes("nongrowing_five_six_five_returned (columnSum a W) W c ha hL hcbit hng")&&fg.includes("one_six_eleven_small_impossible (columnSum a3 L3) L3 ha3 hL3"));
check("forced_growth_exact_width",fg.includes("have hLW : L+1 = W")&&fg.includes("have hLvalue : L = W-1 := by omega")&&fg.includes("exact ⟨a, hca, ha, hL, hg, hw, he⟩"));
const boundaryUse=B.growing_five_six_five_fourteen_upper_four_impossible;
check("boundary_only_imported_public_use",s.split("GrowingNineUpperCutBoundary."+boundaryName).length-1===1);
check("boundary_applied_to_same_growing_input_index3",boundaryUse.includes("p L ha hg 3 (by omega) hp3 hl4zero hh4"));
check("boundary_ports_derived_from_fourth_scalar",boundaryUse.includes("growing_fourteen_fourth_scalar")&&boundaryUse.includes("hl4 ht3 he3.symm"));
check("boundary_conclusion_index_exact",boundaryUse.includes("change carry (nextColumns p L) ((L+1)-4) = 0 at hz"));
const pub=B[names[1]];
check("strong_endpoint_reuses_first_exact_public",pub.includes(names[0]+"\n      k W d (by omega) hc hW h0 h1 h2 h3"));
check("strong_growth_uses_same_a_and_c0",pub.includes("(k-1) W c0 a (by omega) hca hW hcbit hp0 hp1 hp2 hp3"));
check("same_full_join_carry_transport",pub.includes("(carry_congr_upto\n      (nextColumns (columnSum r (W-1)) (W-1)) (columnSum a W) W her\n      (W-4) (Nat.sub_le W 4)).trans hh4"));
check("natural_width_shift",pub.includes("have hRwidth : (W-1)+1 = W := by omega")&&pub.includes("rw [hRwidth]"));
check("c0_excluded_by_same_boundary",pub.includes("have hcZero : c0 = 0")&&pub.includes("have hcOne : c0 = 1 := by omega")&&pub.includes("hr3 hupperNext"));
check("second_actual_time_normalized",pub.includes("have htime : k-1-1 = k-2 := by omega")&&pub.includes("simpa only [htime] using hcrRaw"));
const strong=types[1].full_source;
for(const x of ["Canonical (orbit 196 (k-1)) a W","Canonical (orbit 196 (k-2)) r (W-1)","4 ≤ W-1","b = carry (columnSum r (W-1)) 2","c = carry (columnSum r (W-1)) 3","e = carry (columnSum r (W-1)) 4","f = carry (columnSum r (W-1)) ((W-1)-4)"])check("strong_exact_binding:"+x,strong.includes(x));
check("strong_two_whole_column_joins",[...strong.matchAll(/\(∀ i : Nat, i < W →/g)].length===2);
check("strong_all_four_bits_bounded",strong.includes("b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1"));
check("strong_both_exact_width_equations",strong.includes("nextWidth (columnSum a W) W = W")&&strong.includes("nextWidth (columnSum r (W-1)) (W-1) = W"));
check("surviving_low_high_profiles",strong.includes("[0, 1, b, c, e]")&&strong.includes("[1, b, c, e, f]")&&strong.includes("[14, 1+9*b, 4+9*c, 5+9*e]"));
check("no_occurrence_or_exclusion_public",types.every(x=>!/\bFalse\b/.test(x.full_source)));
const custody=JSON.parse(R.custody_addendum.content);
check("custody_addendum_only_saved_trace",custody.status==="SAVED_CUSTODY_MATCH_FOUND"&&custody.checks_failed===0&&custody.activity.binary_body_reads===0&&custody.activity.original_job_or_artifact_endpoint_calls===0&&custody.activity.validator_invocations===0);
check("custody_matches_exact_boundary_source",eq(H(R.boundary_source.content),custody.source));
check("custody_object_matches_original_observation",custody.object.bytes===deps.growing_boundary.root_reported_original_acceptance.object_bytes&&custody.object.sha256===deps.growing_boundary.root_reported_original_acceptance.object_sha256);


const scalar=[];
function scan(name,group,domains,premise,conclusion){let assignments=0,satisfying=0,failures=[];function go(i,v){if(i===domains.length){assignments++;if(premise(...v)){satisfying++;if(!conclusion(...v))failures.push(v);}return;}for(const x of domains[i])go(i+1,[...v,x]);}go(0,[]);const r={name,group,assignments,satisfying,failures};scalar.push(r);check("scalar:"+name,failures.length===0,r);}
const X=Array.from({length:19},(_,i)=>i),bit=[0,1],N=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
scan("growing_outer_scalar","first_endpoint",[X,bit,bit],(x,a,b)=>10+10*a===x+1&&Math.floor((x+b)/10)===1,(x,a,b)=>x===9&&a===0&&b===1);
scan("ng_0_0_12","first_endpoint",[X,bit,bit],(x,a,b)=>N(x,0,0,12,a,b),(x,a,b)=>x===6&&a===0&&b===0);
scan("ng_0_0_11","first_endpoint",[X,bit,bit],(x,a,b)=>N(x,0,0,11,a,b),(x,a,b)=>x===5&&a===0&&b===1);
scan("ng_0_1_9","first_endpoint",[X,bit,bit],(x,a,b)=>N(x,0,1,9,a,b),(x,a,b)=>x===9+5*a&&b===1);
scan("ng_0_0_returned_fourth","extension",[X,bit,bit,bit],(x,a,b,c)=>N(x,0,0,9+5*c,a,b),(x,a,b,c)=>x===4+3*c&&a===0&&b===1-c);
scan("ng_0_1_2","extension",[X,bit,bit],(x,a,b)=>N(x,0,1,2,a,b),(x,a,b)=>x===11&&a===1&&b===0);
scan("ng_1_0_returned_fourth","extension",[X,bit,bit,bit],(x,a,b,c)=>N(x,1,0,4+3*c,a,b),(x,a,b,c)=>x===1+2*c&&a===0&&b===1-c);
scan("five_eleven_third_scalar","extension",[X,bit,bit],(x,b,c)=>b===Math.floor((x+c)/10)&&x%10+(5+b)%10===11,x=>x===6||x===15);
scan("fourteen_eleven_third_scalar","extension",[X,bit,bit],(x,b,c)=>b===Math.floor((x+c)/10)&&(x+1)%10+(14+b)%10===11,x=>x===6||x===15);
scan("six_or_fifteen_delay_lower","extension",[[6,15],bit],()=>true,(x,b)=>(x+b)%10>=5);
for(const [name,prior,output,base]of [["growing_six_second_scalar",5,6,1],["growing_five_third_scalar",1,5,4],["growing_nine_fourth_scalar",4,9,5]]){
scan(name,"extension",[X,bit,bit,bit],(x,lo,hi,b)=>hi===Math.floor((x+b)/10)&&(x+lo)%10+(prior+9*lo+hi)%10===output,(x,lo,hi)=>x===base+9*hi&&Math.floor((x+lo)/10)===hi);}
scan("growing_fourteen_fourth_scalar","extension",[X,bit,bit,bit],(x,lo,hi,b)=>hi===Math.floor((x+b)/10)&&(x+lo)%10+(4+9*lo+hi)%10===14,(x,lo,hi,b)=>lo===0&&x===9&&Math.floor((x+lo)/10)===0&&hi===1&&b===1);
const profiles=[];
for(const c of bit){
profiles.push({name:"first_edge_c"+c,row:[5,6,5,9+5*c],low:[0,0,0,0,c],high:[0,0,0,1,1],growth:0,output:[10,12,11,9]});
profiles.push({name:"counterfactual_first_NG_c"+c,row:[2,13,2,4+3*c],low:[0,0,1,0,0],high:[0,1,0,0,1-c],growth:0,output:[5,6,5,9+5*c]});
profiles.push({name:"counterfactual_second_NG_c"+c,row:[1,6,11,1+2*c],low:[0,0,0,1,0],high:[0,0,1,0,1-c],growth:0,output:[2,13,2,4+3*c]});}
for(const b of bit)for(const c of bit)for(const e of bit)for(const f of bit)profiles.push({name:"surviving_bits_"+[b,c,e,f].join(""),row:[14,1+9*b,4+9*c,5+9*e],low:[0,1,b,c,e],high:[1,b,c,e,f],growth:1,output:[5,6,5,9]});
let equations=0;
for(const p of profiles){const cells=p.row.map((x,i)=>{equations+=3;const output=p.growth?(i===0?x%10+1:(x+p.low[i])%10+(p.row[i-1]+p.high[i])%10):(x+p.low[i])%10+(x+p.high[i+1])%10;return{column:i,lower:Math.floor((x+p.low[i])/10)===p.low[i+1],upper:Math.floor((x+p.high[i+1])/10)===p.high[i],emission:output===p.output[i]};});check("local_profile:"+p.name,cells.every(x=>x.lower&&x.upper&&x.emission),{...p,cells});}
check("no_native_original_or_validator_execution",input.native_executions===0&&input.original_endpoint_requests===0&&input.validator_invocations===0);
return{schema:"p196-r134-ten-twelve-eleven-nine-review-checks-v1",reviewed_commit:input.reviewed_commit,checks_passed:C.filter(x=>x.status==="PASS").length,checks_failed:C.filter(x=>x.status==="FAIL").length,checks:C,module:M,endpoints,types,source_axiom_commands:sp,audit_axiom_commands:ap,source_patches:patches,reused_helpers:reused,boundary_type:boundaryType,foundation_carry_congruence_type:carrySignature,scalar_diagnostics:{implications:scalar,first_endpoint_assignments:scalar.filter(x=>x.group==="first_endpoint").reduce((n,x)=>n+x.assignments,0),extension_assignments:scalar.filter(x=>x.group==="extension").reduce((n,x)=>n+x.assignments,0),local_profiles:profiles.length,local_equations:equations,whole_word_searches:0,occurrence_claims:0},native_acceptance:false};}

