function review(input,H) {
const C=[];const check=(name,ok,detail)=>C.push({name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob??b.git_blob_sha1);
const R=input.records,s=R.source.content,a=R.audit.content,api=JSON.parse(R.api.content),reuse=JSON.parse(R.reuse.content),cp=JSON.parse(R.checkpoint.content);
for(const [key,r]of Object.entries(R))check("input_pin:"+key,eq(H(r.content),r.pin));
const M="P196.Actual196NongrowthAdjacency.NineFourteenOneElevenIncomingProfile",n="actual196_nine_fourteen_one_eleven_four_predecessor_profile",f=M+"."+n;
check("paired_origins",R.source.commit===input.reviewed_commit&&R.audit.commit===input.reviewed_commit);
check("only_Foundation_import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
check("audit_only_target_import",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+M]));
const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
check("source_options",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(opts));
check("audit_options",JSON.stringify(a.match(/^set_option .+$/gm))===JSON.stringify(opts));
const cleaned=(s+"\n"+a).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no_holes_new_axioms_unsafe_native_decide",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(cleaned));
check("no_tactic_escape_or_linter_change",!/\b(by_contra|run_tac|elab|macro|syntax)\b|#eval|linter\./.test(cleaned));
check("one_public",JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify([n]));
check("39_private_declarations",[...s.matchAll(/^private (?:theorem|def) /gm)].length===39);
const ps=s.indexOf("theorem "+n)+8+n.length,pe=s.indexOf(":= by",ps),as=a.indexOf("example")+7,ae=a.indexOf(":= by",as);
const raw=s.slice(ps,pe),araw=a.slice(as,ae),type=raw.trim(),atype=araw.trim();
check("complete_type_equal",type===atype);check("complete_raw_type_equal",raw===araw);
check("type_pin",eq(H(type),cp.full_type));
const order=[];let q=0;
while(q<type.length){while(q<type.length&&/\s/.test(type[q]))q++;if(type[q]!=="(")break;let d=0,e=q;for(;e<type.length;e++){if(type[e]==="(")d++;if(type[e]===")"&&--d===0)break;}const b=type.slice(q+1,e);order.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));q=e+1;}
const expected=["k","W","d","hk","hc","hW","h0","h1","h2","h3"];
check("ten_original_callers",JSON.stringify(order)===JSON.stringify(expected),order);
check("audit_application",a.includes("exact "+f+"\n    "+expected.join(" ")));
const sp=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),ap=[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
check("source_axiom_command",JSON.stringify(sp)===JSON.stringify([f]));check("audit_axiom_command",JSON.stringify(ap)===JSON.stringify([f]));
check("print_inside_exact_namespace",s.includes("namespace "+M+"\n")&&s.trimEnd().endsWith("end "+M)&&s.indexOf("#print axioms "+f)<s.lastIndexOf("end "+M));
check("single_complete_audit",[...a.matchAll(/^example\b/gm)].length===1);
check("API_full_maps",api.full_public_types[f]===type&&api.full_expanded_types[f]===atype);
check("API_pair_pins",eq(H(s),api.source)&&eq(H(a),api.audit)&&api.source.commit===input.reviewed_commit&&api.audit.commit===input.reviewed_commit);
check("API_order_count",JSON.stringify(api.argument_order)===JSON.stringify(expected)&&api.explicit_argument_counts[f]===10);
check("API_source_only",api.native_acceptance===false&&cp.native_acceptance===false);


const origins={[R.baseline_obstruction.commit]:R.baseline_obstruction.content,[R.baseline_returned.commit]:R.baseline_returned.content};
check("30_reused_helpers",reuse.exact_retained_helpers.length===30);
const helpers=reuse.exact_retained_helpers.map(h=>{const ok=s.includes(h.body)&&(origins[h.origin_commit]??"").includes(h.body);check("reused_helper:"+h.name,ok&&eq(H(h.body),h.pin));return{name:h.name,origin_commit:h.origin_commit,origin_path:h.origin_path,...H(h.body),byte_identical:ok};});
check("28_plus_2_reuse_partition",helpers.filter(x=>x.origin_commit===R.baseline_obstruction.commit).length===28&&helpers.filter(x=>x.origin_commit===R.baseline_returned.commit).length===2);
check("whole_source_assembly",reuse.whole_source_assembly.map(x=>x.body).join("")===s);
reuse.whole_source_assembly.forEach((x,i)=>check("assembly_pin:"+i+":"+x.kind,eq(H(x.body),x.pin)));
const pre=reuse.shared_growing_derivation_prefix;
check("shared_growing_prefix_origin",R.baseline_obstruction.content.includes(pre.before)&&s.includes(pre.after));
check("shared_growing_prefix_only_indent",pre.after===pre.before.split("\n").map(x=>x?"  "+x:x).join("\n"));
for(const [r,b]of [["baseline_obstruction_review","baseline_obstruction"],["baseline_returned_review","baseline_returned"]]){const j=JSON.parse(R[r].content);check("genuine_reused_review:"+r,j.schema==="p196-independent-source-api-review-v1"&&j.status==="SOURCE_API_PASS_NATIVE_PENDING"&&j.checks_failed===0&&j.blockers.length===0&&j.reviewed_commit===R[b].commit);}
const decl=[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)],B={};
decl.forEach((m,i)=>B[m[1]]=s.slice(m.index,i+1<decl.length?decl[i+1].index:s.indexOf("\n#print",m.index)));
const pub=B[n],ng=["incoming_nine_fourteen_one_eleven","incoming_four_seventeen_zero_five","incoming_two_eight_ten_two"];
for(const x of ng){check("both_clock_cases:"+x,B[x].includes("by_cases hng : carry p L = 0")&&B[x].includes("carry p L = 1 := by omega")&&B[x].includes("False.elim"));check("both_actual_cut_arrays:"+x,B[x].includes("[carry p 0, carry p 1, carry p 2, carry p 3, carry p 4]")&&B[x].includes("[carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)]"));}
check("first_clock_exclusion",B[ng[0]].includes("growing_nine_fourteen_one_impossible p L ha hL hg h0 h1 h2"));
check("second_clock_exclusion",B[ng[1]].includes("growing_four_seventeen_impossible p L ha hL hg h0 h1"));
check("third_clock_exclusion",B[ng[2]].includes("growing_two_eight_ten_two_impossible p L ha hL hg h0 h1 h2 h3"));
check("third_growth_keeps_same_back_cuts",B.growing_two_eight_ten_two_impossible.includes("(high_transition p L 2 ha (by omega))")&&B.growing_two_eight_ten_two_impossible.includes("(p 3) (carry p (L-2)) (carry p (L-3)) hc hd he3.symm"));
check("final_outer_one_uses_positivity",B.incoming_one_four_five_one.includes("ng_head_one_impossible")&&B.incoming_one_four_five_one.includes("ha.2.1"));
check("final_fourth_same_back_transition",B.incoming_one_four_five_one.includes("(high_transition p L 3 ha (by omega)) he3.symm"));
check("new_scalar_retains_all_binary_cases",["hcCases","hdCases","heCases"].every(x=>B.growing_one_fourth.includes(x))&&B.growing_one_fourth.includes("c = 1 ∧ d = 0 ∧ e = 0 ∧ x = 9"));
check("final_existential_bit_is_actual_high1",B.incoming_one_four_five_one.includes("exact ⟨hg, carry p (L-1), hb"));
check("final_low4_derived",B.incoming_one_four_five_one.includes("have hl4 : carry p 4 = 1")&&B.incoming_one_four_five_one.includes("rw [hp3, hl3fixed] at ht"));
check("actual_pullback_original_witness",B.actual_nongrowing_pullback.includes("actual_predecessor k W d hk hc hW")&&B.actual_nongrowing_pullback.includes("exact ⟨a, hprev, ha, hng, hstep, he, hP⟩"));
check("actual_ng_width_preserved",B.actual_nongrowing_pullback.includes("simpa only [nextWidth, if_pos hng] using hstep")&&B.actual_nongrowing_pullback.includes("subst L"));
check("three_successive_actual_ng_pulls",["actual_nongrowing_pullback k W d 9 14 1 11","actual_nongrowing_pullback (k-1) W a1 4 17 0 5","actual_nongrowing_pullback (k-2) W a2 2 8 10 2"].every(x=>pub.includes(x)));
check("fourth_actual_pull",pub.includes("actual_predecessor (k-3) W a3 (by omega) hca3 hW"));
for(const i of [2,3,4])check("time_subtraction:"+i,pub.includes("k-"+(i-1)+"-1 = k-"+i+" := by omega"));
check("growing_width_derived",pub.includes("have hwidth4 : L+1 = W")&&pub.includes("if_neg hng4")&&pub.includes("have hLW : L = W-1 := by omega")&&pub.includes("subst L"));
for(const [i,w]of [[1,"W"],[2,"W"],[3,"W"],[4,"(W-1)"]]){check("canonical_witness:"+i,type.includes("Canonical (orbit 196 (k-"+i+")) a"+i+" "+w));check("admissible_witness:"+i,type.includes("Admissible "+w+" (columnSum a"+i+" "+w+")"));check("full_width_join:"+i,type.includes("nextWidth (columnSum a"+i+" "+w+") "+w+" = W"));}
check("four_whole_column_joins",[...type.matchAll(/\(∀ i : Nat, i < W →/g)].length===4);
check("original_k4_W5_guards",type.includes("(hk : 4 ≤ k)")&&type.includes("(hW : 5 ≤ W)"));
check("oldest_width4_retained",type.includes("4 ≤ W-1"));
check("necessary_cover_not_occurrence_or_exclusion",!/\bFalse\b/.test(type)&&type.includes("∃ a1 a2 a3 a4 : Nat → Nat, ∃ b : Nat"));


const scalar=[];let count=0,satisfying=0,bad=[];
for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){count++;if(a===Math.floor((x+1)/10)&&0===Math.floor((x+b)/10)&&5+10*a===2*x+1+b){satisfying++;if(!(x===2&&a===0&&b===0))bad.push({x,a,b});}}
scalar.push({name:"ng_1_0_5",assignments:count,satisfying,failures:bad});
count=0;satisfying=0;bad=[];
for(let r=0;r<10;r++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){count++;if((r+b)%10+(4+9*b+c)%10===2){satisfying++;bad.push({r,b,c});}}
scalar.push({name:"small_four_delayed_output_two_impossible",assignments:count,satisfying,failures:bad,scope:"Unbounded x occurs only modulo10; all ten residues checked."});
count=0;satisfying=0;bad=[];
for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++)for(let e=0;e<=1;e++){count++;if(d===Math.floor((x+e)/10)&&(x+c)%10+(2+9*c+d)%10===1){satisfying++;if(!(c===1&&d===0&&e===0&&x===9))bad.push({x,c,d,e});}}
scalar.push({name:"growing_one_fourth",assignments:count,satisfying,failures:bad});
scalar.forEach(x=>check("new_scalar:"+x.name,x.failures.length===0,x));
const profiles=[{row:[4,17,0,5],low:[0,0,1,0,0],high:[0,1,0,0,1],output:[9,14,1,11],growth:0},{row:[2,8,10,2],low:[0,0,0,1,0],high:[0,0,1,0,0],output:[4,17,0,5],growth:0},{row:[1,4,5,1],low:[0,0,0,0,0],high:[0,0,0,0,0],output:[2,8,10,2],growth:0},...[0,1].map(b=>({row:[10,3+9*b,11,9],low:[0,1,b,1,1],high:[1,b,1,0,0],output:[1,4,5,1],growth:1,b}))];
let equalities=0;
for(const [i,p]of profiles.entries()){const cells=p.row.map((x,j)=>{equalities+=3;const y=p.growth?(j===0?(x+p.low[j])%10+1:(x+p.low[j])%10+(p.row[j-1]+p.high[j])%10):(x+p.low[j])%10+(x+p.high[j+1])%10;return {i:j,low:Math.floor((x+p.low[j])/10)===p.low[j+1],high:Math.floor((x+p.high[j+1])/10)===p.high[j],emission:y===p.output[j]};});check("displayed_profile:"+i,cells.every(x=>x.low&&x.high&&x.emission),{...p,cells});}
check("zero_native_or_original_execution",input.native_executions===0&&input.original_endpoint_requests===0);
return {schema:"p196-r134-nine-fourteen-one-eleven-review-checks-v1",reviewed_commit:input.reviewed_commit,checks_passed:C.filter(x=>x.status==="PASS").length,checks_failed:C.filter(x=>x.status==="FAIL").length,checks:C,module:M,endpoints:[f],full_public_types:{[f]:type},full_expanded_types:{[f]:atype},raw_public_types:{[f]:raw},raw_expanded_types:{[f]:araw},raw_source_audit_types_equal:raw===araw,type_pin:H(type),argument_order:order,source_axiom_commands:sp,audit_axiom_commands:ap,reused_helpers:helpers,scalar_diagnostics:{assignments:scalar.reduce((n,x)=>n+x.assignments,0),implications:scalar,displayed_profiles:profiles.length,displayed_equalities:equalities},native_acceptance:false};
}
