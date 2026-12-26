function reviewMirroredSeventeenNine(I,H) {
"use strict";
const checks=[];
const P=s=>{const b=H.utf8(s);return {bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(name,pass,evidence){if(!pass)throw new Error("REVIEW_CHECK_FAILED:"+name);checks.push({name,pass:true,evidence});}
const eq=(name,a,b)=>check(name,same(a,b),typeof a==="string"?{actual:P(a),expected:P(b)}:{actual:a,expected:b});
const pinOnly=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const current=JSON.parse(I.current),prior=JSON.parse(I.prior);
eq("current_packet_exact",P(I.current),{bytes:104913,sha256:"d2acb6a678d623cac9944758de0cbdf5e6377878e1493db016a47ee493d6c60d",git_blob:"7ac333aebbff616dfea0911360ac7abb58027f00"});
eq("prior_packet_exact",P(I.prior),{bytes:103606,sha256:"f0d3e1526abd497dcacd3c422c5550afec2e1f0848dfe7657c4dc8b313b364ad",git_blob:"56adb02f76b1a52fcac4f1d07ae8ddb9586f71a5"});
eq("accepted_context_exact",P(I.accepted),{bytes:7999,sha256:"9b9b70788175019cb1432ab08eec1bc5c6b56574e628a051a06cd285b9c6914e",git_blob:"7e3d62a86f7d28aa97a2b8526a47ab6e84650b9a"});
eq("foundation_context_exact",P(I.foundation),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
eq("current_file_count",Object.keys(current.files).length,14);
eq("prior_file_count",Object.keys(prior.files).length,13);
const F={},V={};
for(const [label,packet,out] of [["current",current,F],["prior",prior,V]])for(const [path,d] of Object.entries(packet.files)){check(label+"_file_text:"+path,typeof d.content==="string");eq(label+"_file_pin:"+path,P(d.content),pinOnly(d));out[path]=d.content;}
const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming";
const endpoint="physical_mirrored_seventeen_nine_incoming";
const sourcePath="ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt";
const S=F[sourcePath],S0=V[sourcePath],A=F["ImportedAudit.lean.txt"],A0=V["ImportedAudit.lean.txt"];
const X=JSON.parse(F["BUILD_INPUTS.json"]),X0=JSON.parse(V["BUILD_INPUTS.json"]);
eq("module_identity",current.module,module);
eq("source_descriptor",P(S),pinOnly(current.source));
eq("audit_descriptor",P(A),pinOnly(current.audit));
eq("exact_current_source",P(S),{bytes:13874,sha256:"5b4512f5b9347c77da6f6665266b4a033883e7ab7cf2cf491ed520dd125053f2",git_blob:"146a6334566518310771155f6d1c0a1152706bb4"});
eq("exact_current_audit",P(A),{bytes:3630,sha256:"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4",git_blob:"cceb8c735315aa47574dbf707e2c315db7d849d6"});
const before="    by_contra hSmall\n",after="    apply Classical.byContradiction\n    intro hSmall\n";
eq("one_original_tactic_site",S0.split(before).length-1,1);
eq("one_repaired_tactic_site",S.split(after).length-1,1);
eq("source_forward_delta",S,S0.replace(before,after));
eq("source_inverse_delta",S0,S.replace(after,before));
eq("source_delta_32_bytes",P(S).bytes-P(S0).bytes,32);
eq("audit_unchanged",A,A0);
const repair=JSON.parse(F["SOURCE_REPAIR.json"]);
eq("repair_before",repair.before,before);
eq("repair_after",repair.after,after);
eq("repair_previous_packet",repair.previous_packet,P(I.prior));
check("repair_is_pre_native_only",repair.status==="PRE_NATIVE_API_CORRECTION"&&repair.old_native_invocations===0&&repair.new_native_invocations===0);
eq("construction_private_delta",X.private,X0.private.replace(before,after));
for(const k of Object.keys(X).filter(k=>k!=="private"))eq("construction_field_unchanged:"+k,X[k],X0[k]);
function head(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=src.match(re);if(!m)throw new Error("HEAD_MISSING:"+name);const e=src.indexOf(" := by",m.index);if(e<0)throw new Error("HEAD_END:"+name);return src.slice(m.index,e);}
const declarations=[...S.matchAll(/^(private )?theorem ([A-Za-z_]\w*)/gm)].map(m=>({private:!!m[1],name:m[2]}));
eq("exact_declaration_list",declarations,[
{private:true,name:"back_equation"},{private:true,name:"growth_identity"},{private:true,name:"a_growth_output"},{private:true,name:"e_growth_output"},{private:true,name:"e_profile_from_u_back"},{private:true,name:"a_profile_from_small_output"},{private:true,name:"mirrored_upper_sixteen_values"},{private:true,name:"scalar_mirrored_seven_rows"},{private:true,name:"values_to_incoming_profiles"},{private:true,name:"actual_mirrored_bounded"},{private:false,name:endpoint}]);
for(const d of declarations)eq("declaration_header_unchanged:"+d.name,head(S,d.name),head(S0,d.name));
eq("whole_public_declaration_unchanged",S.slice(S.indexOf("theorem "+endpoint+"\n")),S0.slice(S0.indexOf("theorem "+endpoint+"\n")));
eq("one_foundation_import",[...S.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]);
eq("one_target_audit_import",[...A.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[module]);
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
eq("strict_source_options",[...S.matchAll(/^set_option [^\n]+$/gm)].map(m=>m[0]),options);
eq("strict_audit_options",[...A.matchAll(/^set_option [^\n]+$/gm)].map(m=>m[0]),options);
const cleaned=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no_admission_or_custom_elaboration",!/\b(sorry|admit|native_decide|unsafe|implemented_by|run_tac|elab)\b/.test(cleaned)&&!/^axiom\b/m.test(cleaned));
check("supported_contradiction_spelling",!/\bby_contra\b/.test(cleaned)&&cleaned.includes(after));
check("public_proof_no_omega",!/\bomega\b/.test(X.proof));
eq("source_axiom_query",[...S.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),[module+"."+endpoint]);
eq("audit_axiom_query",[...A.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),[module+"."+endpoint]);

function binderNames(args){let depth=0,start=-1;const names=[];for(let i=0;i<args.length;i++){const c=args[i];if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){depth--;if(depth<0)throw new Error("BINDER_BALANCE");if(depth===0){const b=args.slice(start,i),colon=b.indexOf(":");if(colon<0)throw new Error("BINDER_COLON");names.push(...b.slice(0,colon).trim().split(/\s+/));}}}if(depth!==0)throw new Error("BINDER_UNCLOSED");return names;}
const names=binderNames(X.args);
const expectedNames=["a","e","u","A","E","L","m","ha","he","hu","hAE","hEL","hag","heg","hae","heu","hU0","hT0","hR0","hRoom","hEPrevious","hEPreviousBack","hELow","hAPrevious","hAPreviousBack","hABack","hALow","hUL","hUB","hTL","hTB","hRL","hRB"];
eq("complete_33_argument_interface",names,expectedNames);
eq("private_actual_point_15_arguments",binderNames(X.pointArgs),["u","L","k","hu","hk","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hUpper"]);
const oldHead=head(I.accepted,"physical_seventeen_nine_incoming");
const oldArgs=oldHead.slice(oldHead.indexOf("\n")+1,oldHead.indexOf(" :\n    let k := m+1"));
const ports=[
["(hTL : carry (nextColumns u L) (m+1)=0)","(hTL : carry (nextColumns u L) (m+1)=1)"],
["(hTB : carry (nextColumns u L) (L-(m+1))=1)","(hTB : carry (nextColumns u L) (L-(m+1))=0)"],
["(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)","(hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)"]];
let adapted=oldArgs;for(const [a,b]of ports){eq("unique_accepted_port:"+a,adapted.split(a).length-1,1);adapted=adapted.replace(a,b);}
eq("accepted_33_arguments_exact_except_three_ports",X.args,adapted);
check("no_added_current_U_or_Q_selector_premise",!/\(h\w* : (?:u \(m\+1\)=9|.*Q.*(?:9|10|11|14))/.test(X.args));
const publicHead="theorem "+endpoint+"\n"+X.args+" :\n"+X.goal;
const publicDecl=publicHead+" := by\n"+X.proof;
const sourceReconstruction=X.header+X.copied.back_equation+X.copied.growth_identity+X.private+X.rows+X.scalarRows+X.profileScalar+"private theorem actual_mirrored_bounded\n"+X.pointArgs+" :\n"+X.pointGoal+" := by\n"+X.pointProof+publicDecl+"\nend "+module+"\n\n#print axioms "+module+"."+endpoint+"\n";
eq("complete_source_reconstruction",S,sourceReconstruction);
eq("complete_public_header_file",F["public/"+endpoint+".lean.txt"],publicHead+"\n");
eq("complete_public_proof_file",F["proofs/"+endpoint+".lean.txt"],X.proof);
eq("source_public_header",head(S,endpoint),publicHead);
const application="MirroredSeventeenRows (u k) (T k) (R k) (Q k)\n        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))\n        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))";
eq("one_predicate_application_in_public_goal",X.goal.split(application).length-1,1);
const substitutions={x:"(u k)",t:"(T k)",r:"(R k)",q:"(Q k)",eta:"(carry u (L-(k+1)))",theta:"(carry T (L-(k+1)))",phi:"(carry R (L-(k+1)))",ul:"(carry u (k+1))",tl:"(carry T (k+1))",rl:"(carry R (k+1))"};
const expandedRows=X.rowExpansion.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,m=>substitutions[m]);
const expandedGoal=X.goal.replace(application,"("+expandedRows+")");
const expandedExample="example\n"+X.args+" :\n"+expandedGoal+" := by\n  simpa only ["+module+".MirroredSeventeenRows] using\n    ("+module+"."+endpoint+" "+names.join(" ")+")\n";
const auditReconstruction="import "+module+"\n\n"+X.settings+expandedExample+"\n#print axioms "+module+"."+endpoint+"\n";
eq("full_imported_audit_independent_reconstruction",A,auditReconstruction);
eq("one_full_imported_example",(A.match(/^example\b/gm)||[]).length,1);
check("literal_rows_in_audit_goal",!expandedGoal.includes("MirroredSeventeenRows")&&expandedGoal.includes("(carry R (k+1))=0"));
check("Q_cover_is_only_conclusion_side",X.goal.includes("((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →"));
function topConjuncts(t){let d=0,st=0;const out=[];for(let i=0;i<t.length;i++){if(t[i]==="(")d++;if(t[i]===")")d--;if(t[i]==="∧"&&d===0){out.push(t.slice(st,i).trim());st=i+1;}}out.push(t.slice(st).trim());return out;}
const conjunctions=topConjuncts(X.goal.slice(X.goal.indexOf("    e k≤8")));
eq("nine_outer_fields",conjunctions.length,9);
eq("first_seven_incoming_fields",conjunctions.slice(0,7),["e k≤8","u k=e k+8","a k=e k+10","carry e (E-k)=0","carry e (k+1)=0","carry a (A-k)=1","carry a (k+1)=1"]);
eq("context_copy_matches_independent_accepted_raw",F["context/ACCEPTED_SEVENTEEN_NINE_INCOMING.lean.txt"],I.accepted);
for(const n of ["back_equation","growth_identity"]){const declaration=X.copied[n];check("complete_accepted_helper_copy:"+n,I.accepted.includes(declaration)&&S.includes(declaration),{declaration:P(declaration),header:head(S,n)});}

const apiNames=["carry_bounded","folded_carry_transition","next_column_overflow_interior","folded_emission_no_overflow","admissible_next","output_bounded","column_equation"];
const foundationApi={};
for(const n of apiNames)foundationApi[n]=head(I.foundation,n);
const expectedApi={
carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
next_column_overflow_interior:"theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)\n    (hi0 : 0 < i) (hi : i < L)\n    (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 1) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =\n      q i + q (i - 1) + carry q i + carry q (L - i)",
folded_emission_no_overflow:"theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
admissible_next:"theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :\n    Admissible (nextWidth q L) (nextColumns q L)",
output_bounded:"theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9",
column_equation:"theorem column_equation (q : Nat → Nat) (i : Nat) :\n    output q i + 10 * carry q (i + 1) = q i + carry q i"};
for(const n of apiNames)eq("foundation_api_exact:"+n,foundationApi[n],expectedApi[n]);
check("foundation_admissibility_fields",I.foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
check("foundation_nextWidth_definition",I.foundation.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
const requiredPoint=[
["local_clocks","have hTNG : carry T L=0 := hT0\n  have hRNG : carry R L=0 := hR0"],
["local_mirrored_ports","have hTLow : carry T k=1 := hTL\n  have hTBack : carry T (L-k)=0 := hTB\n  have hRLow : carry R k=0 := hRL\n  have hRBack : carry R (L-k)=1 := hRB"],
["T_admissible","simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu"],
["R_admissible","simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm"],
["actual_inner_bits","let eta := carry u (L-(k+1))\n  let theta := carry T (L-(k+1))\n  let phi := carry R (L-(k+1))"],
["reflected_normalization","change 1=(u k+eta)/10 at hUBEq\n  change 0=(T k+theta)/10 at hTBEq\n  change 1=(R k+phi)/10 at hRBEq"],
["exact_emission_aliases","change T k=(u k+carry u k)%10+(u k+eta)%10 at hTF\n  change R k=(T k+carry T k)%10+(T k+theta)%10 at hRF\n  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQF"],
["low_equations","hUNext hTNext hRNext hValues hAllowed"],
["conclusion_only_cover","refine ⟨hValues,?_⟩\n  intro hAllowed"]];
for(const[n,t]of requiredPoint)check("actual_point:"+n,X.pointProof.includes(t));
for(const row of ["u","T","R"]){check("actual_bit_bound:"+row,X.pointProof.includes("carry_bounded "+row+" L "));check("actual_reflection:"+row,X.pointProof.includes("back_equation "+row+" L k "));check("actual_emission:"+row,X.pointProof.includes("folded_emission_no_overflow "+row+" L k "));}
const requiredPublic=[
["positive_current_index","have hk0 : 0<k := Nat.zero_lt_succ m"],
["current_A_room","have hkA : k<A := hRoom"],
["E_room_from_width","exact Nat.lt_trans hkA (Nat.lt_succ_self A)"],
["U_room_from_width","exact Nat.lt_trans hkE (Nat.lt_succ_self E)"],
["predecessor_index","have hPrevious : k-1=m := Nat.add_sub_cancel m 1"],
["SAME_A_agreement","have hAAt : nextColumns a A k=e k := hae k hkE"],
["SAME_E_agreement","have hEAt : nextColumns e E k=u k := heu k hkL"],
["A_growth_rewrite","rw [hPrevious,hAAt,hAPrevious,hAPreviousBack,hABackAt] at hAGrowth"],
["E_growth_rewrite","rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth"],
["E_profile_exact_call","hEUpper hEInner hUInner hEBack hELowNext hUIdentity hUBack"],
["A_profile_actual_bound","(carry a (A-(k+1))) (ha.2.2.1 k hkA)"],
["actual_point_bound_projection","hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hEProfile.2.2.2.2"],
["incoming_equality_projection","(carry u (k+1)) hEProfile.2.2.2.1 hAProfile.1 hUNext hRow.1"],
["final_order","exact ⟨hEProfile.1,hEProfile.2.2.2.1,hAProfile.1,\n    hEProfile.2.1,hEProfile.2.2.1,hABackAt,hANext,hProfiles,hRow.2⟩"]];
for(const[n,t]of requiredPublic)check("public_composition:"+n,X.proof.includes(t));
check("exact_E_profile_field_order",head(S,"e_profile_from_u_back").endsWith("e≤8 ∧ back=0 ∧ low=0 ∧ u=e+8 ∧ u≤16"));
check("explicit_quotient_identities_upper_bound",X.private.includes("have hXMod := Nat.mod_add_div x 10")&&X.private.includes("have hEtaMod := Nat.mod_add_div (x+eta) 10")&&X.private.includes("rw [hXDiv] at hXMod")&&X.private.includes("rw [hEtaDiv] at hEtaMod"));
check("small_t_contradiction_R_bound",X.private.includes("have hRLower : 9≤r := by omega")&&X.private.includes("have hTThree : t≤3 := by omega")&&X.private.includes("Nat.mod_le (t+1) 10")&&X.private.includes("Nat.mod_le (t+theta) 10"));
check("ordinary_kernel_decide_in_literal_row_cases",X.scalarRows.includes("all_goals first | decide | omega")&&!X.scalarRows.includes("native_decide"));

const suppliedRows=[
[9,9,9,9,1,0,1,0,1,0],
[12,4,9,9,0,0,1,1,0,0],
[13,6,14,9,0,1,1,1,0,1],
[13,7,15,10,1,0,0,1,0,1],
[13,7,15,11,1,0,1,1,0,1],
[14,8,17,14,0,0,0,1,0,1],
[14,9,9,9,1,0,1,1,1,0]];
const fieldNames=["x","t","r","q","eta","theta","phi","ul","tl","rl"];
const compact=s=>s.replace(/\s+/g,"");
const literal=values=>"("+values.map((v,i)=>fieldNames[i]+"="+v).join(" ∧ ")+")";
eq("complete_seven_row_definition",compact(X.rows.slice(X.rows.indexOf(":=")+2)),compact(suppliedRows.map(literal).join(" ∨ ")));
eq("complete_seven_row_expansion",compact(X.rowExpansion),compact(suppliedRows.map(literal).join(" ∨ ")));
const suppliedEquationResults=[];
for(let i=0;i<suppliedRows.length;i++){
const[x,t,r,q,eta,theta,phi,ul,tl,rl]=suppliedRows[i];
const equations=[
["U_back",Math.floor((x+eta)/10),1],
["T_back",Math.floor((t+theta)/10),0],
["R_back",Math.floor((r+phi)/10),1],
["T_emission",x%10+(x+eta)%10,t],
["R_emission",(t+1)%10+(t+theta)%10,r],
["Q_emission",r%10+(r+phi)%10,q],
["U_next_low",Math.floor(x/10),ul],
["T_next_low",Math.floor((t+1)/10),tl],
["R_next_low",Math.floor(r/10),rl]];
check("supplied_row_equations:"+i,equations.every(e=>e[1]===e[2]),{row:suppliedRows[i],equations});
check("supplied_row_cover:"+i,[9,12,13,14].includes(x)&&[9,10,11,14].includes(q)&&[eta,theta,phi,ul,tl,rl].every(v=>v===0||v===1));
suppliedEquationResults.push({row:suppliedRows[i],equations});
}
const incomingProfiles=[[9,1,11,0],[12,4,14,1],[13,5,15,1],[14,6,16,1]];
for(const [x,e,a,ul]of incomingProfiles){
check("supplied_incoming_profile:"+x,x===e+8&&a===e+10&&ul===Math.floor(x/10),{x,e,a,ul});
check("incoming_literal_retained:"+x,compact(X.goal).includes(compact("(u k="+x+" ∧ e k="+e+" ∧ a k="+a+" ∧ carry u (k+1)="+ul+")")));
}
const provenance=JSON.parse(F["PROVENANCE.json"]),author=JSON.parse(F["AUTHOR_CHECKS.json"]);
check("source_only_native_status",provenance.status==="SOURCE_ONLY_UNCOMPILED"&&provenance.native_accepted===false&&author.native.compile===false&&author.native.replay===false&&author.native.full_type_audit===false);
eq("accepted_provenance_git",provenance.source_parent.git_blob,P(I.accepted).git_blob);
eq("declared_public_argument_count",provenance.public_argument_count,names.length);
eq("author_metadata_source_rebound",author.source,P(S));
eq("author_metadata_audit_rebound",author.audit,P(A));
eq("current_packet_author_metadata",current.author_checks,author);
const filePins={};for(const[path,text]of Object.entries(F))filePins[path]=P(text);
return {
schema:"p196-independent-mirrored-seventeen-nine-source-review-v1",
status:"PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING",
reviewer:"/root/support_witness_lean",
source_author:"/root",
module,endpoints:[module+"."+endpoint],
packet:P(I.current),prior_packet:P(I.prior),source:P(S),audit:P(A),
full_endpoint_type:publicHead,full_expanded_example:expandedExample,full_audit:A,
public_arguments:names,outer_profile_fields:conjunctions,
source_correction_requested:false,
correction_history:{original_issue:I.original_issue,current_resolution:"Exact one-site preventive Classical.byContradiction repair; public declaration and imported audit unchanged.",before,after,source_byte_delta:32,new_target_native_failure_claimed:false},
accepted_helper_context:P(I.accepted),foundation_context:P(I.foundation),
helper_copies:Object.fromEntries(Object.entries(X.copied).map(([n,s])=>[n,{pin:P(s),declaration:s}])),
foundation_api_headers:foundationApi,
accepted_api_port_delta:ports,
declarations,file_pins:filePins,
supplied_rows: suppliedEquationResults,
supplied_incoming_profiles:incomingProfiles,
check_count:checks.length,checks,all_checks_pass:true,
mathematical_finding_count:I.findings.length,findings:I.findings,
execution:{reviewer_javascript_executed:true,author_programs_executed:false,author_local_model_executed:false,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,host_probes:0,provider_original_acquisitions:0,ref_mutations:0,carry_assignment_searches:0,orbit_searches:0,fixed_supplied_rows:7,fixed_supplied_equations:63,manual_symbolic_completeness_review:true},
limitations:["The current source is uncompiled. This review does not establish Lean elaboration or runtime resource behavior.","The supplied-row substitutions check only the seven literal rows; completeness was reviewed symbolically against the Lean proof and actual carry premises.","No actual196 occurrence, globally admissible realization, selected-exit existence or unbounded recurrence is established by this new physical theorem.","The preventive API correction is recorded separately from native failures of other targets."],
program:I.program_pin,
reproduction_inputs:{current:P(I.current),prior:P(I.prior),accepted:P(I.accepted),foundation:P(I.foundation),hash_helper:I.hash_helper_pin}
};
}
