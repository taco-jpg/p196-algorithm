function reviewNineSeven(I,U,G){
const checks=[],C=(id,ok,details={})=>checks.push({id,status:ok?"PASS":"FAIL",details});
const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b)};};
const S=I.source.content,A=I.audit.content,D=I.delta.data,API=I.api.data;
const M="P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineSevenExclusion";
const N=["six_step_head749_fourth_nine_fifth_ne_seven","actual196_head749_fourth_nine_fifth_ne_seven"];
C("source.full_identity",JSON.stringify(pin(S))===JSON.stringify({bytes:34590,sha256:"657db296c97ebf7f1390c2b9c3fb7555605dfbe0af2150b95186012c37169832",git_blob:"cb9696c7ad680837f10bcacef84e5d48495edf3f"}),pin(S));
C("audit.full_identity",JSON.stringify(pin(A))===JSON.stringify({bytes:1242,sha256:"0b50dd06822da4604e62d99a5321d79f22e6f8871f9689d20df74ffc35913222",git_blob:"c3a2763f745fda2cc3cba50cca6f299c9e2059df"}),pin(A));
C("paired_origin",I.source.commit===I.audit.commit&&I.source.commit==="a26992795065783a2471dc3670388c9f3dc33c7e"&&API.paired_source_audit_commit===I.source.commit);
const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
C("three_exact_imports",JSON.stringify(imports)===JSON.stringify(["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds","P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic","P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34Obstruction"]),{imports});
C("audit_import_and_namespace",A.startsWith("import "+M+"\n")&&S.includes("namespace "+M+"\n")&&S.includes("\nend "+M+"\n"));
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
C("source_audit_options",options.every(x=>S.includes(x)&&A.includes(x)));
C("no_admissions_or_axiom_declarations",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s|^opaque\s/m.test(S));
const declarations=[...S.matchAll(/^(private )?theorem ([A-Za-z_][A-Za-z0-9_]*)/gm)];
C("declaration_inventory",declarations.length===34&&declarations.filter(x=>x[1]).length===32&&JSON.stringify(declarations.filter(x=>!x[1]).map(x=>x[2]))===JSON.stringify(N),{private_helpers:32,public_endpoints:2});
const types={},fullPins={},examples=[...A.matchAll(/^example\n([\s\S]*?) := by\n  exact ([^\n]+)/gm)];
for(let k=0;k<N.length;k++){const n=N[k],m="theorem "+n+"\n",start=S.indexOf(m),end=S.indexOf(" := by",start),t=S.slice(start+m.length,end);types[n]=t;fullPins[n]=pin(t);
C("type."+n,fullPins[n].bytes===[228,236][k]&&t===API.full_public_types[n]&&t===examples[k]?.[1],fullPins[n]);
const expected=k===0?["f","L","ha","h0","h1","h2"]:["t","q","W","ht","hq","h0","h1","h2"];
C("audit_arguments."+n,examples[k]?.[2]===n+" "+expected.join(" ")&&JSON.stringify(API.argument_order[n])===JSON.stringify(expected),{arguments:expected});
const after=S.slice(end+7),next=after.search(/\n(?:private theorem |theorem |\/--|#print axioms )/),body=next<0?after:after.slice(0,next);
C("public_no_omega."+n,!/\bomega\b/.test(body));
C("axiom_queries."+n,S.includes("#print axioms "+M+"."+n)&&A.includes("#print axioms "+M+"."+n));}
C("exact_two_audit_examples",examples.length===2);
const oldN="actual196_head749_fourth_nine_fifth_ne_six",oldS=I.nine6_source.content,oldStart=oldS.indexOf("theorem "+oldN+"\n"),oldType=oldS.slice(oldStart+("theorem "+oldN+"\n").length,oldS.indexOf(" := by",oldStart));
const args=types[N[1]].split(" :\n")[0];
C("original_eight_arguments_unchanged",args===oldType.split(" :\n")[0]&&args===API.original_actual_arguments.text&&pin(args).bytes===184,pin(args));

const extract=(s,n)=>{const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error("Missing declaration "+n);const rest=s.slice(m.index),end=rest.slice(1).search(/\n(?:private theorem |theorem |\/--|#print axioms |end )/);return(end<0?rest:rest.slice(0,end+1)).trimEnd()+"\n";};
const origins=Object.fromEntries(["extra_source","fourth2_source","fourth4_source","nine6_source"].map(k=>[I[k].commit,I[k]]));
const reuse=[];
for(const h of D.helpers){const a=extract(S,h.name),b=extract(origins[h.origin].content,h.name),p=pin(a);const equal=a===b&&p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob===h.git_blob_sha1;C("reused_helper."+h.name,equal,{origin:h.origin,...p});reuse.push({name:h.name,origin:h.origin,...p,whole_equal:a===b});}
C("exact21_reused_helpers",D.helpers.length===21&&new Set(D.helpers.map(h=>h.name)).size===21);
const blockResults=[];
for(let i=0;i<D.whole_blocks.length;i++){const b=D.whole_blocks[i],bp=pin(b.before),ap=pin(b.after);C("block_bindings."+b.name,S.includes(b.after)&&origins[b.origin].content.includes(b.before)&&bp.bytes===b.before_pin.bytes&&bp.sha256===b.before_pin.sha256&&bp.git_blob===b.before_pin.git_blob_sha1&&ap.bytes===b.after_pin.bytes&&ap.sha256===b.after_pin.sha256&&ap.git_blob===b.after_pin.git_blob_sha1,{origin:b.origin,before:bp,after:ap});
let f=b.before,positions=true;for(const p of b.patches){if(f.slice(p.offset_before,p.offset_before+p.before.length)!==p.before)positions=false;f=f.slice(0,p.offset_before)+p.after+f.slice(p.offset_before+p.before.length);}
let inv=b.after;for(const p of [...b.patches].reverse()){if(inv.slice(p.offset_before,p.offset_before+p.after.length)!==p.after)positions=false;inv=inv.slice(0,p.offset_before)+p.before+inv.slice(p.offset_before+p.after.length);}
C("complete_forward_inverse."+b.name,positions&&f===b.after&&inv===b.before&&b.patches.length===[9,7,4][i],{patches:b.patches.length,offset_convention:"sequential-current UTF-16"});
blockResults.push({name:b.name,forward:f===b.after,inverse:inv===b.before,exact_positions:positions,patches:b.patches.length});}
for(const[k,rk]of [["extra_source","extra_review"],["fourth4_source","fourth4_review"],["nine6_source","nine6_review"],["two_step_source","two_step_review"]]){const src=I[k],r=I[rk].data;C("review_binds."+k,r.reviewed_commit===src.commit&&r.source.sha256===src.sha256&&r.source.bytes===src.bytes&&r.checks_failed===0&&(r.source.git_blob_sha1||r.source.git_blob)===src.git_blob,{review_commit:I[rk].commit,source_commit:src.commit});}
const scalarPin=pin(I.scalar_source.content),expected=I.scalar_descriptor.expected;
C("accepted_scalar_exact_source",scalarPin.bytes===5425&&scalarPin.sha256==="aa062c35ee2e91b9ccb0fcfa1d361fd10aec80e1e99f8b00f45a491dcddb3239"&&scalarPin.git_blob==="1adf6d3adbbec4bbc51fe67a2080daaa9bae0c18"&&expected.source.sha256===scalarPin.sha256&&expected.source_origin_commit===I.scalar_source.commit,scalarPin);
const sn="theorem growing_adjacent_column_bounds\n",si=I.scalar_source.content.indexOf(sn),sh=I.scalar_source.content.slice(si,I.scalar_source.content.indexOf(" := by",si));
C("accepted_scalar_api_unchanged",sh===I.dependencies.data.direct_providers.find(p=>p.module===expected.module).public_endpoint_type,{header:sh});
const two=extract(I.two_step_source.content,"two_step_head34_forbidden_prefixes"),tt=two.slice(two.indexOf("\n")+1,two.indexOf(" := by")).trim(),twoFqn=I.two_step_review.data.endpoints[0];
C("shared_two_step_full_api",tt===I.two_step_review.data.full_public_types[twoFqn],{endpoint:twoFqn,type:tt});

const splitArgs=s=>{let d=0,t="",out=[];for(const c of s.trim()){if("([⟨{".includes(c))d++;if(")]⟩}".includes(c))d--;if(/\s/.test(c)&&d===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);return out.map(x=>x.replace(/\s+/g," "));};
const callStart=S.indexOf("have hbounds := growing_adjacent_column_bounds")+("have hbounds := growing_adjacent_column_bounds").length,callEnd=S.indexOf("\n    have hRlow3",callStart);
const scalarArgs=splitArgs(S.slice(callStart,callEnd));
C("same_V_R_scalar_call12",JSON.stringify(scalarArgs)===JSON.stringify(["(V.2 3)","(V.2 4)","(carry V.2 (V.1 - 4))","(V.2 2)","(R.2 3)","(R.2 4)","(haV.2.2.1 3 hVi3)","hVcut4bound","ht","hVgrow3","hVgrow4","hzsmall"]),{arguments:scalarArgs});
const shared="two_step_head34_forbidden_prefixes f L ha hPW hP0 hP1";
C("same_two_step_call6",S.includes("have hblocked := "+shared)&&S.includes("let P := iterPairs f L 2")&&S.includes("iterPairs_from_two f L 4"),{call:shared});
C("V_high_cut_and_profile_correlated",S.includes("have hVhigh3 := (folded_carry_transition V.2 V.1 3 hVi3 haV.2.2.2.1).2")&&S.includes("V.2 2 = 9 ∧ (V.2 3 + carry V.2 (V.1 - 4)) / 10 = 1")&&S.includes("hVhigh3.symm.trans hb3"));
C("same_R_fifth_cut_in_quotient_and_emission",S.includes("have hRcut : (R.2 3 + (R.2 4 + carry R.2 (R.1 - 5)) / 10) / 10 = 0")&&S.includes("nongrowth_nine_seven_profile (R.2 3) (R.2 4) (carry R.2 (R.1 - 5))")&&S.includes("(R.2 4 + carry R.2 (R.1 - 5)) % 10 at hRnongrow4"));
C("both_S_profile_arms_same_cut",S.includes("nongrowing_thirteen_upper_zero\n          (s 3) (carry s (L - 4))")&&S.includes("nongrowing_thirteen_upper_one\n          (s 3) (carry s (L - 4))")&&S.includes("(s 2 = 0 ∧ s 3 = 6) ∨ (s 2 = 4 ∧ s 3 = 16)"));
C("both_P_growth_cases_preserved",S.includes("by_cases hc0 : carry p L = 0")&&S.includes("rcases hp with ⟨h2zero, _⟩ | ⟨h2four, h3sixteen⟩")&&S.includes("¬ (16 : Nat) ≤ 11")&&S.includes("((p 2 = 10 ∧ p 3 = 2) ∨ p 2 = 12)"));
C("width5_and6_excluded_internally",S.includes("private theorem head749_fifth_seven_width")&&S.includes("have hne5 : W ≠ 5")&&S.includes("have hne6 : W ≠ 6")&&S.includes("change q 1 = q 4 at hs")&&S.includes("rw [h1, h4] at hs"));
C("actual_time_room_derived_from_existing_width_bound",S.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&S.includes("have hu : 2 * W ≤ t + 7 := hNW ▸ hupper")&&S.includes("six_ancestor_time_from_width W t hW7 hu")&&args.includes("(ht : 3 ≤ t)"));
C("same_six_step_canonical_ancestor",S.includes("canonical_exists (orbit 196 (t - 6))")&&S.includes("Nat.sub_add_cancel ht6")&&S.includes("iterPairs_representation (orbit 196 (t - 6)) p s L 6 hp (fun _ _ => rfl)")&&S.includes("let s : Nat → Nat := columnSum p L"));
C("both_actual_columns_transport",S.includes("rw [hagree 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hW5),\n    hagree 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hW5)] at hf")&&S.includes("exact hf hthird hfifth"));
C("no_finite_membership_or_new_time_premise",!/\bList\.Mem\b|\bFinset\b|\bCandidate\b/.test(types[N[0]]+types[N[1]])&&API.new_public_width_or_time_premise===false);
return{schema:"p196-nine-seven-independent-source-static-review-v1",status:checks.every(c=>c.status==="PASS")?"PASS":"FAIL",checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,checks,full_public_types:types,type_pins:fullPins,helper_reuse:reuse,block_deltas:blockResults,scalar_arguments:scalarArgs,original_actual_argument_block:args,source_imports:imports};
}
