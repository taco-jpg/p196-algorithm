function reviewZeroBranchWidth(I,H){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,pass:!!ok,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const F=I.files,S=F["candidate/sources/TwoFourteenFourteenZeroBranchWidth.lean.txt"].content,A=F["candidate/audits/ImportedAudit.lean.txt"].content,P=F["parent/source"].content,M=JSON.parse(F["candidate/MANIFEST.json"].content),PR=JSON.parse(F["parent/report"].content);
 const mod="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchWidth",names=["actual196_nine_sixteen_three_fifteen_width_nine_impossible","actual196_two_fourteen_fourteen_zero_branch_width"],args=["k W d hc hW h0 h1 h2 h3","k W d hcanon hW h0 h1 h2 h3"];
 function raw(s,n){const tok="theorem "+n,at=s.indexOf(tok);if(at<0)throw Error("Missing "+n);return s.slice(at+tok.length,s.indexOf(":=",at));}
 function declarations(s){const m=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[3],s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf("\nend ",x.index)).trimEnd()+"\n"]));}
 const D=declarations(S),B=declarations(P),types=names.map(n=>raw(S,n));
 function bound(r){const b=r.binding,m=I.metadata.commits[b.commit];if(!m||m.sha!==b.commit||m.tree.sha!==b.parents[0]?.tree||b.path.split("/").length!==b.parents.length)return false;return b.parents.every((p,i)=>{const t=I.metadata.trees[p.tree];return t?.sha===p.tree&&!t.truncated&&p.entry.path===b.path.split("/")[i]&&t.tree.some(x=>eq(x,p.entry))&&(i+1===b.parents.length||p.entry.type==="tree"&&p.entry.sha===b.parents[i+1].tree);})&&eq(b.entry,b.parents.at(-1).entry)&&b.entry.mode==="100644"&&b.entry.type==="blob";}
 for(const[k,r]of Object.entries(F)){
   ck("whole_text:"+k,eq(H(r.content),r.pin),"Complete UTF8 body matches all three pins.");
   ck("actual_leaf:"+k,r.pin.git_blob===r.binding.entry.sha&&r.pin.bytes===r.binding.entry.size,"Exact actual Git leaf.");
   ck("actual_path:"+k,bound(r),"Complete returned commit and tree chain.");
 }
 ck("source_identity",H(S).git_blob==="4058c11efb86fd30c42be377eae1a8d6b0e40e82"&&H(S).bytes===23628,"Frozen current source.");
 ck("audit_identity",H(A).git_blob==="e26f14bbf96c80a6103e868ad8030bd8f26b3447"&&H(A).bytes===3737,"Frozen complete audit.");
 ck("source_parent",I.source_core.sha==="d1e1cc59df559617488600b8315437cf9fbdf7b1"&&eq(I.source_core.parents.map(x=>x.sha),["5db8dec742488c894f26e0a6fa96ada325fa1488"]),"Actual sole parent is the v0 author final.");
 ck("final_parent",I.author_final.sha==="4b54b886021c8ce416582b280e8f8ee8f5aae218"&&eq(I.author_final.parents.map(x=>x.sha),[I.source_core.sha]),"Actual documentary final.");
 const prefix="research/checkpoints/actual196-two-fourteen-fourteen-zero-branch-width/";
 ck("exact_source_delta",eq(I.source_delta.map(x=>x.path.slice(prefix.length)).sort(),["CONTINUITY.json","MANIFEST.json","MATHEMATICS.md","audits/ImportedAudit.lean.txt","sources/TwoFourteenFourteenZeroBranchWidth.lean.txt"].sort())&&I.source_delta.every(x=>x.status==="added"&&x.path.startsWith(prefix)),"Exactly five research-only additions.");
 ck("exact_final_delta",I.final_delta.length===1&&I.final_delta[0].status==="added"&&I.final_delta[0].path===prefix+"PUBLICATION_READBACK.json","Receipt-only final.");
 ck("exact_imports",eq(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection"]),"No new accepted supplier or hidden import.");
 ck("namespace",S.includes("namespace "+mod+"\n")&&S.endsWith("end "+mod+"\n"),"Complete namespace.");
 ck("public_endpoints",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names),"Exactly two public endpoints.");
 ck("declaration_count",Object.keys(D).length===26,"Twenty-four private declarations plus two public declarations.");
 ck("two_full_audits",(A.match(/^example$/gm)||[]).length===2&&(A.match(/^#print axioms /gm)||[]).length===2,"Two expanded imported types and axiom commands.");
 const ex=A.split(/^example$/m).slice(1);
 for(let i=0;i<2;i++){
   ck("literal_audit_type:"+i,types[i]===ex[i].slice(0,ex[i].indexOf(":=")),"Entire untrimmed type equality.");
   ck("raw_type_size:"+i,H(types[i]).bytes===[221,2712][i],"Complete raw type length.");
   ck("explicit_callers:"+i,A.includes("exact "+mod+"."+names[i]+"\n    "+args[i])&&args[i].split(" ").length===9,"Exact nine-caller order.");
   ck("axiom_target:"+i,A.includes("#print axioms "+mod+"."+names[i]),"Exact qualified command.");
   ck("manifest_type:"+i,M.endpoints[i].raw_type===types[i]&&eq(M.endpoints[i].raw_type_pin,H(types[i])),"Author manifest matches the returned full source.");
 }
 const parentType=raw(P,"actual196_two_fourteen_fourteen_zero_branch_fourth_selection"),insertion=" ∧ 12 ≤ W ∧ 18 ≤ k";
 ck("whole_parent_inverse",types[1].split(insertion).length===2&&types[1].replace(insertion,"")===parentType,"Single exact26-byte insertion inside existing v=0 implication.");
 ck("whole_parent_size",H(parentType).bytes===2686&&H(insertion).bytes===26,"All2,686 parent bytes preserved.");
 ck("conditional_not_unconditional",types[1].includes("(v = 0 → h = 1 ∧ 12 ≤ W ∧ 18 ≤ k)")&&types[1].includes("16 ≤ k ∧ 11 ≤ W"),"Stronger width/clock only under v=0.");
 const shared=Object.keys(D).filter(n=>B[n]===D[n]);
 ck("seventeen_literal_declarations",shared.length===17,"Thirteen utilities and four scalar/emission lemmas are literal prior-source reuse.");
 for(const n of shared)ck("literal_reuse:"+n,B[n]===D[n],"Entire declaration excluding external blank separators.");
 const spec=[
 {new:"incoming_nine_sixteen_three_fifteen",old:"incoming_nine_sixteen_three_six",frames:[["nextColumns p L 3 = 15","nextColumns p L 3 = 6"],["p 3 = 7","p 3 = 3"],["ng_zero_zero _ 15 _ _","ng_zero_zero _ 6 _ _"],["ng_cell p L 3 0 0 15","ng_cell p L 3 0 0 6"]]},
 {new:"incoming_four_eighteen_one_seven",old:"incoming_four_eighteen_one_three",frames:[["nextColumns p L 3 = 7","nextColumns p L 3 = 3"],["p 3 = 13","p 3 = 11"],["ng_cell p L 3 0 1 7","ng_cell p L 3 0 1 3"]]},
 {new:"incoming_two_nine_zero_thirteen",old:"incoming_two_nine_zero_eleven",frames:[["nextColumns p L 3 = 13","nextColumns p L 3 = 11"],["p 3 = 6","p 3 = 5"],["ng_cell p L 3 1 0 13","ng_cell p L 3 1 0 11"]]}
 ];
 for(const x of spec){let body=D[x.new].replace(x.new,x.old);for(const[a,b]of x.frames)body=body.replaceAll(a,b);ck("whole_specialization_inverse:"+x.new,body===B[x.old],"Only named fourth-coefficient specializations; every remaining proof token matches the prior reviewed declaration.");}
 const g=D.incoming_one_four_ten_six_width;
 ck("final_mode_bound",g.includes("carry p L = 1 ∧ L ≠ 8")&&g.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"),"Accepted nongrowth exclusion; local conclusion is width8 exclusion, not global impossibility.");
 ck("exact_second_quotient",g.includes("change a = (p 1+b)/10 at hback1")&&g.includes("one_four_second_scalar")&&g.includes("have hl2 : carry p 2 = a"),"Actual low carry and reflected quotient constrain second source.");
 ck("exact_third_quotient",g.includes("change b = (p 2+c)/10 at hback2")&&g.includes("one_four_third_scalar"),"Third source7+9b is justified by the complete same-row equations.");
 ck("exact_fourth_emission",g.includes("nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10")&&g.includes("rw [h3,hp2] at he3"),"Fourth6 is applied to the actual growing emission.");
 ck("b1_from_emission",g.includes("have hb1 : b = 1 := by")&&g.includes("by_cases hb0 : b = 0")&&g.includes("rw [hb0] at he3"),"b0 yields delayed term7 or8 and cannot emit6.");
 ck("c0_from_emission",g.includes("have hc0 : c = 0 := by\n    rw [hb1] at he3\n    omega"),"b1 gives delayed6+c, forcing c0 and first remainder0.");
 ck("low_third_one",g.includes("have hl3 : carry p 3 = 1 := by")&&g.includes("rw [hp2,hl2,hb1]"),"Source third16 produces actual low3=1.");
 ck("source_fourth_nine",g.includes("have _hx3 := ha.2.2.1 3")&&g.includes("have hp3 : p 3 = 9 := by\n    rw [hl3,hc0] at he3"),"Bounded source fourth and zero remainder give9, without excluding a valid wrap.");
 ck("low_fourth_one",g.includes("have hl4 : carry p 4 = 1 := by\n    change (p 3+carry p 3)/10 = 1\n    rw [hp3,hl3]"),"Actual carry recurrence gives low4=1.");
 ck("reflected_fourth_zero",g.includes("change c = (p 3+carry p (L-4))/10 at hback3")&&g.includes("rw [hc0,hp3] at hback3")&&g.includes("have hh4 : carry p (L-4) = 0 := by omega"),"The same reflected recurrence gives high4=0.");
 ck("same_index_collision",g.includes("intro hL8")&&g.includes("have hi : L-4 = 4 := by omega")&&g.includes("rw [hi,hl4] at hh4"),"Width8 aliases the exact same carry position.");
 const wrappers=["actual_one_four_ten_six_width_nine_impossible","actual_two_nine_zero_thirteen_width_nine_impossible","actual_four_eighteen_one_seven_width_nine_impossible",names[0]];
 for(const n of wrappers){
   ck("actual_width9_guard:"+n,D[n].includes("(hc : Canonical (orbit 196 k) d W) (hW : W = 9)"),"Exact actual canonical width9 premise.");
   ck("actual_positive_clock:"+n,D[n].includes("k W d (actual_positive_clock k W d hc (by omega)) hc (by omega)"),"Fresh positive clock from the same actual row and width9.");
   ck("actual_four_joins:"+n,[0,1,2,3].every(i=>D[n].includes("((hjoin "+i+" (by omega)).trans h"+i+")")),"Every coefficient comes through the same all-column map.");
 }
 ck("growing_width8_forced",D[wrappers[0]].includes("have hLW : L+1 = W := by")&&D[wrappers[0]].includes("exact hnot8 (by omega)"),"A width9 target and growing mode force predecessor width8.");
 for(const n of wrappers.slice(1))ck("nongrowing_width_preserved:"+n,D[n].includes("have hLW : L = W := by")&&D[n].includes("(k-1) L p hcan\n    (by omega) hp0 hp1 hp2 hp3"),"All three earlier rows retain width9 and their own actual clocks.");
 const final=D[names[1]],inTuple=final.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].replace(/\s/g,"").split(","),outTuple=final.match(/^  exact ⟨([\s\S]*?)⟩\n$/m)[1].replace(/\s/g,"").split(",");
 ck("same_parent_application",final.includes("TwoFourteenFourteenZeroBranchFourthSelection.actual196_two_fourteen_fourteen_zero_branch_fourth_selection\n      "+args[1]),"Direct application of the pending parent on the original row.");
 ck("same_complete_reconstruction",eq(inTuple.map(x=>x==="hselect"?"hstrong":x),outTuple),"All inherited witnesses and predicates retained in order.");
 ck("same_oldest_corner",final.includes("have hh1 := hselect hv0")&&final.includes("(k-3) (W-2) r hcanR hR9"),"The selected oldest r is the one whose width9 is contradicted.");
 ck("width12_from_parent11",final.includes("have hR9 : W-2 = 9 := by omega")&&final.includes("by_cases h12 : 12 ≤ W"),"ParentW11 leaves onlyW11 ifW12fails.");
 ck("clock18_from_same_p",final.includes("canonical_clock_width_upper (k-1) W p hcanP"),"Use retained p at k−1 and widthW, giving2W≤k+6 andk≥18.");
 ck("prior_genuine_current_source",PR.reviewed_commit==="eddb3b8dfcc7004a0b9c8c253ab1491905cf2479"&&PR.source.git_blob===H(P).git_blob&&PR.status==="SOURCE_API_PASS_NATIVE_PENDING"&&PR.checks_passed===157&&PR.checks_failed===0,"Prior157+32 review attributed without replay.");
 ck("prior_genuine_final",I.prior_review.report==="17741db3bee93b7c9dde6509b60c65cf0b3bc6ce"&&I.prior_review.final==="3e198b2a50f1aff49c16264963ddf8bbb0b02607"&&eq(I.metadata.commits[I.prior_review.final].parents.map(x=>x.sha),[I.prior_review.report]),"Actual prior report/receipt metadata.");
 for(const f of I.foundation_interfaces)ck("accepted_foundation_signature:"+f.name,F["external/foundation"].content.includes(f.text)&&eq(H(f.text),f.pin),"Exact accepted public interface retained.");
 ck("accepted_prefix_signature",F["external/prefix_source"].content.includes(I.prefix_interface.text),"Accepted no-overflow head bound directly applied.");
 const dep=JSON.parse(F["parent/dependencies"].content).direct_imports.find(x=>x.module.endsWith(".PrefixObstruction"));
 ck("qualified_prefix_custody",dep.binding.current_full_report_body_read===false&&dep.binding.accepted_report.commit==="2f22d5916f527b6d9619423dab5c6198d7265fbf","Inherited corrected report metadata and saved projection, without new whole-report or object read.");
 ck("author_eight_attributed",M.checks_passed===8&&M.checks_failed===0&&M.checks.length===8,"Eight author checks are documentary attribution; no unavailable author runner is claimed.");
 ck("future_only",M.selected_in_current_native_scope===false&&M.native_acceptance===false,"No current eight-source or receiver expansion.");
 for(const[n,v]of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]])ck("strict_option:"+n,S.includes("set_option "+n+" "+v),"Current source options are preserved.");
 ck("no_holes_or_unsupported_override",!/\b(sorry|admit|axiom|unsafe|partial|extern|implemented_by|native_decide|by_contra)\b/.test(S),"No holes, overrides or withdrawn tactic.");
 ck("audit_exact_import",A.startsWith("import "+mod+"\n"),"Only candidate module imported by audit.");
 ck("operations_zero",Object.values(I.operations).every(x=>x===0),"No Lean/native/scalar/original/opaque/ref action.");
 return {schema:"p196-width-nine-independent-static-review-v1",status:checks.every(x=>x.pass)?"SOURCE_API_STATIC_PASS_NATIVE_PENDING":"SOURCE_API_STATIC_FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_pin:H(S),audit_pin:H(A),public_types:types,raw_type_pins:types.map(H),argument_order:args,literal_reuse_count:shared.length,author_checks_attributed:8,author_runner_executed:false,prior_review:I.prior_review,operations:I.operations,qualification:"Complete source/API/custody checks and separately recorded manual mathematical review. No elaboration, kernel replay or native acceptance."};
}
