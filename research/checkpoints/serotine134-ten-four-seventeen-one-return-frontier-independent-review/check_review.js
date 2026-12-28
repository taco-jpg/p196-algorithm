function checkTenFourSeventeenOneReview(I,B,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),J=k=>JSON.parse(B[k]),M=k=>JSON.parse(I.custody[k].body);
 const declarations=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??s.indexOf("\nend ",m.index);if(end<0)end=s.length;return{name:m[3],private:!!m[1],full:s.slice(m.index,end).replace(/\n\/--[\s\S]*?-\x2f\s*$/,"").trimEnd()+"\n"};});};
 const S=B.source,A=B.audit,P=J("api"),ds=declarations(S),D=Object.fromEntries(ds.map(d=>[d.name,d.full])),has=(n,...p)=>p.every(x=>D[n]?.includes(x)),count=(s,p)=>s.split(p).length-1;
 for(const[k,r]of Object.entries(I.references))ok("whole ordinary reference "+k,pin(H(B[k]),r));
 for(const[k,r]of Object.entries(I.custody))ok("complete saved Git metadata "+k,pin(H(r.body),r.pin));
 const cm=M("core_meta"),fm=M("final_meta");
 ok("actual source core",cm.sha===I.reviewed_commit&&cm.tree.sha==="9db15316d2c1793ba793a4020f2fe59fb41d0db7");
 ok("actual core sole parent",eq(cm.parents.map(x=>x.sha),["a81c2031210b0e9d4c37b6f81a189bfe072d9862"]));
 ok("actual author receipt sole child",fm.sha===I.author_final&&eq(fm.parents.map(x=>x.sha),[I.reviewed_commit])&&fm.tree.sha==="6fcab263e275650545d05845c4027ad4794ce6fe");
 ok("eleven actual source additions",M("core_delta").files.length===11&&M("core_delta").files.every(x=>x.status==="added"));
 ok("one actual receipt addition",M("final_delta").files.length===1&&M("final_delta").files[0].status==="added"&&M("final_delta").files[0].filename.endsWith("/PUBLICATION_READBACK.json"));
 const leaves=[...M("directory").filter(x=>x.type==="file"),...M("sources_directory")];
 for(const[k,r]of Object.entries(I.references).filter(([k])=>!k.startsWith("donor")&&!["foundation","prefix_obstruction"].includes(k))){const leaf=leaves.find(x=>x.path===r.path);ok("actual current leaf "+k,!!leaf&&leaf.sha===r.git_blob&&leaf.size===r.bytes);}
 ok("actual original source pin",pin(H(S),I.source_origin)&&I.source_origin.commit===I.reviewed_commit&&I.source_origin.path.endsWith("/sources/TenFourSeventeenOneReturnFrontier.lean.txt"));
 ok("actual original audit pin",pin(H(A),I.audit_origin)&&I.audit_origin.commit===I.reviewed_commit&&I.audit_origin.path.endsWith("/sources/ImportedAudit.lean.txt"));
 const receipt=J("receipt"),st=J("status"),dep=J("dependencies"),ai=J("author_inputs");
 ok("author receipt core binding",receipt.source_core.sha===I.reviewed_commit&&receipt.source_core.tree.sha===cm.tree.sha&&receipt.exact_core_additions===11);
 ok("author eleven complete source versions",receipt.whole_readbacks.length===11&&receipt.whole_readbacks.every(x=>x.whole_read&&leaves.some(l=>l.path===x.path&&l.sha===x.git_blob&&l.size===x.bytes)));
 ok("author74 separately attributed",receipt.returned_reproducer.passed===74&&receipt.returned_reproducer.failed===0&&J("author_checks").passed===74&&J("author_checks").failed===0);
 ok("author arithmetic not replayed",receipt.bounded_scalar_checks===5&&receipt.profile_point_checks===12&&receipt.bounded_scalar_checks_rerun_in_readback===false&&I.qualification.author_arithmetic_executed===false);
 const names=["actual196_one_five_eleven_seventeen_incoming","actual196_ten_four_seventeen_one_four_step_frontier"],fqs=names.map(n=>I.module+"."+n),args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 ok("all thirty-two declarations",ds.length===32&&ds.filter(x=>x.private).length===30&&eq(ds.filter(x=>!x.private).map(x=>x.name),names));
 const examples=[...A.matchAll(/^example([\s\S]*?):=\s*by\s*\n\s*exact ([^\n]+)/gm)];
 ok("numeric two complete imported types",examples.length===2&&P.explicit_imported_types===2&&eq(P.endpoints,fqs));
 function argumentsOf(s){let p=0,out=[];while(p<s.length){while(p<s.length&&/\s/.test(s[p]))p++;if(s[p]!=="(")break;const st=++p;let depth=1;for(;p<s.length&&depth;p++){if(s[p]==="(")depth++;if(s[p]===")")depth--;}if(depth)throw Error("binder");const b=s.slice(st,p-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}return out;}
 const rawTypes=[];
 for(let i=0;i<2;i++){const n=names[i],fq=fqs[i],m=new RegExp("^theorem "+n+"\\b","m").exec(S),p=m.index+m[0].length,r=S.slice(p,S.indexOf(":=",p));rawTypes.push(r);
  ok(n+" raw length",H(r).bytes===[1144,3319][i]);
  ok(n+" trimmed length",H(r.trim()).bytes===[1138,3313][i]);
  ok(n+" complete literal source audit type",r===examples[i][1]);
  for(const[k,v]of[["raw_public_types",r],["raw_expanded_types",r],["full_public_types",r.trim()],["full_expanded_types",r.trim()]])ok(n+" "+k,P[k][fq]===v);
  ok(n+" raw type pin",pin(H(r),P.raw_public_type_pins[fq]));
  ok(n+" exact nine callers",eq(argumentsOf(r),args)&&eq(P.argument_order[fq],args)&&P.explicit_argument_counts[fq]===9);
  ok(n+" complete audit application",examples[i][2]===fq+" "+args.join(" "));
 }
 for(const k of["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])ok("exact complete map "+k,eq(Object.keys(P[k]),fqs));
 for(const[k,s]of[["source",S],["audit",A]])ok("all axiom-print diagnostics "+k,eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),fqs));
 ok("exact module namespace",S.includes("namespace "+I.module+"\n")&&S.includes("\nend "+I.module+"\n"));
 ok("only Foundation and Prefix imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),I.direct_imports)&&eq(P.imports,I.direct_imports)&&eq(I.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ok("audit imports exact candidate",eq([...A.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[I.module]));
 for(const o of["set_option autoImplicit false","set_option Elab.async false"])ok("strict option "+o,S.includes(o)&&A.includes(o));
 ok("no admission or evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide|norm_num|implemented_by|partial_fixpoint)\b/.test(S.replace(/\/-[\s\S]*?-\x2f/g,"")));
 ok("full embedded author source and audit",ai.source===S&&ai.audit===A&&eq(ai.api,P)&&eq(ai.dependencies,dep));
 ok("twenty-one literal private donors",I.helper_bindings.length===21&&dep.literal_count===21&&dep.literal_private_declarations.length===21&&ai.inherited.length===21);
 for(const h of I.helper_bindings){const d=declarations(B[h.source_key]).find(d=>d.name===h.name),a=dep.literal_private_declarations.find(x=>x.name===h.name),saved=ai.inherited.find(x=>x.name===h.name);
  ok("complete literal declaration "+h.name,d?.full===D[h.name]&&pin(H(D[h.name]),h.pin));
  ok("exact whole donor origin "+h.name,eq(h.origin,a.origin)&&pin(H(B[h.source_key]),h.origin)&&I.references[h.source_key].commit===h.origin.commit&&I.references[h.source_key].path===h.origin.path);
  ok("author full declaration framing "+h.name,pin(H(D[h.name]+"\n"),a.declaration_pin)&&saved.declaration===D[h.name]+"\n"&&eq(saved.origin,a.origin));
 }
 for(const t of["Task36","Task37"]){const g=J("donor_review:"+t),p=H(B["donor:"+t]),a=ai.donors.find(x=>x.origin.commit===I.references["donor:"+t].commit);
  ok("whole-source genuine donor "+t,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.source.git_blob===p.git_blob&&g.source.sha256===p.sha256);
  ok("whole embedded donor text "+t,a.source===B["donor:"+t]&&pin(H(a.source),a.origin));
 }
 ok("nineteen Task36 plus two Task37 donors",I.helper_bindings.filter(x=>x.source_key==="donor:Task36").length===19&&I.helper_bindings.filter(x=>x.source_key==="donor:Task37").length===2);
 ok("all nine new private declarations",eq(ds.filter(d=>d.private&&!I.helper_bindings.some(h=>h.name===d.name)).map(d=>d.name),I.new_private_declarations)&&I.new_private_declarations.length===9);
 ok("current Task37 genuine overrides stale documentary status",I.qualification.donor_Task37_status_override.historical===dep.task37_status&&eq(I.qualification.donor_Task37_status_override.current_review,I.references["donor_review:Task37"])&&I.qualification.donor_Task37_status_override.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("no pending direct Lean import",eq(dep.lean_imports,I.direct_imports)&&eq(dep.minimal_native_closure,{new_modules:1,new_endpoints:2,accepted_imports:2}));
 ok("literal helper reuse no new credit",dep.new_mathematical_credit_for_literal_declarations===false&&I.qualification.whole_donor_suites_executed===false);
 ok("accepted admissible includes reflection and central parity",B.foundation.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 ok("accepted actual clock width theorem",B.foundation.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 ok("accepted canonical width identity",B.foundation.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L"));
 ok("accepted nongrowth outer lower bound",B.prefix_obstruction.includes("theorem no_overflow_outer_ge_two (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hc : carry q L = 0) : 2 ≤ nextColumns q L 0"));
 ok("canonical same-column uniqueness",has("same_canonical_columns","value_injective d e L hd.2.1 he.2.1","heq i hi","heq (L - 1 - i) hm"));
 ok("actual predecessor starts previous orbit",has("actual_predecessor","Canonical (orbit 196 (k-1)) a L","canonical_exists (orbit 196 k)","DecimalDigits.orbit_positive","NormalizationBridge.canonical_admissible"));
 ok("actual predecessor complete representation and width join",has("actual_predecessor","representation_next","decimalLength_of_canonical","same_canonical_columns","∀ i : Nat, i < W","exact (hcols i hi).symm.trans heq.symm"));
 ok("positive clock comes from accepted width",has("actual_positive_clock","canonical_clock_width_upper")&&has("canonical_clock_width_upper","2*W ≤ k+7","numeric196_width_bounds","decimalLength_of_canonical"));
 ok("NG cell contains both carry transitions and emission",has("NgCell","a = (x + lo) / 10","hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b")&&has("ng_cell","folded_carry_transition","next_column_no_overflow"));
 ok("first growing alternative eliminated",has("ten_four_seventeen_forces_nongrowing","p 0 = 9","carry p 1 = 0","carry p (L-1) = 1","growing_ten_four_second_scalar","(14+a)%10 ≤ 5","Nat.mod_lt (p 2+1)"));
 ok("second growing alternative eliminated",has("five_two_forces_nongrowing","growing_head_small _ _ _ 5","4 ≤ (14+carry p (L-1))%10","rw [h1,hp0,hl1] at he1"));
 ok("third growing alternative eliminated",has("two_eleven_small_third_forces_nongrowing","hT : T ≤ 7","two_eleven_growing_second_scalar","8 ≤ (18+b)%10","rw [h2,hp1,hl2] at he2"));
 for(const[n,pre,post]of[
 ["ng_one_zero_eight","NgCell x 1 0 8 a b","x = 3 ∧ a = 0 ∧ b = 1"],
 ["ng_zero_one_ten","NgCell x 0 1 10 a b","x = 15 ∧ a = 1 ∧ b = 0"],
 ["ng_zero_one_three","NgCell x 0 1 3 a b","x = 11 ∧ a = 1 ∧ b = 1"],
 ["ng_one_one_fifteen","NgCell x 1 1 15 a b","x = 17 ∧ a = 1 ∧ b = 0"]]){
  ok("new scalar full premise and conclusion "+n,has(n,pre,post,"rcases h with ⟨_hx,ha,hb,hl,hh,he⟩"));
  ok("new scalar keeps every binary branch "+n,has(n,"a = 0 ∨ a = 1","b = 0 ∨ b = 1","rcases ha01 with rfl | rfl","rcases hb01 with rfl | rfl"));
 }
 const profiles=[
 ["incoming_ten_four_seventeen_one_profile","ten_four_seventeen_forces_nongrowing","[5,2,8,10]","[0,0,0,0,1]","[0,0,0,1,1]",[[0,0,0,10],[1,0,0,4],[2,0,0,17],[3,0,1,1]]],
 ["incoming_five_two_eight_ten_profile","five_two_forces_nongrowing","[2,11,3,15]","[0,0,1,0,1]","[0,1,0,1,0]",[[0,0,0,5],[1,0,1,2],[2,1,0,8],[3,0,1,10]]],
 ["incoming_two_eleven_three_fifteen_profile","two_eleven_small_third_forces_nongrowing","[1,5,11,17]","[0,0,0,1,1]","[0,0,1,1,0]",[[0,0,0,2],[1,0,0,11],[2,0,1,3],[3,1,1,15]]]];
 for(const[n,g,c,l,h,ports]of profiles){
  ok("full NG profile "+n,has(n,"Admissible L p","4 ≤ L",g,c,l,h,"carry p (L-4)","refine ⟨hng,?_,?_,?_⟩"));
  ok("exact four NG cell calls "+n,count(D[n],"(ng_cell p L ")===4);
  for(const port of ports)ok(n+" connected cell "+port[0],has(n,"(ng_cell p L "+port.join(" ")+" ha (by omega) hng"));
 }
 ok("terminal scalar full bounds and high quotient",has("one_five_eleven_seventeen_fourth_scalar","(hx : x ≤ 18)","(hb : b ≤ 1) (hc : c ≤ 1) (ht : t ≤ 1)","c = (x+t)/10","17 = (x+b)%10+(7+9*b+c)%10"));
 ok("terminal scalar retains all three binary splits",has("one_five_eleven_seventeen_fourth_scalar","rcases hb01 with rfl | rfl","rcases hc01 with rfl | rfl","rcases ht01 with rfl | rfl","b = 0 ∧ c = 1 ∧ x = 9 ∧ t = 1"));
 const width="one_five_eleven_seventeen_source_width_eight";
 ok("four excluded source widths complete",has(width,"L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7","rcases hcases with h4 | h5 | h6 | h7"));
 for(const i of[0,1,2])ok("width reflection exact index "+i,has(width,"ha.2.2.2.1 "+i,"L-1-"+i+" = 3"));
 ok("odd central source coefficient excluded",has(width,"ha.2.2.2.2 3","change p 3 % 2 = 0","rw [h3] at hcentral"));
 ok("width proof uses full admissibility, no parity assumption added",has(width,"(ha : Admissible L p)","(h1 : p 1 = 4+9*a)","(h2 : p 2 = 7) (h3 : p 3 = 9)","8 ≤ L")&&!D[width].includes("(ha : a ≤ 1)"));
 const first=names[0],second=names[1],fr=rawTypes[0],sr=rawTypes[1];
 ok("actual outer1 forces growth",has(first,"actual_predecessor k W d hk hcanon hW","no_overflow_outer_ge_two","carry (columnSum p L) L = 1"));
 ok("growing width transport exact",has(first,"L+1 = W","[nextWidth,if_neg hng]","L = W-1","subst L"));
 ok("four retained reflected carry ports",has(first,"let a := carry q ((W-1)-1)","let b := carry q ((W-1)-2)","let c := carry q ((W-1)-3)","let t := carry q ((W-1)-4)")&&count(D[first],":= carry_bounded q ")===4);
 ok("successive low carries stay coupled",has(first,"carry q 2 = a","carry q 3 = b","carry q 3 = 0 := hl3.trans hb0","carry q 4 = 0","rw [hp1,hl1]","rw [hp2,hl2]"));
 ok("same third and fourth high transition indices",has(first,"b = (q 2+c)/10","c = (q 3+t)/10","rw [ho2,hp1,hl2] at he2","rw [ho3,hp2,hl3] at he3"));
 ok("complete boundary x9 t1 retained",has(first,"obtain ⟨hb0,hc1,hp3,ht1⟩ := one_five_eleven_seventeen_fourth_scalar","(q 3) b c t hx3 hbb hcb htb hback3 he3","rw [hg,hb0,hc1,ht1]"));
 ok("source width8 derives original width9",has(first,"one_five_eleven_seventeen_source_width_eight q (W-1) a ha hL","have hW9 : 9 ≤ W := by omega"));
 ok("original canonical nextwidth full join retained",has(first,"p,a,hab,hcanP,ha,hg,hnext,hjoin"));
 for(const p of["a ≤ 1 ∧","[10,4+9*a,7,9]","[0,1,a,0,0]","[1,a,0,1,1]"])ok("terminal exact retained field "+p,fr.includes(p)&&sr.includes(p));
 ok("both a values unselected",!fr.includes("a = 0")&&!fr.includes("a = 1")&&!sr.includes("a = 0")&&!sr.includes("a = 1"));
 ok("three actual previous-orbit selections",count(D[second],":=\n    actual_predecessor ")===3);
 ok("three nongrowing width identities",has(second,"[nextWidth,if_pos hngP]","[nextWidth,if_pos hngQ]","[nextWidth,if_pos hngR]","subst L","subst J","subst M"));
 ok("positive clock renewed on each same row",has(second,"actual_positive_clock k W d hcanon hW","actual_positive_clock (k-1) W p hcanP hW","actual_positive_clock ((k-1)-1) W q hcanQ hW"));
 ok("terminal incoming applied to SAME retained r",has(second,"actual196_one_five_eleven_seventeen_incoming (((k-1)-1)-1) W r hcanR hW\n      hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"));
 for(const row of I.history_rows){
  const v=row.row,t=v.toUpperCase(),lit=x=>"["+x.join(",")+"]";
  ok("actual clock width "+v,sr.includes("Canonical (orbit 196 "+row.clock+") "+v+" "+row.width));
  ok("complete target join "+v,sr.includes("= columnSum "+row.target+" W i"));
  ok("prefix and both carry vectors "+v,sr.includes(lit(row.columns))&&sr.includes(lit(row.low))&&sr.includes(lit(row.high)));
  ok("complete same-row output retained "+v,has(second,"hcan"+t+",ha"+t+","+(v==="s"?"hg":"hng")+t+",hnext"+t+",hjoin"+t+",hpre"+t+",hlow"+t+",hhigh"+t));
 }
 ok("four all-column joins",count(sr,"(∀ i : Nat, i < W →")===4);
 ok("four strict adjacent clocks",["(k-1) < k","((k-1)-1) < (k-1)","(((k-1)-1)-1) < ((k-1)-1)","((((k-1)-1)-1)-1) < (((k-1)-1)-1)"].every(p=>sr.includes(p)));
 ok("literal nested Nat clocks retained",!sr.includes("k-4")&&!sr.includes("k-3")&&!sr.includes("k-2"));
 ok("only final width decremented",eq(I.history_rows.map(x=>x.width),["W","W","W","(W-1)"])&&eq(I.history_rows.map(x=>x.growth),[0,0,0,1]));
 ok("source-only declared status",st.native_acceptance===false&&P.native_acceptance===false&&receipt.native_acceptance===false&&st.status==="COMPLETE_LEAN_SOURCE_UNCOMPILED");
 ok("no P196 promotion",st.original196_status==="UNDECIDED"&&receipt.original196_status==="UNDECIDED"&&I.native_acceptance===false);
 ok("no forbidden operations",Object.values(I.operations).every(v=>v===0));
 ok("paused checkpoint never counted genuine",I.qualification.prior_progress_is_not_genuine_review===true&&I.qualification.progress_checkpoint==="68c84936230f9aed45a51cf8d5d0e82975c2a4ca");
 return{schema:"p196-independent-ten-four-seventeen-one-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass),full_type_count:2,explicit_imported_types:2,raw_type_bytes:[1144,3319],argument_counts:[9,9],declarations:32,literal_helper_count:21,native_acceptance:false};
}
