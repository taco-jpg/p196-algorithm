function checkOneBranchSource(I,H){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,pass:!!ok,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const F=I.files,S=F["candidate/source"].content,A=F["candidate/audit"].content,P=F["parent/source"].content,DONOR=F["literal_donor/source"].content;
 function raw(s,n){const at=s.indexOf("theorem "+n);if(at<0)throw Error("Missing theorem "+n);const start=at+("theorem "+n).length;return s.slice(start,s.indexOf(":=",start));}
 function declarations(s){const ms=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index)).trimEnd()+"\n"]));}
 function bound(r){const b=r.binding,m=I.metadata.commits[b.commit],parts=b.path.split("/");return m?.sha===b.commit&&m.tree.sha===b.parents[0]?.tree&&parts.length===b.parents.length&&b.parents.every((p,i)=>{const t=I.metadata.trees[p.tree];return t?.sha===p.tree&&!t.truncated&&p.entry.path===parts[i]&&t.tree.some(x=>eq(x,p.entry))&&(i+1===parts.length||p.entry.type==="tree"&&p.entry.sha===b.parents[i+1].tree);})&&eq(b.entry,b.parents.at(-1).entry)&&b.entry.type==="blob"&&b.entry.mode==="100644";}
 for(const[k,r]of Object.entries(F)){
  ck("whole_pin:"+k,eq(H(r.content),r.pin),"Complete UTF8 body and both hashes.");
  ck("actual_leaf:"+k,r.pin.git_blob===r.binding.entry.sha&&r.pin.bytes===r.binding.entry.size,"Exact Git blob leaf.");
  ck("actual_path:"+k,bound(r),"Complete actual commit/tree/path binding.");
 }
 const mod="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenOneBranchIncoming",names=["actual196_nine_sixteen_twelve_incoming_profile","actual196_two_fourteen_fourteen_one_branch_incoming"],args=["k W h d hcanon hW hh h0 h1 h2 h3","k W d hcanon hW h0 h1 h2 h3"];
 const types=names.map(n=>raw(S,n)),ex=A.split(/^example/m).slice(1),D=declarations(S),B=declarations(DONOR);
 ck("source_pair_actual",I.source_core.sha==="f100ac6622ff2ee881373b786c066f445e8b94f7"&&eq(I.source_core.parents.map(x=>x.sha),["937537c5e50246aebd093bc6722143b62afeb39d"]),"Actual source pair descends from genuine width final.");
 ck("pair_only_two_additions",I.source_delta.length===2&&I.source_delta.every(x=>x.status==="added"&&x.path.startsWith("research/checkpoints/serotine126-two-fourteen-fourteen-one-branch-incoming/sources/")),"No runtime or unrelated path.");
 ck("source_pin_fixed",H(S).bytes===43576&&H(S).git_blob==="e17cb3527bff6e268b3a1a6e5c960d2394daa221","Frozen complete implementation.");
 ck("audit_pin_fixed",H(A).bytes===6873&&H(A).git_blob==="00fac1b11c07f25de56dddae635f1777fb4540a0","Frozen complete imported audit.");
 ck("exact_imports",eq(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchWidth"]),"Only exact accepted utilities and pending parent.");
 ck("exact_options",eq(S.split("\n").filter(x=>x.startsWith("set_option ")),P.split("\n").filter(x=>x.startsWith("set_option "))),"Existing parent options preserved.");
 ck("two_public_endpoints",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names),"No hidden public endpoint.");
 ck("thirty_two_private_declarations",(S.match(/^private (?:def|theorem) /gm)||[]).length===32,"Thirteen inherited utilities plus nineteen new focused declarations.");
 ck("no_holes_axioms_or_execution",!/\bsorry\b|\badmit\b|^axiom |\bnative_decide\b|\bunsafe\b/m.test(S+A),"No proof hole or native shortcut.");
 ck("std_tactics",!/\bby_contra\b/.test(S),"No unsupported by_contra shorthand.");
 ck("closed_namespace",S.includes("namespace "+mod+"\n")&&S.includes("\nend "+mod+"\n"),"Exact module scope.");
 ck("two_source_axiom_commands",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>mod+"."+n)),"Exact selected source commands.");
 ck("two_audit_axiom_commands",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>mod+"."+n)),"Exact selected audit commands.");
 ck("two_complete_audits",ex.length===2,"One expanded example per endpoint.");
 for(let i=0;i<2;i++){
  ck("raw_type:"+i,types[i]===I.public_types[i],"Recorded complete raw type.");
  ck("literal_audit_type:"+i,ex[i].slice(0,ex[i].indexOf(":="))===types[i],"No trimmed or abbreviated replacement.");
  ck("type_size:"+i,H(types[i]).bytes===[1704,4376][i],"Fixed raw type size.");
  ck("all_callers:"+i,ex[i].includes("exact "+mod+"."+names[i]+" "+args[i]+"\n"),"Exact explicit application order.");
  ck("caller_count:"+i,args[i].split(" ").length===[11,9][i],"Full eleven/nine inputs.");
 }
 for(const n of I.literal_helpers)ck("literal_utility:"+n,D[n]===B[n],"Whole private declaration reused; external separator whitespace excluded.");
 const parentType=raw(P,"actual196_two_fourteen_fourteen_zero_branch_width");
 ck("parent_raw_type",I.full_parent_type===parentType&&H(parentType).bytes===2712,"Complete current genuine parent contract.");
 ck("single_type_insertion",types[1].split(I.complete_type_insertion).length===2&&types[1].replace(I.complete_type_insertion,"")===parentType,"Exact whole inverse.");
 ck("insertion_size",H(I.complete_type_insertion).bytes===1664,"Only the v1 SAME incoming conclusion is inserted.");
 ck("same_r_call",S.includes("(k-3) (W-2) h r hcanR (by omega) hh"),"The original r witness supplies the new theorem.");
 ck("same_k_minus_four_row",types[1].includes("Canonical (orbit 196 (k-4)) a L"),"One actual earlier row, not an unrelated coefficient witness.");
 ck("retained_v0_width_clock",types[1].includes("(v = 0 → h = 1 ∧ 12 ≤ W ∧ 18 ≤ k)"),"Previous guarded conclusion unchanged.");
 ck("generic_width_guard",types[0].includes("(hW : 9 ≤ W)")&&types[0].includes("11 ≤ k")&&types[0].includes("8 ≤ L"),"Explicit target/predecessor lower bounds.");
 ck("all_column_join",types[0].includes("(∀ i : Nat, i < W →")&&types[0].includes("nextColumns (columnSum a L) L i = columnSum d W i"),"Every current column is joined on the same row.");
 ck("both_width_modes",types[0].includes("L = W")&&types[0].includes("L+1 = W"),"Both width modes retained.");
 ck("ng_exact_four_columns",types[0].includes("[4,18,5,13+4*h]"),"Nongrowing fourth correlation retained.");
 ck("ng_complete_cuts",types[0].includes("[0,0,1,0,1]")&&types[0].includes("[0,1,0,1,h]"),"Five low/reflected cuts.");
 ck("g_diagonal_columns",types[0].includes("[18,7+9*b,5+9*b,1+9*z-h]"),"The two mixed bits are removed by actual-history arguments.");
 ck("g_complete_cuts",types[0].includes("[0,1,b,b,z-h]")&&types[0].includes("[1,b,b,z,t]"),"All growing cuts, including the fourth wrap.");
 ck("subtraction_guard",types[0].includes("h ≤ z"),"Natural subtraction is guarded.");
 ck("h_one_corner",types[0].includes("(h = 1 → b = 0 ∧ z = 1 ∧ t = 1)"),"Saturated fourth corner retained.");
 ck("width_eight_alias",types[0].includes("(L = 8 → h = 0)"),"The equal low/reflected fourth indices exclude h1 at L8.");
 ck("first_mixed_actual_chain",D.actual_eighteen_small_fourth_diagonal.includes("actual_nine_three_seventeen_impossible")&&D.actual_nine_three_seventeen_impossible.includes("actual_four_eleven_eighteen_impossible"),"The first mixed corner uses actual canonical predecessors.");
 ck("second_mixed_actual_chain",D.actual_eighteen_small_fourth_diagonal.includes("actual_nine_eight_two_bounded_impossible")&&D.actual_nine_eight_two_bounded_impossible.includes("actual_four_fourteen_zero_bounded_impossible")&&D.actual_four_fourteen_zero_bounded_impossible.includes("actual_two_seven_zero_bounded_impossible")&&D.actual_two_seven_zero_bounded_impossible.includes("actual_one_three_ten_small_fourth_impossible"),"The full second mixed corner chain remains.");
 ck("same_actual_diagonal_call",D.actual196_nine_sixteen_twelve_incoming_profile.includes("(k-1) L b c a hcan (by omega) hb hc hp0 hp1 hp2 hp3bound"),"The diagonal theorem consumes the retained canonical incoming row.");
 ck("actual_positive_clock_calls",(S.match(/actual_positive_clock k W d hc hW/g)||[]).length===6,"Every private actual exclusion obtains a positive clock from its supplied canonical row.");
 ck("same_width_links",(S.match(/simpa only \[nextWidth,if_pos hng\] using hwidth/g)||[]).length===6,"Each nongrowing actual link preserves width.");
 ck("accepted_head_one_api",D.image_one_three_ten_small_fourth_impossible.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"),"Existing accepted public obstruction is applied directly.");
 ck("actual_not_local_occurrence",!/\bEntry\b|\bFirst228\b|\bQPrefix\b/.test(S),"No new occurrence or physical-realization assumption.");
 const PR=JSON.parse(F["parent/genuine"].content);
 ck("parent_genuine_current_source",PR.reviewed_commit==="350810ae8168c39ff1549f21cbf7623bf56536de"&&PR.status==="SOURCE_API_PASS_NATIVE_PENDING","Current parent source review is bound, not promoted to native.");
 ck("parent_native_pending",PR.native_acceptance===false&&I.pending_direct_dependencies.length===1,"Pending import remains explicit.");
 ck("qualified_prefix_report",I.prefix_report_metadata.commit==="2f22d5916f527b6d9619423dab5c6198d7265fbf"&&I.prefix_report_complete_body_read===false,"Corrected metadata lineage without a new full large-report read.");
 for(const x of I.foundation_interfaces)ck("foundation_interface:"+x.name,F["external/foundation"].content.includes(x.text)&&eq(H(x.text),x.pin),"Complete accepted source contains the exact public interface.");
 ck("prefix_public_interface",F["external/prefix_source"].content.includes(I.prefix_interface.text)&&eq(H(I.prefix_interface.text),I.prefix_interface.pin),"Complete accepted source contains the exact called interface.");
 ck("root_reservation",I.ownership.reservation_comment_id===8112003308&&I.ownership.current_comment_pages.reduce((n,p)=>n+p.count,0)===357,"Bounded current coordination reads recorded.");
 ck("narrow_absence_qualification",I.ownership.scope.includes("not a global"),"No exhaustive absence or theorem-equivalence claim.");
 ck("four_even_nonapplicability",F["ownership/four_even_source"].content.includes("(h2 : columnSum d W 2 = 5+5*b+2*c)"),"The inspected nearby interface does not supply third18 at second11.");
 ck("scope_not_changed",I.native_scope_changed===false&&I.source_status==="UNCOMPILED_SOURCE_ONLY_GENUINE_REVIEW_PENDING","No native target or acceptance added.");
 ck("authorship_disclosed",I.authorship.source_author==="R126"&&I.authorship.direction_owner==="Root95","Current authorship and prior review participation distinguished.");
 ck("restricted_operations_zero",Object.values(I.operations).every(x=>x===0),"No scalar census, accepted replay, Lean, original, binary or ref action.");
 return {schema:"p196-v1-author-static-source-api-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:H(S),audit:H(A),raw_types:types,raw_type_pins:types.map(H),arguments:args,full_endpoint_count:2,independent_review:false,native_acceptance:false,qualification:"Author static text/type/custody checks and separately documented symbolic argument; no Lean elaboration or native acceptance.",operations:I.operations};
}