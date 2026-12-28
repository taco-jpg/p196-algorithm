function task30CustodyAndApi(I,B,H,ok) {
 const canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const J=k=>JSON.parse(B[k]),M=k=>JSON.parse(I.custody[k].body),source=B.source,audit=B.audit,A=J("api"),D=J("dependencies"),AI=J("author_inputs");
 const declarations=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??s.indexOf("\nend ",m.index);if(end<0)end=s.length;return{name:m[3],kind:m[2],private:!!m[1],body:s.slice(m.index,end).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()};});};
 const raw=(s,n)=>{const m=new RegExp("^theorem "+n+"\\b","m").exec(s),p=m.index+m[0].length;return s.slice(p,s.indexOf(":=",p));};
 const args=s=>{let p=0,out=[];while(p<s.length){while(p<s.length&&/\s/.test(s[p]))p++;if(s[p]!=="(")break;const st=++p;let d=1;for(;p<s.length&&d;p++){if(s[p]==="(")d++;if(s[p]===")")d--;}if(d)throw Error("binder");const b=s.slice(st,p-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}return out;};
 for(const[k,r]of Object.entries(I.references))ok("complete-ordinary-reference:"+k,pin(H(B[k]),r));
 for(const[k,r]of Object.entries(I.custody))ok("saved-actual-metadata:"+k,pin(H(r.body),r.pin));
 const core=M("core_meta"),author=M("author_meta"),fin=M("final_meta");
 ok("actual-source-core",core.sha===I.reviewed_commit&&core.tree.sha==="44c518bafbafa2343144ad19dd7f213399fac6e3");
 ok("actual-core-parent",eq(core.parents.map(x=>x.sha),["0f65b0f3c84637abe79d7454979acbba015065f6"]));
 ok("actual-author-parent",author.sha===I.author_commit&&eq(author.parents.map(x=>x.sha),[core.sha]));
 ok("actual-final-parent",fin.sha===I.author_final&&eq(fin.parents.map(x=>x.sha),[author.sha]));
 ok("exact-five-core-additions",M("core_delta").files.length===5&&M("core_delta").files.every(x=>x.status==="added"));
 const ad=M("author_delta").files;
 ok("eleven-author-additions-one-status-update",ad.length===12&&ad.filter(x=>x.status==="added").length===11&&ad.filter(x=>x.status==="modified").length===1&&ad.find(x=>x.status==="modified").filename.endsWith("/SOURCE_STATUS.json"));
 ok("receipt-only-final",M("final_delta").files.length===1&&M("final_delta").files[0].status==="added"&&M("final_delta").files[0].filename.endsWith("/PUBLICATION_READBACK.json"));
 const tree=M("source_tree"),dir=M("directory"),last=M("final_sources");
 ok("same-actual-source-subtree",M("core_directory").find(x=>x.name==="sources")?.sha===tree.sha&&dir.find(x=>x.name==="sources")?.sha===tree.sha&&tree.truncated===false&&tree.tree.length===2);
 for(const k of ["source","audit"]){const r=I[k+"_origin"],name=r.path.split("/").at(-1),leaf=tree.tree.find(x=>x.path===name),lf=last.find(x=>x.name===name);ok("actual-whole-pair:"+k,pin(H(B[k]),r)&&r.commit===core.sha&&leaf?.sha===r.git_blob&&leaf.size===r.bytes&&leaf.mode==="100644"&&lf?.sha===r.git_blob&&lf.size===r.bytes);}
 const binding=J("current_binding"),receipt=J("publication_receipt");
 ok("literal-core-binding",eq(binding.source_core,core)&&pin(binding.source,H(source))&&pin(binding.audit,H(audit))&&binding.source_only===true&&binding.native_acceptance===false);
 ok("literal-author-receipt",eq(receipt.source_core,core)&&eq(receipt.author_documents,author)&&receipt.final_seal_contract.parent===author.sha&&receipt.final_seal_contract.expected_other_changes===0);
 ok("sixteen-author-files-plus-receipt",receipt.complete_current_files.length===16&&dir.filter(x=>x.type==="file").length+last.length===17&&receipt.whole_text_readbacks.length===17);
 for(const r of receipt.complete_current_files){const ref=Object.entries(I.references).find(([k,v])=>k!=="core_status"&&v.path.endsWith("/"+r.path)),leaf=r.path.startsWith("sources/")?last.find(x=>x.name===r.path.slice(8)):dir.find(x=>x.name===r.path);ok("actual-author-file:"+r.path,!!ref&&pin(ref[1],r)&&leaf?.sha===r.git_blob&&leaf.size===r.bytes);}
 const old=J("core_status"),current=J("source_status"),inverse={...current};delete inverse.source_core;delete inverse.source_core_tree;inverse.author_checks="PENDING";
 ok("only-status-author-fields",eq(inverse,old)&&current.source_core===core.sha&&current.source_core_tree===core.tree.sha&&current.author_checks.passed===98&&current.author_checks.failed===0);
 ok("exact-author-input-pair",AI.source===source&&AI.audit===audit&&AI.api_file===B.api&&AI.extension_file===B.type_extension);
 for(const k of ["utility_source","obstruction_source","second_scalar_source","parent_source","parent_audit","parent_api"])ok("embedded-whole-interface:"+k,AI[k]===B[k]);
 ok("whole-accepted-interface-texts",AI.foundation_source===B.foundation&&AI.prefix_source===B.prefix_obstruction);
 ok("author-evidence-separated",J("author_checks").checks_passed===98&&J("author_checks").checks_failed===0&&receipt.returned_reproduction.report.checks_passed===98&&I.operations.author_checker_executions===0&&I.operations.retained_scalar_census_executions===0);
 const ds=declarations(source),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 ok("exact-source-namespace",source.includes("namespace "+I.module+"\n")&&source.includes("\nend "+I.module+"\n"));
 ok("strict-source-options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
 ok("strict-audit-options",audit.includes("set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
 ok("31-whole-declarations",ds.length===31&&ds.filter(x=>x.private).length===27&&ds.filter(x=>!x.private).length===4);
 ok("three-exact-direct-imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),D.direct_imports.map(x=>x.module))&&D.direct_imports.length===3);
 ok("exact-imported-audit-module",eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 ok("no-proof-shortcut",!/\b(sorry|admit|unsafe|partial|native_decide)\b|^\s*(axiom|opaque|#eval|#reduce|run_cmd)\b/m.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 const eps=Object.keys(A.raw_public_types),ex=[...audit.matchAll(/^example\b/gm)],names=["admissible_one_six_thirteen_fourth_ge_seven","actual196_one_six_thirteen_fourth_ge_seven","actual196_ten_thirteen_eight_one_or_ten_impossible","actual196_one_five_twelve_nine_high_second_selection"];
 ok("four-public-endpoints",eq(eps,names.map(n=>I.module+"."+n))&&eq(ds.filter(d=>!d.private).map(d=>d.name),names));
 ok("numeric-four-imported-types",A.full_type_count===4&&A.full_endpoint_count===4&&A.explicit_imported_types===4&&ex.length===4);
 for(let i=0;i<eps.length;i++){const ep=eps[i],rt=raw(source,names[i]),st=ex[i].index+ex[i][0].length,ra=audit.slice(st,audit.indexOf(":=",st)),order=args(rt);
  for(const[k,v]of [["raw_public_types",rt],["raw_expanded_types",ra],["full_public_types",rt.trim()],["full_expanded_types",ra.trim()]])ok("complete-type-map:"+i+":"+k,A[k][ep]===v);
  ok("raw-source-audit-identity:"+i,rt===ra&&H(rt).bytes===[197,211,244,1225][i]);
  ok("explicit-caller-order:"+i,eq(order,A.argument_order[ep])&&order.length===A.explicit_argument_counts[ep]&&order.length===[7,8,11,9][i]&&audit.replace(/\s+/g," ").includes("exact "+ep+" "+order.join(" ")));
 }
 for(const [name,s]of [["source",source],["audit",audit]])ok("four-axiom-requests:"+name,eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),eps));
 ok("18-literal-private-donors",I.helper_bindings.length===18&&D.literal_donors.reduce((n,d)=>n+d.names.length,0)===18);
 for(const h of I.helper_bindings){const d=by[h.name],old=declarations(B[h.origin]).find(x=>x.name===h.name);ok("literal-private-helper:"+h.name,d.private&&old.private&&d.body===old.body&&pin(H(d.body),h.pin)&&h.imported===false&&h.new_mathematical_credit===false);}
 for(const [rkey,skey,count]of [["utility_review","utility_source",123],["obstruction_review","obstruction_source",102],["parent_review","parent_source",59]]){const r=J(rkey);ok("actual-genuine-scope:"+rkey,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_passed===count&&r.checks_failed===0&&r.source.commit===I.references[skey].commit&&pin(r.source,H(B[skey]))&&r.native_acceptance===false);}
 const parentName="actual196_one_five_twelve_nine_incoming",parent=raw(B.parent_source,parentName),pn="P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming."+parentName,parentApi=J("parent_api"),parentReview=J("parent_review"),ext=J("type_extension"),out=raw(source,names[3]),frame=ext.frames[0];
 ok("whole-parent-source-audit-type",H(parent).bytes===1203&&parentApi.raw_public_types[pn]===parent&&parentReview.raw_public_types[pn]===parent&&parentReview.raw_expanded_types[pn]===parent&&B.parent_audit.includes(parent));
 ok("parent-genuine-both-original-origins",pin(parentReview.source,H(B.parent_source))&&pin(parentReview.audit,H(B.parent_audit))&&parentReview.reviewed_commit===I.references.parent_source.commit&&parentReview.checks_passed===59);
 ok("single-parent-guard-forward",ext.frames.length===1&&parent===ext.parent_raw_type&&out===ext.new_raw_type&&parent.split(frame.before).length===2&&parent.replace(frame.before,frame.after)===out);
 ok("single-parent-guard-inverse",out.split(frame.after).length===2&&out.replace(frame.after,frame.before)===parent&&H(out).bytes-H(parent).bytes===22&&ext.insertion_bytes===22);
 ok("no-new-selector-assumptions",eq(args(out),args(parent))&&out.slice(0,out.indexOf("8 ≤ W"))===parent.slice(0,parent.indexOf("8 ≤ W")));
 ok("historical-pending-current-genuine-distinction",D.direct_imports[2].genuine_review==="PENDING"&&I.source_review_overrides.parent.commit===I.references.parent_review.commit&&I.source_review_overrides.parent.checks_passed===59);
 ok("limited-root-consultation-disclosed",D.limited_prior_scalar_consultation.from==="/root"&&eq(I.qualification.root_scalar_consultation,D.limited_prior_scalar_consultation));
 ok("remaining-branches-preserved",eq(J("research_obligations").remaining_actual_branches,["a=1,b=1 with c=0 or1","a=0 with both b and c bits"]));
 ok("source-only-operation-boundary",current.status==="SOURCE_ONLY_UNCOMPILED"&&current.native_acceptance===false&&I.scope.native_acceptance===false&&Object.values(I.operations).every(v=>v===0));
}

function task30ProofBindings(I,B,H,ok) {
 const flat=s=>s.replace(/\s+/g," ").trim(),ms=[...B.source.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)],by={};
 ms.forEach((m,i)=>{let end=ms[i+1]?.index??B.source.indexOf("\nend ",m.index);if(end<0)end=B.source.length;by[m[3]]=flat(B.source.slice(m.index,end));});const block=n=>by[n];
 ok("full-NgCell-equations",block("NgCell").includes("a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b"));
 ok("same-reflected-port-transport",block("ng_cell").includes("L-1-i = L-(i+1)")&&block("ng_cell").includes("folded_carry_transition p L i hfit ha.2.2.2.1")&&block("ng_cell").includes("next_column_no_overflow p L i hfit ha.2.2.2.1 hng"));
 ok("delayed-growing-emission",block("growing_emission").includes("(p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10")&&block("growing_emission").includes("folded_delay_update p L (i-1)"));
 ok("exact-actual-predecessor-clock",block("actual_predecessor").includes("Canonical (orbit 196 (k-1)) a L")&&block("actual_predecessor").includes("Admissible L (columnSum a L) ∧ 4 ≤ L"));
 ok("full-actual-width-and-join",block("actual_predecessor").includes("nextWidth (columnSum a L) L = W")&&block("actual_predecessor").includes("∀ i : Nat, i < W → nextColumns (columnSum a L) L i = columnSum d W i"));
 ok("canonical-uniqueness-transport",block("same_canonical_columns").includes("value_injective")&&block("actual_predecessor").includes("decimalLength_of_canonical")&&block("actual_predecessor").includes("(hcols i hi).symm.trans heq.symm"));
 ok("positive-clock-from-same-width",block("canonical_clock_width_upper").includes("2*W ≤ k+7")&&block("canonical_clock_width_upper").includes("numeric196_width_bounds k")&&block("actual_positive_clock").includes("canonical_clock_width_upper k W d hc"));
 const scalars=[
 ["ng_zero_one_eight","NgCell x 0 1 8 a b","x = 14 ∧ a = 1 ∧ b = 0"],
 ["ng_one_zero_fourteen","NgCell x 1 0 14 a b","x = 6 ∧ a = 0 ∧ b = 1"],
 ["ng_one_zero_one_or_ten","NgCell x 1 0 (1+9*c) a b","x = 4*c ∧ a = 0 ∧ b = c"],
 ["ng_zero_one_zero_or_four","NgCell x 0 1 (4*c) a b","x = 10+2*c ∧ a = 1 ∧ b = 0"],
 ["ng_one_zero_ten_or_twelve","NgCell x 1 0 (10+2*c) a b","x = 4+c ∧ a = 0 ∧ b = 1"]
 ];
 for(const[n,hyp,con]of scalars){const s=block(n);ok("whole-scalar-hypotheses:"+n,s.includes(hyp)&&s.includes(con)&&s.includes("rcases h with ⟨hx,ha,hb,hl,hh,he⟩"));ok("explicit-low-quotient:"+n,s.includes("subst x")&&s.includes("simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hl"));}
 for(const n of scalars.slice(2).map(x=>x[0]))ok("both-correlated-c-cases:"+n,block(n).includes("(hc : c ≤ 1)")&&block(n).includes("c = 0 ∨ c = 1")&&block(n).includes("rcases hcases with rfl | rfl"));
 const sc=block("one_six_thirteen_third_scalar");
 ok("third-scalar-all-bounds",sc.includes("(_hx : x ≤ 18)")&&sc.includes("(_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)"));
 ok("third-scalar-quotient-and-emission",sc.includes("(_hback : b = (x+c)/10)")&&sc.includes("(_hemit : 13 = (x+a)%10+(5+9*a+b)%10)")&&sc.includes("x = 8+9*b"));
 const lower=block("admissible_one_six_thirteen_fourth_ge_seven");
 ok("lower-bound-forces-growth",lower.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng")&&lower.includes("have hg : carry p L = 1")&&lower.includes("carry_bounded p L ha.2.2.1 L"));
 ok("lower-bound-same-growing-head",lower.includes("growing_head_small _ _ _ 1 (by decide) (by decide) (growing_head p L 1 ha hg h0)"));
 ok("lower-bound-three-reflected-carries",lower.includes("let a := carry p (L-1)")&&lower.includes("let b := carry p (L-2)")&&lower.includes("let c := carry p (L-3)"));
 ok("lower-bound-same-second-cell",lower.includes("one_six_second_scalar (p 1) a b hx1 hab hbb hback1 he1")&&lower.includes("have hl2 : carry p 2 = a"));
 ok("lower-bound-same-third-cell",lower.includes("one_six_thirteen_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2")&&lower.includes("have hl3 : carry p 3 = b"));
 ok("lower-bound-full-fourth-emission",lower.includes("nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10")&&lower.includes("rw [hp2,hl3] at he3"));
 ok("inclusive-reflected-seven",lower.includes("have hright : 7 ≤ (8+9*b+c)%10 := by omega")&&lower.includes("7 ≤ nextColumns p L 3")&&lower.endsWith("omega"));
 const lift=block("actual196_one_six_thirteen_fourth_ge_seven");
 ok("actual-lower-positive-predecessor",lift.includes("actual_predecessor k W d (actual_positive_clock k W d hcanon hW) hcanon hW"));
 ok("actual-lower-same-four-column-map",lift.includes("admissible_one_six_thirteen_fourth_ge_seven (columnSum p L) L ha hL")&&[0,1,2].every(i=>lift.includes("((hjoin "+i+" (by omega)).trans h"+i+")"))&&lift.includes("rw [hjoin 3 (by omega)] at hbound"));
 const profiles=[
 {n:"incoming_ten_thirteen_eight_one_or_ten_profile",columns:"[5,6,14,4*c]",lo:"[0,0,0,1,0]",hi:"[0,0,1,0,c]",growth:"growing_ten_thirteen_impossible p L ha _hL hg h0 h1",cells:["ng_cell p L 0 0 0 10","ng_cell p L 1 0 0 13","ng_cell p L 2 0 1 8","ng_cell p L 3 1 0 (1+9*c)"],fourth:"ng_one_zero_one_or_ten",ports:"1 0 (1+9*c)"},
 {n:"incoming_five_six_fourteen_zero_or_four_profile",columns:"[2,13,6,10+2*c]",lo:"[0,0,1,0,1]",hi:"[0,1,0,1,0]",growth:"growing_five_six_high_third_impossible p L ha _hL hg h0 h1 (by omega)",cells:["ng_cell p L 0 0 0 5","ng_cell p L 1 0 1 6","ng_cell p L 2 1 0 14","ng_cell p L 3 0 1 (4*c)"],fourth:"ng_zero_one_zero_or_four",ports:"0 1 (4*c)"},
 {n:"incoming_two_thirteen_six_ten_or_twelve_profile",columns:"[1,6,13,4+c]",lo:"[0,0,0,1,0]",hi:"[0,0,1,0,1]",growth:"growing_two_thirteen_impossible p L ha _hL hg h0 h1",cells:["ng_cell p L 0 0 0 2","ng_cell p L 1 0 0 13","ng_cell p L 2 0 1 6","ng_cell p L 3 1 0 (10+2*c)"],fourth:"ng_one_zero_ten_or_twelve",ports:"1 0 (10+2*c)"}
 ];
 for(const p of profiles){const s=block(p.n);ok("exhaustive-growth-rejection:"+p.n,s.includes("by_contra hnot")&&s.includes("carry_bounded p L ha.2.2.1 L")&&s.includes("have hg : carry p L = 1")&&s.includes(p.growth));ok("complete-prefix-and-carries:"+p.n,s.includes(p.columns)&&s.includes(p.lo)&&s.includes(p.hi)&&s.includes("(hc : c ≤ 1)")&&s.includes("(_hL : 4 ≤ L)"));for(const cell of p.cells)ok("same-cell:"+cell,s.includes(cell));ok("fourth-exact-port-normalization:"+p.n,s.includes("change NgCell (p 3) "+p.ports+" (carry p 4) (carry p (L-4)) at hcell3")&&s.includes(p.fourth+" (p 3) c (carry p 4) (carry p (L-4)) hc hcell3"));}
 const g10=block("growing_ten_thirteen_impossible"),g56=block("growing_five_six_high_third_impossible"),g2=block("growing_two_thirteen_impossible");
 ok("ten-thirteen-growth-modulo-contradiction",g10.includes("have hp0 : p 0 = 9")&&g10.includes("have hl1 : carry p 1 = 0")&&g10.includes("have hh1 : carry p (L-1) = 1")&&g10.includes("Nat.mod_lt (p 1)"));
 ok("five-six-growth-third-at-most-eleven",g56.includes("(h2 : 12 ≤ nextColumns p L 2)")&&g56.includes("five_six_second_scalar (p 1) a b hx1 hab hbb hback he1")&&g56.includes("(1+9*a+b)%10 ≤ 2"));
 ok("two-thirteen-growth-second-at-most-eleven",g2.includes("growing_head_small _ _ _ 2")&&g2.includes("(11+carry p (L-1))%10 ≤ 2")&&g2.includes("Nat.mod_lt (p 1+1)"));
 const chain=block("actual196_ten_thirteen_eight_one_or_ten_impossible"),stages=[["P","p","L","k","d","hk"],["Q","q","M","(k-1)","p","hkP"],["R","r","N","((k-1)-1)","q","hkQ"]];
 for(let i=0;i<stages.length;i++){const [tag,row,width,clock,prev,pos]=stages[i];ok("same-actual-predecessor:"+tag,chain.includes("actual_predecessor "+clock+" W "+prev+" "+pos+" "+(i===0?"hcanon":"hcan"+stages[i-1][0])+" hW"));ok("same-actual-profile:"+tag,chain.includes(profiles[i].n+" (columnSum "+row+" "+width+") "+width+" c ha"+tag+" h"+width+" hc"));ok("same-full-join:"+tag,[0,1,2,3].every(n=>chain.includes("(hjoin"+tag+" "+n+" (by omega))")));ok("same-nongrowing-width:"+tag,chain.includes("have h"+width+"W : "+width+" = W")&&chain.includes("simpa only [nextWidth,if_pos hng"+tag+"] using hnext"+tag)&&chain.includes("subst "+width));}
 ok("positive-clock-for-p",chain.includes("actual_positive_clock (k-1) W p hcanP hW"));
 ok("positive-clock-for-q",chain.includes("actual_positive_clock ((k-1)-1) W q hcanQ hW"));
 ok("terminal-same-third-clock-bound",chain.includes("actual196_one_six_thirteen_fourth_ge_seven (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1"));
 ok("terminal-correlated-fourths-four-or-five",chain.includes("have hlast : columnSum r W 3 = 4+c := hr.2.2.2")&&chain.includes("(hc : c ≤ 1)")&&chain.endsWith("omega"));
 const sel=block("actual196_one_five_twelve_nine_high_second_selection");
 ok("single-complete-parent-call",sel.split("OneFiveTwelveNineIncoming.actual196_one_five_twelve_nine_incoming").length===2&&sel.includes("OneFiveTwelveNineIncoming.actual196_one_five_twelve_nine_incoming k W d hcanon hW h0 h1 h2 h3"));
 ok("same-complete-parent-witness-returned",sel.includes("refine ⟨hW8,hk,hstrict,p,a,b,c,t,ha,hb,hc,ht, hcanP,hadmP,hgP,hnextP,hjoinP,hpreP,hlowP,hhighP,?_⟩"));
 ok("guard-only-a-one-b-zero",sel.includes("intro ha1 by_contra hbnot have hb0 : b = 0 := by omega"));
 ok("guard-same-p-clock-and-width",sel.includes("actual196_ten_thirteen_eight_one_or_ten_impossible (k-1) (W-1) c p hcanP (by omega) hc hp.1"));
 ok("guard-exact-prefix-specialization",sel.includes("[ha1,Nat.mul_one,Nat.reduceAdd] using hp.2.1")&&sel.includes("[hb0,Nat.mul_zero,Nat.add_zero] using hp.2.2.1")&&sel.endsWith("hp.2.2.2"));
}

function checkTenThirteenEightReview(I,B,H) {
 const checks=[],ok=(id,v)=>checks.push({id,pass:!!v});
 task30CustodyAndApi(I,B,H,ok);task30ProofBindings(I,B,H,ok);
 return{schema:"p196-independent-source-api-checks-v1",reviewed_commit:I.reviewed_commit,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Whole mathematical/source/API inspection with exact-byte, donor, interface and actual-history bindings. The saved author scalar census was not executed; no Lean/native/original action."};
}
