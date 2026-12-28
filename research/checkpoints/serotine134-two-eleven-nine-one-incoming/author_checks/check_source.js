function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkAuthor(I,H){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(name,value)=>checks.push({name,pass:!!value});
 const J=k=>JSON.parse(I.bodies[k]),B=I.bodies;
 const source=B["core:sources/TwoElevenNineOneIncoming.lean.txt"],audit=B["core:sources/ImportedAudit.lean.txt"];
 const A=I.bound_api,C=J("core:API_BINDINGS.json"),P=J("core:PROVENANCE.json"),S=J("core:STATUS.json"),T=J("core:TYPE_EXTENSION.json");
 const D=declarations(source),DS=declarations(B["supplier-source"]),DP=declarations(B["parent-source"]),E=auditExamples(audit);
 const ns="P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming";
 const names=["admissible_one_five_fourteen_fourth_le_nine","actual196_one_five_fourteen_fourth_le_nine","actual196_two_eleven_nine_one_incoming","actual196_one_five_thirteen_nine_four_predecessors"];
 const eps=names.map(n=>ns+"."+n),rawBytes=[197,211,1007,4980],callers=[7,8,9,9];
 const core="995456d3ac1d0a441ca8e0506ac0d738d0c8db3c",tree="32ae1271a5fcb5c473078c0d0589524b0a3d8c80",parent="d4647d321c6a3610e86044dc4cd0eb88052b145d";
 ok("schema",I.schema==="p196-two-eleven-nine-one-complete-author-inputs-v1");
 ok("complete-reference-key-set",same(Object.keys(I.references),Object.keys(B)));
 for(const [k,r] of Object.entries(I.references))ok("whole-input-pin:"+k,same(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ok("complete-reference-count",I.whole_reference_count===Object.keys(B).length&&I.whole_reference_count===29);
 ok("complete-reference-byte-total",I.whole_reference_bytes===Object.values(I.references).reduce((a,r)=>a+r.bytes,0));
 const cm=J("core-meta"),pm=J("accepted-parent-meta");
 ok("actual-source-core",I.source_commit===core&&cm.sha===core&&cm.tree.sha===tree&&I.source_tree===tree);
 ok("actual-sole-accepted-parent",cm.parents.length===1&&cm.parents[0].sha===parent&&pm.sha===parent);
 for(const [stem,path] of [["core","research"],["base","research"]])ok(stem+"-root-link",J(stem+"-root").tree.find(x=>x.path===path)?.sha===J(stem+"-research").sha);
 for(const stem of ["core","base"])ok(stem+"-checkpoint-link",J(stem+"-research").tree.find(x=>x.path==="checkpoints")?.sha===J(stem+"-checkpoints").sha);
 const leafName=I.source_prefix.split("/").pop(),packet=J("core-packet-tree"),sourceTree=J("core-sources-tree");
 ok("new-packet-link",J("core-checkpoints").tree.find(x=>x.path===leafName)?.sha===packet.sha);
 ok("sources-tree-link",packet.tree.find(x=>x.path==="sources")?.sha===sourceTree.sha);
 ok("no-truncated-tree",["core-root","core-research","core-checkpoints","core-packet-tree","core-sources-tree","base-root","base-research","base-checkpoints"].every(k=>J(k).truncated===false));
 const normalized=t=>t.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,size:x.size}));
 for(const [k,except] of [["root","research"],["research","checkpoints"],["checkpoints",leafName]]){
  ok("outside-prefix-literal:"+k,same(normalized(J("core-"+k).tree.filter(x=>x.path!==except)),normalized(J("base-"+k).tree.filter(x=>x.path!==except))));
 }
 ok("prefix-new-at-parent",!J("base-checkpoints").tree.some(x=>x.path===leafName));
 const actual={};
 for(const x of packet.tree.filter(x=>x.type==="blob"))actual[x.path]={bytes:x.size,git_blob:x.sha};
 for(const x of sourceTree.tree)actual["sources/"+x.path]={bytes:x.size,git_blob:x.sha};
 ok("actual-seven-source-leaves",Object.keys(actual).length===7&&same(Object.keys(actual).sort(),I.core_files.slice().sort()));
 for(const path of I.core_files){const h=H(B["core:"+path]);ok("actual-core-leaf:"+path,actual[path]?.bytes===h.bytes&&actual[path]?.git_blob===h.git_blob&&actual[path]?.bytes===I.actual_core_leaves[path]?.bytes&&actual[path]?.git_blob===I.actual_core_leaves[path]?.git_blob);}
 ok("source-complete-pin",same(H(source),A.source_pin)&&A.source_pin.git_blob==="7c4309b9ff28ef082443425741dd55675605b9d5");
 ok("audit-complete-pin",same(H(audit),A.audit_pin)&&A.audit_pin.git_blob==="c77e2b35599484ef4048f56f746167c989a8a796");
 ok("source-audit-current-origin",["source_origin_commit","audit_origin_commit","source_origin","audit_origin"].every(k=>A[k]===core));
 ok("source-path-aliases",A.source.path===A.source_path&&A.source_path===I.source_prefix+"/sources/TwoElevenNineOneIncoming.lean.txt"&&A.source.commit===core);
 ok("audit-path-aliases",A.audit.path===A.audit_path&&A.audit_path===I.source_prefix+"/sources/ImportedAudit.lean.txt"&&A.audit.commit===core);
 ok("source-nested-pin",same({bytes:A.source.bytes,sha256:A.source.sha256,git_blob:A.source.git_blob},H(source)));
 ok("audit-nested-pin",same({bytes:A.audit.bytes,sha256:A.audit.sha256,git_blob:A.audit.git_blob},H(audit)));
 const boundOnly=["source_origin_commit","audit_origin_commit","source_origin","audit_origin","source","audit","binding_pending","representation","explicit_imported_types_representation"];
 const oldApi=JSON.parse(JSON.stringify(C));delete oldApi.source_origin_binding;
 const comparable=JSON.parse(JSON.stringify(A));for(const k of boundOnly)delete comparable[k];
 ok("api-only-actual-binding-extension",same(oldApi,comparable));
 ok("current-source-only-status",A.status==="SOURCE_ONLY_UNCOMPILED"&&S.status==="SOURCE_ONLY_UNCOMPILED"&&A.native_acceptance===false&&S.source_native_acceptance===false&&S.lean_compile_pending===true&&S.genuine_review_pending===true);
 ok("numeric-four-imported-types",A.explicit_imported_types===4&&A.explicit_imported_types_representation==="exact-count");
 ok("standard-full-type-representation",A.representation==="standard-endpoint-maps-trimmed"&&A.binding_pending===false);
 ok("public-endpoints-exact",same(A.endpoints,eps)&&same(Object.values(D).filter(x=>!x.private).map(x=>ns+"."+x.name),eps));
 ok("declaration-count-17",Object.keys(D).length===17);
 ok("audit-four-examples",E.length===4);
 for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok("complete-map:"+map,same(Object.keys(A[map]),eps));
 for(let i=0;i<4;i++){
  const ep=eps[i],raw=rawType(D[names[i]]),args=explicitArgs(raw);
  ok("raw-public-type:"+names[i],A.raw_public_types[ep]===raw&&A.raw_expanded_types[ep]===raw);
  ok("full-trimmed-type:"+names[i],A.full_public_types[ep]===raw.trim()&&A.full_expanded_types[ep]===raw.trim());
  ok("raw-byte-count:"+names[i],H(raw).bytes===rawBytes[i]);
  ok("audit-full-type:"+names[i],E[i].raw===raw);
  ok("explicit-caller:"+names[i],E[i].call===ep+" "+args.join(" "));
  ok("caller-count:"+names[i],args.length===callers[i]&&A.explicit_argument_counts[ep]===callers[i]&&same(A.argument_order[ep],args));
 }
 const prints=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ok("all-source-prints",same(prints(source),eps)&&same(A.source_axiom_commands,eps));
 ok("all-audit-prints",same(prints(audit),eps)&&same(A.audit_axiom_commands,eps));
 const imports=x=>[...x.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ok("two-accepted-imports-only",same(imports(source),["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"]));
 ok("audit-imports-current-module",same(imports(audit),[ns]));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok("strict-option:"+option,source.includes(option)&&audit.includes(option));
 ok("no-unavailable-tactic",!/\bby_contra\b/.test(source));
 ok("no-proof-placeholder",!/\b(sorry|admit|sorryAx|native_decide|axiom)\b/.test(source.replace(/^#print axioms .+$/gm,"")));
 ok("no-accepted-scalar-copy",!Object.prototype.hasOwnProperty.call(D,"two_eleven_growing_second_scalar"));
 const donors=["GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","canonical_clock_width_upper","actual_positive_clock","high_transition","one_five_second_scalar"];
 ok("ten-literal-helper-names",P.literal_private_helper_count===10&&same(P.literal_private_helpers.map(x=>x.name),donors));
 for(const name of donors){
  ok("literal-whole-donor:"+name,D[name].body===DS[name].body&&D[name].private);
  const h=H(D[name].body),r=P.literal_private_helpers.find(x=>x.name===name);
  ok("whole-donor-pin:"+name,r.bytes===h.bytes&&r.sha256===h.sha256&&r.git_blob===h.git_blob&&r.literal===true);
 }
 const supplier=J("supplier-acceptance"),parentResult=J("parent-acceptance");
 const modules=["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"];
 const accepted=[supplier.accepted.find(x=>x.module===modules[0]),parentResult.accepted.find(x=>x.module===modules[1])];
 ok("supplier-saved-valid-partial-result",supplier.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&supplier.checks_failed===0&&supplier.checks_passed===284);
 ok("parent-saved-valid-full-result",parentResult.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&parentResult.checks_failed===0&&parentResult.checks_passed===150&&parentResult.accepted_module_count===1&&parentResult.accepted_endpoint_count===8);
 for(let i=0;i<2;i++){
  const key=i?"parent-source":"supplier-source",h=H(B[key]),r=accepted[i];
  ok("accepted-exact-source:"+modules[i],r.status==="STANDALONE_ACCEPTED_MODULE"&&r.source_bytes===h.bytes&&r.source_sha256===h.sha256);
  ok("accepted-original-three-stages:"+modules[i],r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS"));
  ok("accepted-selected-endpoint:"+modules[i],r.endpoints.includes(i?I.parent_raw_endpoint:I.supplier_endpoint));
  ok("source-origin-correct:"+modules[i],J(i?"parent-source-meta":"supplier-source-meta").sha===(i?"e239adf758721315335a28fc16ca5633f7fb4cae":"a4f09476a9f76f606b7750b5ff665245da360efa"));
  const inventory=(i?parentResult:supplier).full_type_inventory.modules.find(x=>x.module===modules[i]),ep=i?I.parent_raw_endpoint:I.supplier_endpoint;
  const raw=rawType((i?DP:DS)[ep.split(".").pop()]);
  for(const m of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ok("accepted-consumed-type:"+i+":"+m,inventory[m][ep]===(m.startsWith("raw_")?raw:raw.trim()));
 }
 ok("source-origin-not-gate-origin",accepted[0].source_commit!==P.helper_donor.commit&&P.helper_donor.commit==="a4f09476a9f76f606b7750b5ff665245da360efa");
 ok("held-task19-object-in-parent-context",same(parentResult.complete_expected_old_objects[modules[0]],accepted[0].object));
 const pApi=J("parent-api"),parentDecl=DP.actual196_one_five_thirteen_nine_return_frontier,parentRaw=rawType(parentDecl);
 ok("parent-api-type-literal",pApi.raw_public_types[I.parent_raw_endpoint]===parentRaw);
 ok("parent-original-audit-full-type",auditExamples(B["parent-audit"]).some(x=>x.raw===parentRaw&&x.call===I.parent_raw_endpoint+" "+explicitArgs(parentRaw).join(" ")));
 ok("parent-type-3981",H(parentRaw).bytes===3981&&T.parent_raw_type===parentRaw&&T.parent_raw_bytes===3981);
 ok("current-type-4980",T.current_raw_type===rawType(D[names[3]])&&H(T.current_raw_type).bytes===4980&&T.current_raw_bytes===4980);
 ok("one-exact-parent-frame",parentRaw.split(T.before).length===2&&T.current_raw_type.split(T.after).length===2);
 ok("full-parent-forward",parentRaw.replace(T.before,T.after)===T.current_raw_type);
 ok("full-parent-inverse",T.current_raw_type.replace(T.after,T.before)===parentRaw);
 ok("exact-999-byte-extension",H(T.after).bytes-H(T.before).bytes===999&&T.inserted_bytes===999&&T.inverse_exact===true);
 ok("parent-caller-unchanged",same(explicitArgs(parentRaw),explicitArgs(T.current_raw_type)));
 const body=n=>D[n].body.slice(D[n].body.indexOf(":= by")+5);
 const physical=body(names[0]),lift=body(names[1]),select=body(names[2]),wrapper=body(names[3]),scalar=body("one_five_fourteen_third_scalar"),width=body("two_eleven_nine_one_width_eight");
 for(const text of [
  "have haCases : a = 0 ∨ a = 1 := by omega",
  "have hbCases : b = 0 ∨ b = 1 := by omega",
  "have hcCases : c = 0 ∨ c = 1 := by omega",
  "rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;>",
  "at _hback _hemit ⊢",
  "all_goals omega"
 ])ok("free-bit-scalar:"+text,scalar.includes(text));
 ok("new-third-scalar-full-premises",rawType(D.one_five_fourteen_third_scalar).includes("(_hback : b = (x+c)/10)")&&rawType(D.one_five_fourteen_third_scalar).includes("(_hemit : 14 = (x+a)%10+(4+9*a+b)%10)")&&rawType(D.one_five_fourteen_third_scalar).includes("a = 0 ∧ b = 1 ∧ x = 9 ∧ c = 1"));
 for(const text of [
  "by_cases hng : carry p L = 0",
  "DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng",
  "growing_head_small _ _ _ 1",
  "one_five_second_scalar (p 1) a b hx1 hab hbb hback1 he1",
  "one_five_fourteen_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2",
  "simp only [hp2,hl2,ha0,Nat.add_zero,Nat.reduceDiv]",
  "simp only [hp2,hl3,hc1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he3",
  "Nat.mod_lt (p 3) (by decide : 0 < 10)"
 ])ok("physical-same-port:"+text,physical.includes(text));
 ok("physical-let-bound-bits-not-substituted",!/\bsubst [abc]\b|rcases .* with rfl/.test(physical));
 ok("physical-no-post-rewrite-decide",!/rw \[[^\]]+\]\s*\n\s*decide/.test(physical));
 ok("actual-bound-same-previous-clock",lift.includes("actual_predecessor k W d hk hcanon hW")&&lift.includes("(columnSum p L) L ha hL")&&lift.includes("rw [hjoin 3 (by omega)] at hcap"));
 for(const text of ["have hcases : W = 6 ∨ W = 7 := by omega","ha.2.2.2.1 2 (by decide)","ha.2.2.2.2 3 (by decide) (by decide)","(9 : Nat) = 1","(1 : Nat)%2 = 0"])ok("width-boundary:"+text,width.includes(text));
 ok("foundation-admissible-exact-projections",B.foundation.includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 ok("foundation-clock-bound",B.foundation.includes("theorem numeric196_width_bounds (K : Nat)")&&B.foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 ok("selected-source-supplier-call-exact",select.includes("NongrowingReturnObstructions.actual196_two_eleven_nine_incoming\n      k W d hcanon hW h0 h1 h2"));
 ok("selected-fourth-equation-specialized",select.includes("have hfour := he\n  rw [h3] at hfour")&&select.includes("two_eleven_nine_one_fourth_scalar s x a b hs hx hab hbb haq hbq hfour"));
 ok("fourth-scalar-complete-equations",rawType(D.two_eleven_nine_one_fourth_scalar).includes("(_haq : a = (x+s)/10) (_hbq : 1 = (x+b)/10)")&&rawType(D.two_eleven_nine_one_fourth_scalar).includes("(_he : 1+10*(a+1) = 2*x+s+b)")&&rawType(D.two_eleven_nine_one_fourth_scalar).includes("x = 10 ∧ a = 1 ∧ s+b = 1"));
 ok("wrapped-port-actual-same-p",select.includes("have hp2 : columnSum p W 2 = 14")&&select.includes("have hp3 : columnSum p W 3 = 10")&&select.includes("(k-1) W p hcanP (by omega) hp.1 hp.2.1 hp2"));
 ok("s-zero-selected-before-b-one",select.indexOf("have hs0 : s = 0")<select.indexOf("have hb1 : b = 1"));
 ok("clock-uses-same-previous-p",select.includes("canonical_clock_width_upper (k-1) W p hcanP"));
 ok("all-selected-fields-retained",select.includes("refine ⟨hW8,by omega,hk,hstrict,p,hcanP,haP,hng,hnext,hjoin,?_,?_,?_⟩"));
 ok("selected-ports-simplified-with-named-equalities",select.includes("simpa only [hs0,hx10,Nat.mul_zero,Nat.add_zero] using hpre")&&select.includes("simpa only [hs0,ha1] using hlow")&&select.includes("simpa only [hb1] using hhigh"));
 ok("selected-width-clock-public",rawType(D[names[2]]).includes("8 ≤ W ∧ 10 ≤ k ∧ 0 < k ∧ (k-1) < k"));
 ok("selected-full-column-join-public",rawType(D[names[2]]).includes("(∀ i : Nat, i < W →\n          nextColumns (columnSum p W) W i = columnSum d W i)"));
 for(const vector of ["[1,5,9,10]","[0,0,0,0,1]","[0,0,1,1,1]"])ok("selected-port-vector:"+vector,rawType(D[names[2]]).includes(vector)&&T.after.includes(vector));
 ok("full-parent-call-exact",wrapper.includes("OneFiveThirteenNineReturnFrontier.actual196_one_five_thirteen_nine_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
 ok("copied-r-list-only-normalized",wrapper.includes("have hr := hpreR\n  simp only [List.cons.injEq,and_true] at hr"));
 ok("same-selected-r-s-one",wrapper.includes("[hs1,Nat.reduceMul,Nat.reduceAdd] using hr.2.2.1")&&wrapper.includes("[hs1,Nat.mul_zero,Nat.add_zero,Nat.reduceSub] using hr.2.2.2"));
 ok("exact-nested-clock-width-call",wrapper.includes("actual196_two_eleven_nine_one_incoming\n      (((k-1)-1)-1) (W-1) r hcanR (by omega) hr.1 hr.2.1 hr2 hr3"));
 const obtained=wrapper.match(/obtain ⟨([\s\S]+?)⟩ :=\n    OneFiveThirteenNineReturnFrontier/),returned=wrapper.match(/exact ⟨([\s\S]+)⟩\s*$/);
 const oldFields=obtained?obtained[1].split(",").map(x=>x.trim()):[],allFields=returned?returned[1].split(",").map(x=>x.trim()):[];
 ok("all-37-parent-proof-fields-literal",oldFields.length===37&&same(allFields.slice(0,oldFields.length),oldFields));
 ok("new-13-fourth-predecessor-fields",same(allFields.slice(37),["hW8","hclockR","hkR","hstepT","t","hcanT","haT","hngT","hnextT","hjoinT","hpreT","hlowT","hhighT"]));
 ok("old-wrapped-disjunction-preserved",T.current_raw_type.includes("(s = 0 ∧ 0 = 1")&&allFields.includes("hcases")&&allFields.includes("hs1"));
 ok("same-fourth-canonical-clock",T.after.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) t (W-1)"));
 ok("same-fourth-join-to-r",T.after.includes("nextColumns (columnSum t (W-1)) (W-1) i = columnSum r (W-1) i"));
 ok("source-operations-zero",Object.values(P.operations).every(x=>x===0)&&S.old_proof_suites_replayed===0&&S.new_scalar_census_runs===0);
 ok("residual-open-custody-explicit",S.remaining_mathematical_port.includes("[1,5,9,10]")&&S.current_cohorts_changed===false&&S.p196_resolved===false&&S.parent_object_custody.includes("Pending"));
 return {schema:"p196-two-eleven-nine-one-author-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_API_PASS_NATIVE_PENDING":"AUTHOR_SOURCE_API_FAIL",source_commit:I.source_commit,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,scalar_census_runs:0,native_runs:0,old_suite_replays:0};
}
