"use strict";
const {H}=require("./hash_runtime.cjs");
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function run(I){
 const checks=[];const check=(id,ok)=>checks.push({id,pass:!!ok});
 const refs=new Map(I.refs.map(r=>[r.id,r]));
 const get=id=>{if(!refs.has(id))throw Error("Missing complete reference: "+id);return refs.get(id).text;};
 const obj=id=>JSON.parse(get(id));
 check("input/schema",I.schema==="p196-complete-source-author-input-v1");
 check("input/21-whole-references",I.refs.length===21&&refs.size===21);
 for(const r of I.refs){const h=H(r.text);check("ref/pin/"+r.id,eq(h,r.pin));check("ref/actual-leaf/"+r.id,!r.actual_git_leaf||(r.actual_git_leaf.type==="blob"&&r.actual_git_leaf.sha===h.git_blob&&(r.actual_git_leaf.size===undefined||r.actual_git_leaf.size===h.bytes)));check("ref/ordinary-origin/"+r.id,!!r.origin&&!!(r.origin.commit||r.origin.git_blob));}
 const s=get("current/sources/NineTwelveFourThirteenIncomingCover.lean.txt"),a=get("current/sources/ImportedAudit.lean.txt");
 const api=obj("binding/API_BINDINGS.json"),binding=obj("binding/ACTUAL_SOURCE_BINDING.json"),inv=obj("current/TYPE_INVENTORY.json"),status=obj("current/SOURCE_STATUS.json"),deps=obj("current/DEPENDENCY_BINDINGS.json"),helpers=obj("current/HELPER_PROVENANCE.json"),diag=obj("current/diagnostics/NEW_SCALAR_DIAGNOSTIC.json"),union=obj("accepted/union139");
 const module="P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover";
 const names=["actual196_nine_twelve_four_thirteen_incoming_cover","actual196_nine_twelve_four_thirteen_width_constraints"],endpoints=names.map(n=>module+"."+n),args=["k","W","d","u","hcanon","hW","hu","h0","h1","h2"];
 check("identity/core",I.candidate.core==="b1645b295d40a5c877e34001e32c4da6d8ecfdb8");
 check("identity/binding",I.candidate.binding==="b67623653d09fc89d6891c07daa3dd6c80667b94");
 check("identity/core-tree",I.metadata.core_commit.tree.sha===I.candidate.core_tree);
 check("identity/partial-parent",I.metadata.core_commit.parents.length===1&&I.metadata.core_commit.parents[0].sha==="4cc818c0556954ea2ced63adbe51ab0eb0081dfd");
 check("identity/binding-parent",I.metadata.binding_commit.parents.length===1&&I.metadata.binding_commit.parents[0].sha===I.candidate.core);
 check("identity/binding-tree",I.metadata.binding_commit.tree.sha===I.candidate.binding_tree);
 check("identity/source-origin",api.source_origin===I.candidate.core&&binding.source_origin===I.candidate.core);
 check("identity/audit-origin",api.audit_origin===I.candidate.core&&binding.audit_origin===I.candidate.core);
 check("identity/source-path",api.source.path===I.candidate.prefix+"/sources/NineTwelveFourThirteenIncomingCover.lean.txt");
 check("identity/audit-path",api.audit.path===I.candidate.prefix+"/sources/ImportedAudit.lean.txt");
 check("identity/source-pin",eq(H(s),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}));
 check("identity/audit-pin",eq(H(a),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
 check("identity/source-size",H(s).bytes===27323);
 check("identity/audit-size",H(a).bytes===3623);
 check("identity/source-author",binding.source_author==="Native117 /root/native117_retry"&&status.source_author_agent==="/root/native117_retry");
 check("identity/api-schema",api.schema==="p196-source-api-bindings-v1");
 check("identity/numeric-imported",api.explicit_imported_types===2&&api.full_type_count===2);
 check("identity/endpoints",eq(api.endpoints,endpoints)&&eq(inv.endpoints,endpoints));
 check("source/two-imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),deps.direct_imports)&&deps.direct_imports.length===2);
 check("source/audit-only-current-import",eq([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"");
 check("source/no-placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
 check("source/no-linter-weakening",!/set_option\s+(linter|warningAsError)/.test(clean));
 check("source/implicit-off",s.includes("set_option autoImplicit false")&&a.includes("set_option autoImplicit false"));
 check("source/async-off",s.includes("set_option Elab.async false")&&a.includes("set_option Elab.async false"));
 const ds=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];
 check("source/24-declarations",ds.length===24);
 check("source/22-private",ds.filter(m=>m[1]).length===22);
 check("source/two-public",eq(ds.filter(m=>!m[1]).map(m=>m[3]),names));
 const exampleStarts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
 check("audit/two-complete-examples",exampleStarts.length===2);
 for(let j=0;j<names.length;j++){
  const ep=endpoints[j],needle="theorem "+names[j],start=s.indexOf(needle)+needle.length,stop=s.indexOf(":= by",start),raw=s.slice(start,stop);
  const es=exampleStarts[j]+"example".length,ee=a.indexOf(":= by",es),araw=a.slice(es,ee);
  check("api/raw-byte-length/"+j,H(raw).bytes===[2477,284][j]);
  check("api/source-audit-raw/"+j,raw===araw);
  for(const [key,val] of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]]){check("api/"+key+"/"+j,api[key][ep]===val&&inv[key][ep]===val);}
  check("api/callers/"+j,eq(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===10&&eq(api.calls[ep],{name:ep,args}));
  const end=exampleStarts[j+1]||a.length;
  check("audit/exact-call/"+j,a.slice(ee,end).includes("exact "+ep+" "+args.join(" ")));
 }
 for(const [tag,t]of [["source",s],["audit",a]]){const prints=[...t.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);check(tag+"/all-prints",eq(prints,endpoints));check(tag+"/recorded-prints",eq(api[tag+"_axiom_commands"],prints));}
 check("api/full-audit-equality-flag",api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 const donor=get("donor/source"),donorReview=obj("donor/genuine");
 check("donor/current-source-pin",eq(H(donor),{bytes:deps.donor.bytes,sha256:deps.donor.sha256,git_blob:deps.donor.git_blob}));
 check("donor/genuine-current",donorReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorReview.reviewed_commit===deps.donor.commit);
 check("donor/11-selected",helpers.count===11&&helpers.literal_complete_declarations.length===11);
 for(const h of helpers.literal_complete_declarations){const body=donor.slice(h.start,h.end);check("donor/body-pin/"+h.name,eq(H(body),{bytes:h.bytes,sha256:h.sha256,git_blob:h.git_blob}));check("donor/literal-in-current/"+h.name,s.split(body).length===2);check("donor/complete-declaration/"+h.name,new RegExp("^private (def|theorem) "+h.name+"\\b").test(body));}
 check("donor/not-a-Lean-import",deps.donor.lean_imported===false&&deps.donor.source_native_status==="SOURCE_API_PASS_NATIVE_PENDING");
 const newPrivate=["ng_zero_one_twelve","ng_one_zero_four_thirteen","ng_zero_one_fourth_le_seventeen","growing_nine_twelve_second","growing_nine_twelve_four_third","growing_nine_twelve_thirteen_third","growing_low_fourth_bounds","incoming_nine_twelve_nongrowing","growing_nine_twelve_head","incoming_nine_twelve_four_growing","incoming_nine_twelve_thirteen_growing"];
 for(const n of newPrivate)check("source/new-private/"+n,s.includes("private theorem "+n+"\n"));
 check("source/explicit-bit-splits",s.includes("rcases ha01 with rfl | rfl")&&s.includes("rcases hb01 with rfl | rfl")&&s.includes("rcases hc01 with rfl | rfl"));
 const raw=api.raw_public_types[endpoints[0]];
 const fields=[
 ["same-clock","Canonical (orbit 196 (k-1)) p L"],
 ["strict-clock","k-1 < k ∧ 6 ≤ W ∧ 5 ≤ k"],
 ["admissible","Admissible L (columnSum p L)"],
 ["full-width","nextWidth (columnSum p L) L = W"],
 ["pointwise-join","(∀ i : Nat, i < W →\n        nextColumns (columnSum p L) L i = columnSum d W i)"],
 ["ng-prefix","[4,16,1+5*u]"],["ng-low","[0,0,1,0]"],["ng-high","[0,1,0,1-u]"],
 ["ng-width-six","(L = 6 → u = 1)"],["ng-fourth-bound","(u = 0 → columnSum d W 3 ≤ 17)"],
 ["g-width","L+1 = W ∧ L = W-1 ∧ L < W"],
 ["g0-prefix","[18,3+9*a,1+9*b]"],["g0-low","[0,1,a,b]"],["g0-high","[1,a,b,c]"],
 ["g0-lower","1-b ≤ columnSum d W 3"],["g0-upper","columnSum d W 3 ≤ 11-b"],
 ["g0-five","(L = 5 → b = 1 ∧ c = a ∧ columnSum d W 3 = 4)"],
 ["g0-six","(L = 6 → c = b ∧ columnSum d W 3 = 2)"],
 ["g1-clock","u = 1 ∧ 7 ≤ L ∧ 8 ≤ W ∧ 9 ≤ k"],
 ["g1-prefix","[18,3,9]"],["g1-low","[0,1,0,0]"],["g1-high","[1,0,1,1]"],
 ["g1-fourth","columnSum d W 3 ≤ 9"],["g1-output-cut","carry (columnSum d W) (W-3) = 0"],
 ["g1-seven","(L = 7 → columnSum d W 3 % 2 = 0 ∧ columnSum d W 3 ≤ 8)"],
 ["g1-eight","(L = 8 → columnSum d W 3 ≤ 8)"]];
 for(const[id,t]of fields)check("public/"+id,raw.includes(t));
 check("public/only-one-step-clock",!raw.includes("(k-1)-1"));
 check("public/width-corollary",api.raw_public_types[endpoints[1]].includes("6 ≤ W ∧ 5 ≤ k ∧ (W = 6 → u = 1 ∨ columnSum d W 3 = 4)"));
 check("proof/both-mode-arms",s.includes("by_cases hpng : carry (columnSum p L) L = 0")&&s.includes("rcases hu01 with hu0 | hu1"));
 check("proof/current-join-used",s.includes("hpnext,hpjoin")&&s.includes("rw [← hpjoin 3 (by omega)]"));
 check("proof/high-first-definition",s.includes("let a := carry p (L-1)")&&s.includes("let b := carry p (L-2)")&&s.includes("let c := carry p (L-3)"));
 check("proof/second-emission",s.includes("12 = (p 1+1)%10+(18+a)%10"));
 check("proof/third-emission-low",s.includes("4 = (p 2+a)%10+(3+9*a+b)%10"));
 check("proof/third-emission-high",s.includes("13 = (p 2+a)%10+(3+9*a+b)%10"));
 check("proof/current-carry-transport",s.includes("have hcutJoin := carry_congr_upto")&&s.includes("(W-3) (Nat.sub_le W 3)")&&s.includes("hcutJoin.symm.trans hcutSource"));
 const boundary=get("accepted/boundary"),foundation=get("accepted/foundation");
 check("accepted/139-count",union.provider_count===139&&union.providers.length===139);
 check("accepted/no-unaccepted-import",deps.unaccepted_imports.length===0);
 for(const p of deps.direct_accepted_providers){const u=union.providers.find(r=>r.module===p.module);check("accepted/provider/"+p.module,!!u&&eq(u,p));}
 check("accepted/foundation-pin",H(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("accepted/boundary-pin",H(boundary).git_blob==="709a3b192773596e9d3c37dd8e95374de5b31ffa");
 check("accepted/carry-congruence",foundation.includes("theorem carry_congr_upto (q r : Nat → Nat) (L : Nat)"));
 check("accepted/width-bound-reuse",s.includes("numeric196_width_bounds k"));
 const boundaryName="growing_nine_zero_low_upper_one_forces_next_upper_zero";
 check("accepted/boundary-declaration",boundary.includes("theorem "+boundaryName));
 check("accepted/boundary-call",s.includes("GrowingNineUpperCutBoundary."+boundaryName+"\n        p L ha hg 2 (by omega) hp2 hl3 hh3"));
 check("accepted/boundary-output-index",boundary.includes("carry (nextColumns q L) ((L + 1) - (k + 1)) = 0"));
 check("diagnostic/attribution-only",diag.executions===1&&diag.assignments===760&&diag.eligible===111&&diag.failures.length===0);
 check("diagnostic/six-groups",diag.groups.length===6);
 check("status/source-only",status.status==="SOURCE_ONLY_UNCOMPILED"&&api.status==="SOURCE_ONLY_UNCOMPILED");
 check("status/whole-review-pending",status.whole_source_genuine==="PENDING");
 check("status/native-pending",status.native_acceptance===false&&binding.native_acceptance===false);
 check("status/196-open",status.original196_status==="UNDECIDED");
 check("status/fixed-six-unchanged",status.fixed_native_six_scope_changed===false);
 check("status/no-old-operations",Object.values(status.operations).every(n=>n===0));
 check("status/historical-incomplete-qualified",!!status.historical_records.qualification&&binding.historical_checkpoint_qualification.includes("historical"));
 check("status/early-width-bounded",obj("current/EARLY_WIDTH_SUPPLIERS.json").scope.includes("No repository-wide nonexistence claim"));
 check("status/author-not-reviewer",status.source_author_agent==="/root/native117_retry"&&status.whole_source_genuine==="PENDING");
 for(const [p,t]of Object.entries(Object.fromEntries(I.refs.filter(r=>r.id.startsWith("current/")).map(r=>[r.id.slice(8),r.text])))){const e=I.metadata.core_prefix_tree.tree.find(e=>e.path===p);check("actual-core-leaf/"+p,!!e&&e.sha===H(t).git_blob&&e.size===H(t).bytes);}
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-source-author-checks-v1",task:"M190",status:failed.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,qualifications:["Static source/API/authority author checks only; no Lean invocation.","Stored new scalar diagnostic is authenticated but never executed by this checker.","No historical proof, native, original, parser or archive replay."]};
}
module.exports={run};
