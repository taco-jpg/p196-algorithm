"use strict";
const {H}=require("./hash_runtime.cjs");
function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function run(I){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),R=new Map(I.refs.map(r=>[r.id,r]));
 const get=id=>{if(!R.has(id))throw Error(id);return R.get(id).text;},J=id=>JSON.parse(get(id));
 ck("input/schema",I.schema==="p196-complete-composition-author-input-v1");
 ck("input/19-whole-references",I.refs.length===19&&R.size===19);
 for(const r of I.refs){ck("ref/pin/"+r.id,eq(H(r.text),r.pin));ck("ref/actual-blob/"+r.id,H(r.text).git_blob===r.actual_git_blob);ck("ref/ordinary-origin/"+r.id,/^[0-9a-f]{40}$/.test(r.origin.commit)&&typeof r.origin.path==="string");}
 const s=get("current/sources/TenTwoSevenSixteenActualGrowingSelection.lean.txt"),a=get("current/sources/ImportedAudit.lean.txt"),api=J("binding/API_BINDINGS.json"),B=J("binding/ACTUAL_SOURCE_BINDING.json"),inv=J("current/TYPE_INVENTORY.json"),ext=J("current/TYPE_EXTENSION.json"),deps=J("current/DEPENDENCY_BINDINGS.json"),status=J("current/SOURCE_STATUS.json"),papi=J("parent/api"),mapi=J("incoming/api"),pr=J("parent/genuine"),ma=J("incoming/author");
 const ep="P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection.actual196_ten_two_seven_sixteen_actual_growing_selection",name=ep.split(".").pop(),args=["k","W","d","b","hcanon","hW","hb","h0","h1","h2"];
 ck("identity/core",I.candidate.core==="0f271e20243ff6db126ca2cef94b134b538e0aad");
 ck("identity/binding",I.candidate.binding==="6ea6f8609547c3eba255cc8d7816c606beaf5550");
 ck("identity/parent",I.metadata.core_commit.parents.length===1&&I.metadata.core_commit.parents[0].sha==="0603b26938857bdecbc5daafb8480ac94995b003");
 ck("identity/binding-parent",I.metadata.binding_commit.parents.length===1&&I.metadata.binding_commit.parents[0].sha===I.candidate.core);
 ck("identity/core-tree",I.metadata.core_commit.tree.sha===I.candidate.core_tree);
 ck("identity/binding-tree",I.metadata.binding_commit.tree.sha===I.candidate.binding_tree);
 ck("identity/source-origin",api.source_origin===I.candidate.core&&B.source_origin===I.candidate.core);
 ck("identity/audit-origin",api.audit_origin===I.candidate.core&&B.audit_origin===I.candidate.core);
 ck("identity/source-pin",eq(H(s),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}));
 ck("identity/audit-pin",eq(H(a),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
 ck("identity/source-size",H(s).bytes===6892);
 ck("identity/audit-size",H(a).bytes===3708);
 ck("identity/current-author",B.source_author==="Native117 /root/native117_retry"&&status.source_author_agent==="/root/native117_retry");
 ck("source/two-parent-imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),deps.direct_imports));
 ck("source/audit-import",eq([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.candidate.module]));
 ck("source/one-public-no-private",[...s.matchAll(/^theorem /gm)].length===1&&!/^private /m.test(s));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"");
 ck("source/no-placeholder",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
 ck("source/no-linter-weakening",!/set_option\s+(linter|warningAsError)/.test(clean));
 ck("source/no-scalar-tactic",!/\bomega\b/.test(clean)&&!/\bdecide\b/.test(clean));
 ck("source/implicit-off",s.includes("set_option autoImplicit false")&&a.includes("set_option autoImplicit false"));
 ck("source/async-off",s.includes("set_option Elab.async false")&&a.includes("set_option Elab.async false"));
 const start=s.indexOf("theorem "+name)+("theorem "+name).length,stop=s.indexOf(":= by",start),raw=s.slice(start,stop);
 const ast=a.indexOf("example")+"example".length,araw=a.slice(ast,a.indexOf(":= by",ast));
 ck("api/raw-byte-length",H(raw).bytes===3132);
 ck("api/audit-byte-exact",raw===araw);
 ck("api/one-endpoint",eq(api.endpoints,[ep])&&eq(inv.endpoints,[ep]));
 ck("api/imported-numeric-one",api.explicit_imported_types===1&&api.full_type_count===1);
 for(const[k,v]of [["full_public_types",raw.trim()],["full_expanded_types",araw.trim()],["raw_public_types",raw],["raw_expanded_types",araw]])ck("api/"+k,eq(api[k],{[ep]:v})&&eq(inv[k],{[ep]:v}));
 ck("api/ten-callers",api.explicit_argument_counts[ep]===10&&eq(api.argument_order[ep],args));
 ck("api/call-map",eq(api.calls[ep],{name:ep,args}));
 ck("api/audit-call",a.includes("exact "+ep+" "+args.join(" ")));
 ck("api/source-print",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
 ck("api/audit-print",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
 ck("extension/old-parent-api",ext.old_raw_type===papi.raw_public_types[ext.parent_endpoint]);
 ck("extension/old-parent-source",get("parent/source").includes("theorem "+ext.parent_endpoint.split(".").pop()+ext.old_raw_type+":= by"));
 ck("extension/new-current",ext.new_raw_type===raw);
 ck("extension/old2352",H(ext.old_raw_type).bytes===2352&&eq(H(ext.old_raw_type),ext.old_pin));
 ck("extension/new3132",H(ext.new_raw_type).bytes===3132&&eq(H(ext.new_raw_type),ext.new_pin));
 ck("extension/insert780",H(ext.insertion).bytes===780&&eq(H(ext.insertion),ext.inserted_pin));
 ck("extension/forward",ext.old_raw_type.slice(0,ext.insertion_index_utf16)+ext.insertion+ext.old_raw_type.slice(ext.insertion_index_utf16)===raw);
 ck("extension/inverse",raw.slice(0,ext.insertion_index_utf16)+raw.slice(ext.insertion_index_utf16+ext.insertion.length)===ext.old_raw_type);
 ck("extension/inside-existing-growing-witness",ext.old_raw_type.slice(0,ext.insertion_index_utf16).endsWith("(L = 6 → v = u ∧ columnSum d W 3 = 8)")&&ext.old_raw_type.slice(ext.insertion_index_utf16)===")) ");
 ck("extension/old-ng-literal",s.includes("· exact Or.inl hng"));
 ck("extension/old-generic-five-port-literal",raw.includes("(L = 5 → u = 0 ∧ v = 1 ∧ columnSum d W 3 = 7)"));
 const fields=[
 ["actual-width-six","6 ≤ L ∧ 7 ≤ W ∧ 6 ≤ k ∧ (k-1)-1 < k-1"],
 ["correlated-port","(u = 1 → v = 1 → ∃ q : Nat → Nat,"],
 ["same-second-clock","Canonical (orbit 196 ((k-1)-1)) q L"],
 ["same-admissible","Admissible L (columnSum q L)"],
 ["nongrowing","carry (columnSum q L) L = 0"],
 ["same-width","nextWidth (columnSum q L) L = L"],
 ["whole-join","(∀ i : Nat, i < L →\n              nextColumns (columnSum q L) L i = columnSum p L i)"],
 ["selected-prefix","[columnSum q L 0,columnSum q L 1,columnSum q L 2] = [4,16,6]"],
 ["selected-low","[0,0,1,0]"],["selected-high","[0,1,0,0]"]];
 for(const[id,v]of fields)ck("new-public/"+id,ext.insertion.includes(v));
 ck("proof/current-parent-call",s.includes("TenTwoSevenSixteenIncomingCover.actual196_ten_two_seven_sixteen_incoming_cover\n      k W d b hcanon hW hb h0 h1 h2"));
 ck("proof/current-incoming-call",s.includes("NineTwelveFourThirteenIncomingCover.actual196_nine_twelve_four_thirteen_incoming_cover\n        (k-1) L p u hp hL5 hu hp0 hp1 hp2"));
 ck("proof/list-extraction",s.includes("List.cons.inj hpcols")&&s.includes("List.cons.inj hptail1")&&s.includes("List.cons.inj hptail2"));
 ck("proof/same-q-width-substitution",s.includes("subst M\n        refine ⟨q,hq,hqa,hqng,hqnext,hqjoin,?_,hqlow,?_⟩"));
 ck("proof/selected-third-rewrite",s.includes("simpa only [hu1,Nat.mul_one,Nat.reduceAdd] using hqcols"));
 ck("proof/selected-high-rewrite",s.includes("simpa only [hu1,Nat.sub_self] using hqhigh"));
 ck("proof/u0-contradiction",s.includes("have hbad : (0 : Nat) = 1 := hu0.symm.trans hu1\n          cases hbad"));
 ck("proof/current-v-cut",s.includes("have hupper : carry (columnSum p L) (L-3) = 1 := hve.symm.trans hv1"));
 ck("proof/current-cut-contradiction",s.includes("have hbad : (0 : Nat) = 1 := hcut.symm.trans hupper\n          cases hbad"));
 ck("proof/width-order",s.includes("rw [← hLW]\n      exact Nat.succ_le_succ hL6"));
 ck("proof/clock-order",s.includes("Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprev5 hk)"));
 ck("proof/complete-old-witness-return",s.includes("hpg,hb0,hL5,hk4,hLW,hpred,hlt,hfourth,u,v,hu,hv,hue,hve,\n       hpcols,hplow,hphigh,hcase5,hcase6,hL6,hW7,hk6,hkprev,hselected"));
 ck("parent/full-api",eq(deps.parent.full_api,papi));
 ck("incoming/full-api",eq(deps.incoming.full_api,mapi));
 ck("parent/current-source",deps.parent.source_origin===papi.source_origin&&papi.source_origin==="001e3d9d044aa917c2673ac39f542d70c12907db");
 ck("parent/current-genuine",pr.reviewed_commit===papi.source_origin&&pr.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("incoming/current-source",deps.incoming.source_origin===mapi.source_origin&&mapi.source_origin==="b1645b295d40a5c877e34001e32c4da6d8ecfdb8");
 ck("incoming/author-attribution",ma.source_commit===mapi.source_origin&&ma.fresh_author_checks.passed===232&&ma.native_acceptance===false);
 ck("incoming/current-output-cut",mapi.raw_public_types[deps.incoming.selected_endpoint].includes("carry (columnSum d W) (W-3) = 0"));
 ck("incoming/current-width",mapi.raw_public_types[deps.incoming.selected_endpoint].includes("k-1 < k ∧ 6 ≤ W ∧ 5 ≤ k"));
 ck("incoming/callers-10",mapi.explicit_argument_counts[deps.incoming.selected_endpoint]===10&&deps.incoming.explicit_callers.length===10);
 ck("incoming/review-still-pending",deps.incoming.genuine==="PENDING_ROOT_DISTINCT_REVIEW");
 ck("status/source-only",api.status==="SOURCE_ONLY_UNCOMPILED"&&status.status==="SOURCE_ONLY_UNCOMPILED");
 ck("status/own-genuine-pending",status.whole_source_genuine==="PENDING"&&B.independent_review==="PENDING");
 ck("status/native-false",status.native_acceptance===false&&B.native_acceptance===false);
 ck("status/196-open",status.original196_status==="UNDECIDED");
 ck("status/fixed-six-unchanged",status.fixed_six_scope_changed===false&&B.fixed_six_scope_changed===false);
 ck("status/all-operations-zero",Object.values(status.operations).every(v=>v===0));
 ck("status/author-provenance",status.authorship_disclosure.includes("authored both this composition and M190"));
 for(const r of I.refs.filter(r=>r.id.startsWith("current/"))){const p=r.id.slice(8),e=I.metadata.core_prefix_tree.tree.find(e=>e.path===p);ck("actual-leaf/"+p,!!e&&e.type==="blob"&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes);}
 const failures=checks.filter(c=>!c.pass);return {schema:"p196-composition-author-checks-v1",task:"M191",status:failures.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,qualification:"Static current composition/source/API checks only; no supplier proof, old suite, scalar diagnostic or Lean execution."};
}
module.exports={run};
