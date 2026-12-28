"use strict";
module.exports=function review(I,H){
 const rows=[], ck=(id,p)=>rows.push({id,pass:!!p}), refs=Object.fromEntries(I.references.map(r=>[r.id,r]));
 const F=id=>refs[id].text,J=id=>JSON.parse(F(id)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const a=H(s);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob===p.git_blob;};
 const need=(id,s,parts)=>parts.forEach((x,i)=>ck(id+"-"+(i+1),s.includes(x)));
 const decls=s=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)],o={};for(let i=0;i<m.length;i++){let b=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.indexOf("\nend ",m[i].index));const q=b.indexOf("\n/--");if(q>=0)b=b.slice(0,q);o[m[i][1]]=b.trimEnd();}return o;};
 const rawDecl=(s,name)=>{const t="theorem "+name,k=s.indexOf(t);if(k<0)throw new Error("Missing theorem "+name);return s.slice(k+t.length,s.indexOf(":=",k));};
 const auditFor=(s,name)=>{for(const m of s.matchAll(/^example\b/gm)){const end=s.indexOf("\n\n",s.indexOf(":=",m.index)),b=s.slice(m.index,end<0?s.length:end);if(b.includes(name))return{raw:s.slice(m.index+7,s.indexOf(":=",m.index)),body:b};}throw new Error("Missing audit call "+name);};
 const C=I.config,S=F("source"),A=F("audit"),P=J("provenance"),API=J("api"),B=J("binding"),D=J("dependencies"),N=C.endpoint,short=N.split(".").pop(),ds=decls(S),six=decls(F("sixSource")),task14=decls(F("task14Source"));
 for(const r of I.references){ck("whole-reference-pin-"+r.id,pin(r.text,r));ck("exact-reference-locator-"+r.id,/^[0-9a-f]{40}$/.test(r.commit)&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/"));}
 ck("complete-reference-set",I.references.length===21&&new Set(I.references.map(r=>r.id)).size===21);
 ck("actual-core",I.actual_commits.core.sha===C.source_core&&I.actual_commits.core.tree.sha==="e27bd8cc3e691a68c96ba0d2a5a29364e0d1a61d");
 ck("actual-core-parent",eq(I.actual_commits.core.parents.map(x=>x.sha),["7830e922eaa90e0afe31ac3dbbdf9d5f0599cc67"]));
 ck("binding-parent",I.actual_commits.binding.sha===C.binding&&eq(I.actual_commits.binding.parents.map(x=>x.sha),[C.source_core]));
 ck("author-final-actual",I.actual_commits.author_final.sha===C.author_final);
 for(const[k,v]of Object.entries(I.actual_paths)){let parent=I.actual_commits[k].tree.sha;for(let j=0;j<v.chain.length;j++){const e=v.chain[j];ck("actual-prefix-"+k+"-"+j,e.parent_tree===parent&&I.actual_trees[parent].tree.some(x=>eq(x,e.entry)));parent=e.entry.sha;}ck("actual-subtree-"+k,v.subtree.sha===parent&&!v.subtree.truncated);}
 const core=I.actual_paths.core.subtree.tree.filter(x=>x.type==="blob"),bound=I.actual_paths.binding.subtree.tree.filter(x=>x.type==="blob"),final=I.actual_paths.author_final.subtree.tree.filter(x=>x.type==="blob");
 ck("core-six-files",core.length===6);ck("binding-three-additions",bound.length===9&&core.every(e=>bound.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size)));
 ck("final-preserves-nine-current-files",final.length===18&&bound.every(e=>final.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size)));
 for(const id of ["source","audit","provenance","apiTemplate","mathematics","diagnostics","api","binding","dependencies"]){const r=refs[id],rel=r.path.slice(C.prefix.length+1),tree=["api","binding","dependencies"].includes(id)?bound:core;ck("actual-current-leaf-"+id,tree.some(e=>e.path===rel&&e.sha===r.git_blob&&e.size===r.bytes&&e.mode==="100644"));}
 ck("source-pin",pin(S,API.source)&&pin(S,B.source));ck("audit-pin",pin(A,API.audit)&&pin(A,B.audit));
 ck("strict-current-source-origin",API.source_origin===C.source_core&&B.source_origin===C.source_core&&B.reviewed_commit===C.source_core);
 ck("strict-current-audit-origin",API.audit_origin===C.source_core&&B.audit_origin===C.source_core);
 ck("source-path",API.source.path===refs.source.path&&B.source.path===refs.source.path);
 ck("audit-path",API.audit.path===refs.audit.path&&B.audit.path===refs.audit.path);
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("exact-three-imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"]));
 ck("audit-single-import",eq([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[C.module]));
 ck("no-donor-module-imports",!imports.some(s=>s.endsWith(".TenThirteenSixObstruction")||s.endsWith(".ZeroArmHighSecondChainObstruction")));
 need("strict-options",S,["set_option autoImplicit false","set_option Elab.async false","namespace "+C.module,"\nend "+C.module]);
 ck("27-declarations",Object.keys(ds).length===27);ck("one-public-theorem",[...S.matchAll(/^theorem /gm)].length===1);
 ck("no-placeholders-or-extra-axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(S));
 ck("no-unavailable-tactics",!/\b(by_contra|norm_num)\b/.test(S));
 ck("source-print-exact",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[N]));
 ck("audit-print-exact",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[N]));
 const raw=rawDecl(S,short),ad=auditFor(A,N),full=raw.trim(),args=["k","W","d","hcanon","hW","h0","h1","h2"];
 ck("full-audit-raw-byte-equality",raw===ad.raw);
 ck("raw210-full204",H(raw).bytes===210&&H(full).bytes===204);
 for(const objName of ["api","binding"]){const o=J(objName);ck(objName+"-endpoint-list",eq(o.endpoints,[N]));ck(objName+"-numeric-imported",o.explicit_imported_types===1);for(const field of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"]){ck(objName+"-"+field+"-complete",eq(Object.keys(o[field]),[N]));ck(objName+"-"+field+"-exact",o[field][N]===((field.startsWith("raw_"))?raw:full));}ck(objName+"-eight-callers",eq(o.argument_order[N],args)&&o.explicit_argument_counts[N]===8&&eq(o.calls[N].args,args));}
 ck("audit-exact-callers",ad.body.includes("exact "+N+"\n    "+args.join(" ")));
 ck("no-fourth-premise",!raw.includes("h3")&&raw.includes("(hW : 5 ≤ W)")&&raw.endsWith("columnSum d W 3 = 9 "));
 ck("19-literal-helpers",P.literal_helper_count===19&&P.literal_helper_groups.reduce((n,g)=>n+g.helpers.length,0)===19);
 for(const g of P.literal_helper_groups){const donor=g.origin.id==="sixSource"?six:task14;ck("donor-source-pin-"+g.origin.id,pin(F(g.origin.id),g.origin));for(const h of g.helpers){ck("literal-helper-"+h.name,ds[h.name]===donor[h.name]);ck("literal-helper-pin-"+h.name,pin(ds[h.name],h));}}
 ck("8-new-declarations",P.new_declarations.length===8);
 for(const d of P.new_declarations)ck("complete-new-declaration-pin-"+d.name,pin(ds[d.name],d));
 const beforeNames=["incoming_ten_thirteen_six_profile","incoming_five_six_thirteen_bounded_profile","incoming_two_thirteen_six_bounded_profile"],afterNames=["incoming_ten_thirteen_eight_profile","incoming_five_six_fourteen_bounded_profile","incoming_two_thirteen_six_cell_profile"];
 const before=beforeNames.map(n=>six[n]),after=afterNames.map(n=>ds[n]),states=before.slice(),ops=[],groupIds=["first","second","third"];
 ck("20-declared-profile-frames",P.profile_derivative_frames.length===20);
 for(const f of P.profile_derivative_frames){const group=groupIds.indexOf(f.id.split("_")[0]);if(group<0)throw new Error("Unknown profile group");let state=states[group];const count=state.split(f.before).length-1;ck("frame-occurrences-"+f.id,count===f.count);let pos=0;for(let n=0;n<f.count;n++){const at=state.indexOf(f.before,pos);if(at<0)throw new Error("Frame absent "+f.id);state=state.slice(0,at)+f.after+state.slice(at+f.before.length);ops.push({id:f.id,group,at,before:f.before,after:f.after});pos=at+f.after.length;}states[group]=state;}
 ck("complete-profile-forward",eq(states,after));
 for(const o of ops.slice().reverse()){const state=states[o.group];ck("position-aware-inverse-"+o.id+"-"+o.at,state.slice(o.at,o.at+o.after.length)===o.after);states[o.group]=state.slice(0,o.at)+o.before+state.slice(o.at+o.after.length);}
 ck("complete-profile-inverse",eq(states,before));ck("profile-total21-occurrences",ops.length===21);
 need("cell-definition",ds.NgCell,["x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1","a = (x + lo) / 10 ∧ hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"]);
 need("new-fourteen-cell",ds.ng_one_zero_fourteen,["NgCell x 1 0 14 a b","x = 6 ∧ a = 0 ∧ b = 1","exact ⟨by omega,by omega,by omega⟩"]);
 need("new-output-cap",ds.ng_zero_one_output_le_nine,["(hy : y ≤ 9)","NgCell x 0 1 y a b","x ≤ 14","rcases h with"]);
 need("new-terminal-wrap",ds.ng_one_zero_large_input_small_output,["(hx : 7 ≤ x) (hy : y ≤ 14)","NgCell x 1 0 y a b","x = 9 ∧ y = 9","have haCases : a = 0 ∨ a = 1 := by omega","rcases haCases with ha0 | ha1","all_goals refine ⟨?_,?_⟩ <;> omega"]);
 need("new-opposite-carries",ds.ng_nine_opposite_carries,["(hpair : lo + hi = 1)","NgCell 9 lo hi y a b","have haeq : a = lo := by omega","have hbeq : b = hi := by omega","y = 9"]);
 need("first-profile",ds[afterNames[0]],["p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 14 ∧ p 3 ≤ 9","NgCell (p 3) 1 0","= [0,0,0,1]","= [0,0,1,0]","growing_ten_thirteen_impossible p L ha hL hg h0 h1","change carry p (L-3) = (p 3+carry p (L-4))/10 at hback3","have hcell3 := ng_cell p L 3 1 0"]);
 need("second-profile",ds[afterNames[1]],["(h2 : nextColumns p L 2 = 14) (h3 : nextColumns p L 3 ≤ 9)","p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 6 ∧ p 3 ≤ 14","NgCell (p 3) 0 1","= [0,0,1,0]","= [0,1,0,1]","growing_five_six_high_third_impossible p L ha hL hg h0 h1 (by omega)","ng_zero_one_output_le_nine _ _ _ _ h3 hcell3"]);
 need("third-profile",ds[afterNames[2]],["p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 13","NgCell (p 3) 1 0","= [0,0,0,1]","= [0,0,1,0]","growing_two_thirteen_impossible p L ha hL hg h0 h1"]);
 ck("third-no-fourth-premise",!ds[afterNames[2]].slice(0,ds[afterNames[2]].indexOf(":= by")).includes("(h3"));
 const main=ds[short];
 need("same-predecessors",main,["actual_predecessor k W d hk hcanon hW","actual_predecessor (k-1) W p hkp hcanP hW","actual_predecessor ((k-1)-1) W q hkq hcanQ hW"]);
 need("same-widths",main,["have hPW : LP = W","simpa only [nextWidth,hPNG,if_pos rfl] using hnextP","subst LP","have hQW : LQ = W","simpa only [nextWidth,hQNG,if_pos rfl] using hnextQ","subst LQ","have hRW : LR = W","simpa only [nextWidth,hRNG,if_pos rfl] using hnextR","subst LR"]);
 need("strict-clocks",main,["positive_pred_strict k hk","positive_pred_strict (k-1) hkp","positive_pred_strict ((k-1)-1) hkq","actual_positive_clock (k-1) W p hcanP hW","actual_positive_clock ((k-1)-1) W q hcanQ hW"]);
 need("bounded-fourth-joins",main,["rw [hjoinQ 3 (by omega)]\n    exact hP3","rw [hjoinR 3 (by omega)]\n    exact hQ3","_ _ _ _ hbound hRout3 hRcell"]);
 const dep=D.consumed_public_supplier,gd=J("task30_genuine"),dname=dep.name;
 need("same-actual-lower7",main,[dname+"\n      (((k-1)-1)-1) W r hcanR hW hR0 hR1 hR2"]);
 need("three-backward-joins",main,["(hjoinR 3 (by omega)).symm.trans hRout9","rw [hQ3eq] at hQcell","ng_nine_opposite_carries 0 1 _ _ _ (by decide) hQcell","(hjoinQ 3 (by omega)).symm.trans hQout9","rw [hP3eq] at hPcell","ng_nine_opposite_carries 1 0 _ _ _ (by decide) hPcell","exact (hjoinP 3 (by omega)).symm.trans hPout9"]);
 ck("actual-lower7-source-pin",pin(F("task30_source"),dep.source));
 ck("actual-lower7-original-audit-pin",pin(F("task30_audit"),dep.audit));
 ck("actual-lower7-genuine-pin",pin(F("task30_genuine"),dep.genuine));
 ck("supplier-current-source-string",gd.source_origin===dep.source_origin&&gd.reviewed_commit===dep.source_origin&&dep.source_origin==="fc0768763f6e6286855c2af11ca79b1e28ce167b");
 ck("supplier-original-audit-string",gd.audit_origin===dep.audit_origin&&dep.audit_origin==="f29f68e27175b4a3fd823970faae2830ba448ec4");
 ck("supplier-standard-genuine",gd.schema==="p196-independent-source-api-review-v1"&&gd.status==="SOURCE_API_PASS_NATIVE_PENDING"&&gd.native_acceptance===false);
 const supplierRaw=rawDecl(F("task30_source"),dname.split(".").pop()),supplierAudit=auditFor(F("task30_audit"),dname);
 ck("supplier-source-audit-raw",supplierRaw===supplierAudit.raw);
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])ck("supplier-complete-map-"+k,dep[k][dname]===gd[k][dname]&&dep[k][dname]===(k.startsWith("raw_")?supplierRaw:supplierRaw.trim()));
 ck("supplier-exact-eight-callers",eq(dep.argument_order[dname],args)&&eq(gd.argument_order[dname],args)&&dep.explicit_argument_counts[dname]===8);
 ck("direct-import-status-pending",eq(D.direct_unaccepted_imports,["P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"])&&D.native_acceptance===false);
 ck("transitive-import-status-pending",eq(D.supplier_transitive_unaccepted_imports,["P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming"]));
 for(const id of ["six_genuine","task14_genuine"]){const g=J(id),r=id==="six_genuine"?refs.sixSource:refs.task14Source;ck("donor-genuine-current-"+id,g.source_origin===r.commit&&g.reviewed_commit===r.commit&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&pin(r.text,g.source));}
 ck("general-six-author-is-V1",J("six_genuine").source_author_agent==="/root/v1_minimal_review");
 ck("limited-earlier-consultation-disclosed",J("sixProvenance").limited_algebra_consultation.agent==="Native117"&&J("sixProvenance").limited_algebra_consultation.source_review===false);
 ck("prior-b749-author-disclosed",J("task14_genuine").independence.current_repair_author==="/root/native117_retry");
 ck("diagnostics-only-historical",P.source_scalar_diagnostics.assignments===236&&P.source_scalar_diagnostics.eligible===15&&P.source_scalar_diagnostics.failures===0&&P.old_suites_replayed===0);
 for(const[k,v]of Object.entries(I.action_boundary))ck("action-zero-"+k,v===0);
 return{schema:"p196-native117-general-eight-source-api-checks-v1",source_commit:C.source_core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows,profile_occurrences:ops,full_raw_type:raw,full_trimmed_type:full,argument_order:args,native_acceptance:false,scalar_suite_invocations:0,author_suite_invocations:0};
};
