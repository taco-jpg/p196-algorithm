"use strict";
module.exports=function checkRepair(I,H){
 const rows=[],ck=(id,p)=>rows.push({id,pass:!!p}),refs=Object.fromEntries(I.references.map(r=>[r.id,r])),F=id=>refs[id].text,J=id=>JSON.parse(F(id)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const q=H(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
 const C=I.config,S=F("source"),O=F("old_source"),A=F("original_audit"),P=J("frame"),G=J("prior_genuine");
 const decls=s=>{const ms=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)],out={};for(let n=0;n<ms.length;n++){let t=s.slice(ms[n].index,n+1<ms.length?ms[n+1].index:s.indexOf("\nend ",ms[n].index));const k=t.indexOf("\n/--");if(k>=0)t=t.slice(0,k);out[ms[n][1]]=t.trimEnd();}return out;};
 const ds=decls(S),old=decls(O),name=P.changed_private_declaration;
 for(const r of I.references){ck("whole-ref-pin-"+r.id,pin(r.text,r));ck("immutable-origin-"+r.id,/^[0-9a-f]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));}
 ck("exact-current-core",I.actual_core.sha===C.source_core&&I.actual_core.tree.sha===C.source_tree);
 ck("exact-current-parent",eq(I.actual_core.parents.map(p=>p.sha),["085b43dd7c4436555d5b65d8e9bfa8282f219625"]));
 const M=I.actual_source_path;let parent=I.actual_core.tree.sha;
 for(let n=0;n<M.chain.length;n++){const e=M.chain[n];ck("actual-core-path-"+n,e.parent_tree===parent&&M.trees[parent].tree.some(x=>eq(x,e.entry)));parent=e.entry.sha;}
 ck("actual-core-subtree",M.subtree.sha===parent&&!M.subtree.truncated&&M.subtree.tree.filter(x=>x.type==="blob").length===3);
 for(const id of ["source","audit_copy","frame"]){const r=refs[id],rel=r.path.slice(C.prefix.length+1);ck("actual-leaf-"+id,M.subtree.tree.some(e=>e.path===rel&&e.sha===r.git_blob&&e.size===r.bytes&&e.type==="blob"&&e.mode==="100644"));}
 ck("baseline-current-genuine",G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.reviewed_commit===C.baseline_core&&G.source_origin===C.baseline_core);
 ck("baseline-source-pin",pin(O,G.source)&&pin(O,P.prior_source)&&P.prior_source.commit===C.baseline_core);
 ck("original-audit-authority",G.audit_origin===C.audit_core&&P.original_audit.commit===C.audit_core&&refs.original_audit.commit===C.audit_core);
 ck("original-audit-pin",pin(A,G.audit)&&pin(A,P.original_audit));ck("literal-audit-copy",F("audit_copy")===A);
 ck("exact-frame-one",P.frame_count===1&&P.byte_delta===249&&name==="one_six_fourteen_reflected_remainder");
 ck("before-single-occurrence",O.split(P.before).length-1===1);ck("after-single-occurrence",S.split(P.after).length-1===1);
 ck("whole-source-forward",O.replace(P.before,P.after)===S);ck("whole-source-inverse",S.replace(P.after,P.before)===O);
 ck("exact-current-byte-delta",H(S).bytes===29781&&H(O).bytes===29532&&H(S).bytes-H(O).bytes===249);
 ck("all40-declaration-names",Object.keys(ds).length===40&&eq(Object.keys(ds),Object.keys(old)));
 for(const n of Object.keys(ds)){ck("unchanged-header-"+n,ds[n].slice(0,ds[n].indexOf(":="))===old[n].slice(0,old[n].indexOf(":=")));if(n!==name)ck("unchanged-whole-body-"+n,ds[n]===old[n]);}
 ck("exact-complete-changed-body",old[name]===P.before&&ds[name]===P.after);ck("private-only-change",ds[name].startsWith("private theorem "));
 const after=P.after.slice(P.after.indexOf(":= by")+5);
 for(const bit of ["a","b","c"]){ck("exhaustive-bit-split-"+bit,after.includes("have h"+bit+"Cases : "+bit+" = 0 ∨ "+bit+" = 1 := by omega"));ck("literal-substitution-"+bit,after.includes("rcases h"+bit+"Cases with rfl | rfl"));}
 ck("case-distribution-all-goals",after.includes("rcases haCases with rfl | rfl <;>\n    rcases hbCases with rfl | rfl <;>\n      rcases hcCases with rfl | rfl <;> omega"));
 ck("same-remainder-goal",P.before.includes("8 ≤ (x+c)%10 := by omega")&&P.after.includes("8 ≤ (x+c)%10 := by\n"));
 ck("all-original-premises-preserved",P.after.includes("(x a b c : Nat) (_hx : x ≤ 18)")&&P.after.includes("(_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)")&&P.after.includes("(_ht : b = (x+c)/10)")&&P.after.includes("(_he : 14 = (x+a)%10+(5+9*a+b)%10)"));
 ck("no-placeholder-or-oracle",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|by_contra|norm_num)\b/.test(S));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("all-imports-literal",eq(imports(S),imports(O))&&eq(imports(S),G.unchanged_direct_imports||G.scope.imports));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000"])ck("preserved-option-"+opt,S.includes("set_option "+opt)&&O.includes("set_option "+opt));
 const pub=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...A.matchAll(/^example\b/gm)],endpoints=pub.map(m=>C.module+"."+m[1]);
 ck("exact-five-public-endpoints",eq(endpoints,G.endpoints)&&eq(endpoints,P.public_endpoints)&&pub.length===5&&examples.length===5);
 const maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{}},typePins={},fullPins={};
 for(let i=0;i<pub.length;i++){const m=pub[i],n=endpoints[i],raw=S.slice(m.index+m[0].length,S.indexOf(":=",m.index)),e=examples[i],expanded=A.slice(e.index+7,A.indexOf(":=",e.index)),args=G.argument_order[n],next=i+1<examples.length?examples[i+1].index:A.indexOf("#print",e.index),body=A.slice(e.index,next);
  maps.raw_public_types[n]=raw;maps.raw_expanded_types[n]=expanded;maps.full_public_types[n]=raw.trim();maps.full_expanded_types[n]=expanded.trim();typePins[n]=H(raw);fullPins[n]=H(raw.trim());
  ck("whole-public-proof-literal-"+i,ds[m[1]]===old[m[1]]);ck("source-audit-raw-exact-"+i,raw===expanded);
  for(const k of Object.keys(maps))ck("unchanged-full-map-"+k+"-"+i,maps[k][n]===G[k][n]);
  ck("original-raw-type-pin-"+i,pin(raw,G.raw_type_pins[n]));ck("complete-caller-interface-"+i,body.includes(n+"\n    "+args.join(" "))&&args.length===G.explicit_argument_counts[n]);
 }
 ck("raw-lengths-exact",eq(endpoints.map(n=>typePins[n].bytes),[224,271,211,197,330]));
 ck("caller-counts-exact",eq(endpoints.map(n=>G.explicit_argument_counts[n]),[9,13,8,8,16]));
 ck("source-prints-exact",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
 ck("audit-prints-exact",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
 ck("saved-measurement-only",P.measurement.run_id===52385031878&&P.measurement.job_id===162034972129&&P.measurement.stage==="02-compile"&&P.measurement.source_line===391&&P.measurement.accepted===false);
 ck("saved-author-diagnostic-only",P.diagnostics.assignments===152&&P.diagnostics.eligible===5&&P.diagnostics.failures.length===0&&P.diagnostics.lean_verification===false);
 ck("strict-source-adapter-retained",F("strict_source_adapter").includes('STANDARD = "p196-independent-source-api-review-v1"'));
 for(const[k,v]of Object.entries(I.action_counts))ck("zero-action-"+k,v===0);
 const API=J("api"),B=J("binding");
 for(const[id,o]of [["api",API],["binding",B]]){ck(id+"-current-source",o.source_origin===C.source_core);ck(id+"-original-audit",o.audit_origin===C.audit_core);ck(id+"-source-pin",pin(S,o.source)&&o.source.path===refs.source.path);ck(id+"-audit-pin",pin(A,o.audit)&&o.audit.path===refs.original_audit.path);ck(id+"-all-endpoints",eq(o.endpoints,endpoints));
  for(const k of Object.keys(maps))ck(id+"-complete-"+k,eq(Object.keys(o[k]).sort(),endpoints.slice().sort())&&endpoints.every(n=>o[k][n]===maps[k][n]));
  ck(id+"-numeric-imported5",o.explicit_imported_types===5);ck(id+"-all-callers",endpoints.every(n=>eq(o.argument_order[n],G.argument_order[n])&&o.explicit_argument_counts[n]===G.explicit_argument_counts[n]));
 }
 ck("current-binding-core",B.reviewed_commit===C.source_core&&B.core_tree===C.source_tree&&B.core_parent===I.actual_core.parents[0].sha);
 if(I.actual_binding){ck("actual-binding-parent",I.actual_binding.sha===C.binding&&eq(I.actual_binding.parents.map(x=>x.sha),[C.source_core]));}
 const BP=I.actual_binding_path;let bp=I.actual_binding.tree.sha;
 for(let n=0;n<BP.chain.length;n++){const e=BP.chain[n];ck("actual-binding-path-"+n,e.parent_tree===bp&&BP.trees[bp].tree.some(x=>eq(x,e.entry)));bp=e.entry.sha;}
 ck("actual-binding-subtree",BP.subtree.sha===bp&&!BP.subtree.truncated&&BP.subtree.tree.filter(x=>x.type==="blob").length===5);
 ck("binding-preserves-core-files",M.subtree.tree.filter(e=>e.type==="blob").every(e=>BP.subtree.tree.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size)));
 for(const id of ["api","binding"]){const r=refs[id];ck("actual-bound-leaf-"+id,BP.subtree.tree.some(e=>e.path===r.path.slice(C.prefix.length+1)&&e.sha===r.git_blob&&e.size===r.bytes&&e.mode==="100644"&&e.type==="blob"));}
 ck("actual-author-final",I.actual_author_final.sha===C.author_final&&eq(I.actual_author_final.parents.map(x=>x.sha),[I.actual_author_document_commit.sha]));
 ck("actual-author-lineage",eq(I.actual_author_document_commit.parents.map(x=>x.sha),[C.binding]));
 const AP=I.actual_author_path;let ap=I.actual_author_final.tree.sha;
 for(let n=0;n<AP.chain.length;n++){const e=AP.chain[n];ck("actual-author-path-"+n,e.parent_tree===ap&&AP.trees[ap].tree.some(x=>eq(x,e.entry)));ap=e.entry.sha;}
 ck("actual-author-subtree",AP.subtree.sha===ap&&!AP.subtree.truncated&&AP.subtree.tree.filter(x=>x.type==="blob").length===14);
 ck("author-preserves-current-five",BP.subtree.tree.filter(e=>e.type==="blob").every(e=>AP.subtree.tree.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size)));
 for(const id of ["author_report","author_receipt"]){const r=refs[id];ck("actual-author-document-"+id,AP.subtree.tree.some(e=>e.path===r.path.slice(C.prefix.length+1)&&e.sha===r.git_blob&&e.size===r.bytes&&e.mode==="100644"));}
 const AR=J("author_report");ck("author-report-current-attribution",AR.source_origin===C.source_core&&AR.audit_origin===C.audit_core&&AR.checks_passed===165&&AR.checks_failed===0&&AR.independent_review===false);
 return{schema:"p196-native117-measured-high-second-source-api-checks-v1",source_commit:C.source_core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows,source_binding_present:true,module:C.module,endpoints,...maps,raw_type_pins:typePins,full_type_pins:fullPins,argument_order:G.argument_order,explicit_argument_counts:G.explicit_argument_counts,unchanged_headers:40,unchanged_other_declarations:39,unchanged_public_proofs:5,byte_delta:249,diagnostics_executed:0,native_acceptance:false};
};
