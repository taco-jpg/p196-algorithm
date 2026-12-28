"use strict";
module.exports=function checkSource(input,H){
 const rows=[],refs=Object.fromEntries(input.references.map(r=>[r.role,r]));
 const ck=(id,pass)=>rows.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const get=r=>{if(!refs[r])throw Error("Missing complete ref "+r);return refs[r];};
 const txt=r=>get(r).text,js=r=>JSON.parse(txt(r));
 const current=input.config.current,api=js("current_api"),oldApi=js("api"),src=txt("current_source"),old=txt("source"),audit=txt("audit"),delta=js("repair_delta"),deps=js("dependencies"),prov=js("provenance"),binding=js("current_binding");
 ck("input-schema",input.schema==="p196-ten-four-seven-eight-eleven-independent-inputs-v1");
 ck("unique-reference-roles",Object.keys(refs).length===input.references.length);
 for(const r of input.references){ck("whole-pin:"+r.role,pin(H(r.text),r));ck("immutable-locator:"+r.role,/^[a-f0-9]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));}
 ck("actual-source-commit",input.actual_source_commit.sha===current.source_core&&input.actual_source_commit.tree.sha===current.source_tree);
 ck("source-parent-original-author-final",input.actual_source_commit.parents.length===1&&input.actual_source_commit.parents[0].sha===input.config.author_final);
 ck("actual-current-author-final",input.actual_author_final_commit.sha===current.author_final&&input.actual_author_final_commit.tree.sha===current.final_tree);
 ck("current-source-pin",pin(get("current_source"),current.source_pin));
 ck("source-origin-alias",api.source_origin===current.source_core&&binding.source_origin===current.source_core&&binding.source_core===current.source_core);
 ck("original-audit-alias",api.audit_origin===input.config.source_core&&binding.audit_origin===input.config.source_core);
 ck("binding-current-tree",binding.source_tree===current.source_tree);
 ck("api-source-path",api.source.path===get("current_source").path&&pin(api.source,get("current_source")));
 ck("api-original-audit-path",api.audit.path===get("audit").path&&pin(api.audit,get("audit")));
 ck("source-native-pending",api.native_acceptance===false&&binding.native_acceptance===false&&src.includes("SOURCE_ONLY_UNCOMPILED"));
 ck("one-exact-repair-frame",delta.frames.length===1&&delta.byte_delta===-10);
 const frame=delta.frames[0];
 const expectedOld="  have hl2 : carry p 2 = 1 := by\n    change (p 1+carry p 1)/10 = 1\n    rw [hp1,hl1]\n    omega\n";
 const expectedNew=expectedOld.replace("    omega\n","");
 ck("exact-reviewed-tactic-frame",frame.old===expectedOld&&frame.new===expectedNew&&frame.occurrences===1);
 ck("unique-before-window",old.split(frame.old).length===2);
 ck("complete-forward",old.replace(frame.old,frame.new)===src);
 ck("complete-inverse",src.split(frame.new).length===2&&src.replace(frame.new,frame.old)===old);
 ck("ten-byte-deletion",get("current_source").bytes===get("source").bytes-10);
 ck("original-audit-literal",delta.original_audit.commit===get("audit").commit&&delta.original_audit.path===get("audit").path&&pin(delta.original_audit,get("audit")));
 function names(s){return [...s.matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);}
 function decl(s,name){const m=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m").exec(s);if(!m)throw Error("Missing declaration "+name);const end=s.indexOf("\n\n",m.index);return s.slice(m.index,end<0?s.length:end);}
 const ns=names(src),oldNames=names(old);
 ck("31-declaration-order",ns.length===31&&eq(ns,oldNames));
 let unchanged=0;
 for(const name of ns){const a=decl(src,name),b=decl(old,name);ck("header-literal:"+name,a.slice(0,a.indexOf(":="))===b.slice(0,b.indexOf(":=")));if(name!==frame.declaration){unchanged++;ck("other-body-literal:"+name,a===b);}}
 ck("30-other-declarations",unchanged===30);
 ck("22-literal-donor-declarations",prov.literal_helpers.length===22);
 for(const d of prov.literal_helpers){const a=decl(src,d.name),b=decl(txt("task44_source"),d.name);ck("donor-whole:"+d.name,a===b);ck("donor-pin:"+d.name,pin(H(a),d.pin));}
 ck("seven-new-private-two-public",prov.new_private_declarations.length===7&&prov.new_public_declarations.length===2);
 ck("import-list-exact",eq(src.match(/^import .+$/gm),deps.direct_imports.map(x=>"import "+x))&&eq(src.match(/^import .+$/gm),old.match(/^import .+$/gm)));
 ck("options-literal",eq(src.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)));
 ck("no-admission-bypass",!/\b(?:sorry|admit|native_decide|run_tac|by_contra|norm_num)\b|^#eval|^#reduce|^\s*(?:axiom|unsafe|opaque)\s|^import Mathlib/m.test(src));
 ck("two-endpoint-numeric-contract",api.explicit_imported_types===2&&api.endpoints.length===2);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","source_axiom_commands","audit_axiom_commands"])ck("api-literal:"+k,eq(api[k],oldApi[k]));
 const callers={};
 for(const ep of api.endpoints){
  const n=ep.split(".").at(-1),d=decl(src,n),head="theorem "+n,raw=d.slice(head.length,d.indexOf(":=")),ex="example"+api.raw_expanded_types[ep]+":=";
  ck("raw-source:"+n,raw===api.raw_public_types[ep]);
  ck("raw-expanded-audit:"+n,audit.includes(ex));
  ck("trimmed-source:"+n,raw.trim()===api.full_public_types[ep]);
  ck("trimmed-audit:"+n,api.raw_expanded_types[ep].trim()===api.full_expanded_types[ep]);
  ck("source-audit-full-type-equality:"+n,raw===api.raw_expanded_types[ep]);
  const needle="exact "+ep+" ",at=audit.indexOf(needle),line=audit.slice(at+needle.length).split("\n")[0].trim(),args=line.split(/\s+/);callers[ep]=args;
  ck("11-exact-callers:"+n,at>=0&&args.length===11&&eq(args,api.argument_order[ep])&&api.explicit_argument_counts[ep]===11);
  ck("both-prints:"+n,src.includes("#print axioms "+ep)&&audit.includes("#print axioms "+ep));
  ck("public-proof-literal:"+n,decl(src,n)===decl(old,n));
 }
 const [e0,e1]=api.endpoints;
 ck("raw-type-byte-lengths",H(api.raw_public_types[e0]).bytes===1789&&H(api.raw_public_types[e1]).bytes===4643);
 ck("literal-full-parent-prefix",api.raw_public_types[e1].startsWith(api.raw_public_types[e0])&&H(api.raw_public_types[e1]).bytes-H(api.raw_public_types[e0]).bytes===2854);
 ck("two-source-print-commands",(src.match(/^#print axioms /gm)||[]).length===2);
 ck("two-audit-print-commands",(audit.match(/^#print axioms /gm)||[]).length===2);
 for(const d of deps.consumed){
  const s=txt(d.role+"_source"),a=txt(d.role+"_audit"),r=js(d.role+"_genuine"),n=d.endpoint.split(".").at(-1),body=decl(s,n),head="theorem "+n,raw=body.slice(head.length,body.indexOf(":="));
  ck(d.role+":whole-source-origin",get(d.role+"_source").commit===d.source.commit&&pin(get(d.role+"_source"),d.source));
  ck(d.role+":whole-audit-origin",get(d.role+"_audit").commit===d.audit.commit&&pin(get(d.role+"_audit"),d.audit));
  ck(d.role+":current-genuine-origins",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.source_origin===d.source.commit&&r.audit_origin===d.audit.commit);
  ck(d.role+":full-consumed-type",raw===d.raw_public_type&&r.raw_public_types[d.endpoint]===raw&&a.includes("example"+d.raw_expanded_type+":="));
  ck(d.role+":full-caller-order",eq(r.argument_order[d.endpoint],d.argument_order));
  ck(d.role+":native-stays-pending",r.native_acceptance===false&&d.native_acceptance===false&&d.supplier_suite_replayed===false);
 }
 const sem=[
 ["ng-cell-formula","x = 14+j ∧ l = 1 ∧ h = j"],
 ["g-cell-wrap-and-quotient","x = 6+3*j+9*b ∧ (x+a)/10 = b ∧"],
 ["g-j1-correlations","(j = 1 → a ≤ b ∧ t ≤ b)"],
 ["g-four-bit-cases","rcases hjCases with rfl | rfl <;>\n    rcases haCases with rfl | rfl <;>\n    rcases hbCases with rfl | rfl"],
 ["ng-prefix","[p 0,p 1,p 2,p 3] = [5,2,3,14+j]"],
 ["ng-low","= [0,0,0,0,1]"],
 ["ng-high","[0,0,0,1,j]"],
 ["q-prefix","[p 0,p 1,p 2,p 3] = [2,11,1,7]"],
 ["q-low","= [0,0,1,0,0]"],
 ["q-j-preserved","[0,1,0,0,j]"],
 ["g-prefix","[p 0,p 1,p 2,p 3] = [9,14,2+9*a,6+3*j+9*b]"],
 ["g-low","= [0,0,1,a,b]"],
 ["g-high","[1,1,a,b,t]"],
 ["g-width-small-cases","have hcases : L = 4 ∨ L = 5 ∨ L = 6 := by omega"],
 ["g-boundary7","(L = 7 → b = j ∧ t = a)"],
 ["g-boundary8","(L = 8 → t = b)"],
 ["g-parity-same-array","have hcentral := ha.2.2.2.2 3 (by omega) (by omega)"],
 ["q-actual-clock","actual_predecessor (k-1) W p hkP hcanP hW"],
 ["r-actual-clock","actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"],
 ["q-width-before-subst","have hJW : J = W := by simpa only [nextWidth,if_pos hngQ] using hnextQ\n  subst J"],
 ["r-width-before-subst","have hMW : M = W := by simpa only [nextWidth,if_pos hngR] using hnextR\n  subst M"],
 ["r-e1-profile","incoming_two_eleven_one_family_profile (columnSum r M) M 1 haR hM (by decide)"],
 ["task44-same-r","(((k-1)-1)-1) W r 1 (by decide) hcanR hW"],
 ["task49-same-s","((((k-1)-1)-1)-1) (W-1) s b 1 c hb (by decide) hc"],
 ["r-width8-carry-overlap","have hi : W-4 = 4 := by omega\n      rw [hi] at hh4"],
 ["s-return-prefix","[10,4,6+9*b,7+9*c]"],
 ["s-low-vector","[0,1,0,b,c]"],
 ["s-high-vector","[1,0,b,c,t]"],
 ["s-width9-overlap","have hi : (W-1)-4 = 4 := by omega\n    rw [hi] at hh4"],
 ["s-boundary-proof","exact hh4.symm.trans hl4"],
 ["strict-q-clock","have hstrictQ := positive_pred_strict (k-1) hkP"],
 ["strict-r-clock","have hstrictR := positive_pred_strict ((k-1)-1) hkQ"],
 ["oldest-s-clocks-returned","hcanR,haR,hngR,hnextR,hjoinR,hpreR,hlowR,hhighR,hkR,hstrictS"],
 ["full-growing-arm-returned","exact Or.inr ⟨hplus,hg,hL7,a,b,t,ha,hb,ht,hpre,hlow,hhigh,hj1,h7,h8⟩"],
 ["same-parent-case-returned","refine ⟨hk,hstrictP,p,L,hcanP,haP,hL,hnextP,hjoinP,hcases,?_⟩"]
 ];
 for(const [id,s] of sem)ck("semantic-source-anchor:"+id,src.includes(s));
 ck("one-supplier-fixed-goal-obligation",txt("task44_source").split(expectedOld).length===2);
 const status=js("current_status");
 ck("supplier-obligation-disclosed",status.supplier_qualification.matching_private_frame===expectedOld&&status.supplier_qualification.occurrences===1&&status.supplier_qualification.supplier_changed===false);
 ck("own-correction-disclosed",js("current_author_report").reviewer_observation.includes("Native117")&&js("current_author_report").byte_delta===-10);
 ck("author-diagnostics-not-replayed",prov.old_scalar_or_author_suites_replayed===false&&status.old_scalar_and_author_suites_replayed===false);
 ck("18-substantive-findings",input.findings.length===18);
 const failures=rows.filter(r=>!r.pass);
 return {schema:"p196-whole-source-api-check-results-v1",checks_passed:rows.length-failures.length,checks_failed:failures.length,checks:rows.length,failures,results:rows,source_commit:current.source_core,audit_origin:get("audit").commit,audit_callers:callers,qualification:"Fresh whole-source/API and exact-binding review checks; manual mathematical findings are separate. No Lean, enumeration, old author/scalar suite or original operation."};
};
