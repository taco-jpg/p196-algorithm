"use strict";
module.exports=function checkSource(input,H){
 const rows=[],ck=(id,p)=>rows.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const refs=Object.fromEntries(input.references.map(r=>[r.role,r]));
 const txt=r=>refs[r].text,js=r=>JSON.parse(txt(r)),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const cfg=input.config,src=txt("source"),aud=txt("audit"),api=js("api"),binding=js("binding"),deps=js("dependencies"),construction=js("construction"),ep=cfg.endpoint,short=ep.split(".").pop();
 const extract=(s,token)=>{const p=s.indexOf(token);if(p<0||s.indexOf(token,p+token.length)!==-1)throw Error("Nonunique declaration "+token);const e=s.indexOf(":= by",p+token.length);if(e<0)throw Error("Missing proof");return s.slice(p+token.length,e);};
 const raw=extract(src,"theorem "+short),araw=extract(aud,"\nexample");
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 const printCommands=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
 const fields=(s,token,end)=>{const p=s.indexOf(token),e=s.indexOf(end,p+token.length);if(p<0||e<0)throw Error("Missing constructor frame");return s.slice(p+token.length,e).split(",").map(x=>x.trim());};
 const obtained=fields(src,"obtain ⟨","⟩ :=");
 const last=s=>s.slice(s.lastIndexOf("  exact ⟨"));
 const returned=fields(last(src),"exact ⟨","⟩");
 const oldReturned=fields(last(txt("frontier_source")),"exact ⟨","⟩");
 const parent=deps.modules[0],bound=deps.modules[1],parentApi=js("frontier_api"),boundApi=js("seventeen_api");
 const parentRaw=extract(txt("frontier_source"),"theorem "+parent.endpoint.split(".").pop());
 const boundRaw=extract(txt("seventeen_source"),"theorem "+bound.endpoint.split(".").pop());
 ck("input-schema",input.schema==="p196-five-exit-independent-inputs-v1");
 ck("reference-roles-unique",Object.keys(refs).length===input.references.length);
 for(const r of input.references){ck("complete-body-pin:"+r.role,pin(H(r.text),r));ck("immutable-origin:"+r.role,/^[0-9a-f]{40}$/.test(r.commit)&&r.path.startsWith("research/checkpoints/"));}
 ck("actual-source-commit",input.actual_source_commit.sha===cfg.source_core&&input.actual_source_commit.tree.sha===cfg.source_tree);
 ck("actual-binding-commit",input.actual_binding_commit.sha===cfg.binding&&input.actual_binding_commit.tree.sha===cfg.binding_tree);
 ck("binding-sole-current-parent",eq(input.actual_binding_commit.parents.map(p=>p.sha),[cfg.source_core]));
 ck("core-current-parent-set",eq(input.actual_source_commit.parents.map(p=>p.sha),["5b7c4577fea50a48d32af18cc5132f3003e8247d","ab003bb8126db2f5aa146fc28f20fffa6827c9e6"]));
 ck("core-eight-leaves",input.actual_core_subtree.truncated===false&&input.actual_core_subtree.tree.filter(x=>x.type==="blob").length===8);
 for(const [path,p]of Object.entries(binding.whole_core_files)){const r=input.references.find(r=>r.commit===cfg.source_core&&r.path===cfg.prefix+"/"+path),e=input.actual_core_subtree.tree.find(e=>e.path===path);ck("core-whole-file:"+path,!!r&&pin(r,p));ck("actual-core-leaf:"+path,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===p.git_blob&&e.size===p.bytes);}
 for(const f of js("manifest").files){const r=input.references.find(r=>r.path===cfg.prefix+"/"+f.name&&r.commit===cfg.source_core);ck("core-manifest:"+f.name,!!r&&pin(r,f));}
 for(const k of ["reviewed_commit","source_origin","source_commit","source_origin_commit"])ck("current-source-string:"+k,api[k]===cfg.source_core);
 for(const k of ["audit_origin","audit_commit","audit_origin_commit"])ck("current-audit-string:"+k,api[k]===cfg.source_core);
 ck("binding-source-tree",binding.source_origin===cfg.source_core&&binding.source_tree===cfg.source_tree);
 ck("binding-audit-origin",binding.audit_origin===cfg.source_core);
 for(const role of ["source","audit"]){ck("api-full-origin:"+role,api[role].commit===cfg.source_core&&api[role].path===refs[role].path&&pin(api[role],refs[role]));ck("binding-full-origin:"+role,binding[role].commit===cfg.source_core&&binding[role].path===refs[role].path&&pin(binding[role],refs[role]));}
 ck("exact-two-imports",eq(imports(src),deps.modules.map(d=>d.module))&&eq(imports(src),api.direct_imports));
 ck("audit-single-import",eq(imports(aud),[cfg.module]));
 ck("one-public-theorem",[...src.matchAll(/^theorem /gm)].length===1);
 ck("one-explicit-audit",[...aud.matchAll(/^example/gm)].length===1);
 ck("single-source-print",eq(printCommands(src),[ep]));
 ck("single-audit-print",eq(printCommands(aud),[ep]));
 for(const [role,s]of [["source",src],["audit",aud]]){ck("no-placeholders:"+role,!/\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by)\b/.test(s.replace(/^#print axioms.*$/gm,"")));ck("strict-options:"+role,s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));ck("no-unavailable-by-contra:"+role,!/\bby_contra\b/.test(s));}
 ck("raw3338",H(raw).bytes===3338);
 ck("trimmed3332",H(raw.trim()).bytes===3332);
 ck("audit-raw-exact",raw===araw);
 ck("parent-raw3326",H(parentRaw).bytes===3326);
 ck("single-appended-conjunction",raw===parentRaw.replace("∧ a+b ≤ 1 ","∧ a+b ≤ 1 ∧ a ≤ c "));
 ck("reverse-single-conjunction",raw.replace("∧ a+b ≤ 1 ∧ a ≤ c ","∧ a+b ≤ 1 ")===parentRaw);
 ck("conjunction-occurs-once",raw.split("∧ a+b ≤ 1 ∧ a ≤ c ").length===2&&parentRaw.split("∧ a+b ≤ 1 ").length===2);
 ck("type-byte-delta12",H(raw).bytes-H(parentRaw).bytes===12);
 const maps={raw_public_types:raw,raw_expanded_types:araw,full_public_types:raw.trim(),full_expanded_types:araw.trim()};
 for(const [key,value]of Object.entries(maps)){ck("api-map:"+key,eq(api[key],{[ep]:value}));ck("binding-map:"+key,eq(binding[key],{[ep]:value}));}
 ck("endpoint-and-numeric-count",eq(api.endpoints,[ep])&&api.explicit_imported_types===1&&api.full_type_count===1&&api.full_endpoint_count===1&&binding.explicit_imported_types===1);
 const args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 ck("exact-nine-callers",eq(api.argument_order,{[ep]:args})&&eq(api.explicit_argument_counts,{[ep]:9})&&eq(binding.argument_order,api.argument_order));
 ck("literal-audit-call",aud.includes("  exact "+ep+" "+args.join(" ")+"\n"));
 ck("raw-type-pin",pin(api.raw_type_pins[ep],H(raw)));
 ck("full-type-pin",pin(api.full_type_pins[ep],H(raw.trim())));
 ck("all53-parent-constructor-fields",oldReturned.length===53&&eq(obtained,oldReturned));
 ck("all53-returned-plus-hac",returned.length===54&&eq(returned.slice(0,-1),obtained)&&returned.at(-1)==="hac");
 ck("construction-field-list",eq(construction.preserved_constructor_fields,oldReturned)&&construction.constructor_field_count===53);
 ck("construction-original-type",construction.original_raw_type===parentRaw);
 ck("construction-current-type",construction.current_raw_type===raw);
 ck("construction-proof-exact",src.includes(":= by\n"+construction.proof));
 ck("same-parent-call",src.includes(parent.endpoint.split(".").slice(-2).join(".")+"\n      k W d hcanon hW h0 h1 h2 h3"));
 ck("same-oldest-canonical-call",src.includes(bound.endpoint.split(".").slice(-2).join(".")+"\n        (k-4) L s hcanS (by omega) hcols.1 (by omega) (by omega)"));
 ck("width-seven-retained",raw.includes("7 ≤ L ∧ L+1 = W ∧ L = W-1"));
 ck("same-oldest-clock",raw.includes("Canonical (orbit 196 (k-4)) s L"));
 ck("oldest-admissible",raw.includes("Admissible L (columnSum s L)"));
 ck("all-four-column-joins",raw.split("nextColumns (columnSum ").length-1===4);
 ck("all-four-canonical-witnesses",raw.split("Canonical (orbit 196 (k-").length-1===4);
 ck("all-three-NG-widths",["p","q","r"].every(v=>raw.includes("nextWidth (columnSum "+v+" W) W = W")));
 ck("oldest-growing-width",raw.includes("nextWidth (columnSum s L) L = W")&&raw.includes("carry (columnSum s L) L = 1"));
 ck("all-clock-inequalities",raw.includes("0 < k ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3")&&raw.includes("k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3"));
 ck("width7-and8-boundaries",raw.includes("(L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t)"));
 ck("same-prefix-and-bit-budget",raw.includes("[10,4+9*a,7+9*b,8+9*c]")&&raw.includes("a+b ≤ 1 ∧ a ≤ c"));
 ck("a-zero-case-explicit",src.includes("by_cases ha0 : a = 0\n    · omega"));
 ck("a-one-b-zero-derived",src.includes("have ha1 : a = 1 := by omega\n    have hb0 : b = 0 := by omega"));
 ck("same-prefix-projections",src.includes("have hcols := hpreS\n    simp only [List.cons.injEq,and_true] at hcols")&&["hs1 := hcols.2.1","hs2 := hcols.2.2.1","hs3 := hcols.2.2.2"].every(s=>src.includes(s)));
 ck("remaining-five-documentary-set",eq(construction.remaining_prefixes,[[10,4,7,8],[10,4,7,17],[10,4,16,8],[10,4,16,17],[10,13,7,17]]));
 ck("single-removed-prefix",eq(construction.excluded_prefix,[10,13,7,8]));
 for(const [d,stem]of [[parent,"frontier"],[bound,"seventeen"]]){
  for(const kind of ["source","audit","api","genuine"]){const r=refs[stem+"_"+kind];ck("supplier-full-pin:"+stem+":"+kind,d[kind].commit===r.commit&&d[kind].path===r.path&&pin(d[kind],r));}
  const a=js(stem+"_api"),g=js(stem+"_genuine");
  ck("supplier-current-genuine:"+stem,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.reviewed_commit===d.source.commit&&g.source_origin===d.source.commit&&g.audit_origin===d.audit.commit&&g.native_acceptance===false);
  for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"]){ck("supplier-api-genuine-map:"+stem+":"+key,eq(a[key],g[key]));}
  ck("supplier-consumed-raw:"+stem,d.raw_public_type===a.raw_public_types[d.endpoint]&&d.raw_audit_type===a.raw_expanded_types[d.endpoint]&&d.full_public_type===a.full_public_types[d.endpoint]);
  ck("supplier-consumed-callers:"+stem,eq(d.argument_order,a.argument_order[d.endpoint])&&d.explicit_arguments===a.explicit_argument_counts[d.endpoint]);
 }
 ck("strong-bound-raw213",H(boundRaw).bytes===213&&boundRaw===boundApi.raw_public_types[bound.endpoint]&&boundRaw.includes("17 ≤ columnSum d W 3"));
 ck("frontier-raw-bound",parentRaw===parentApi.raw_public_types[parent.endpoint]);
 ck("new-packet-source-only",api.native_acceptance===false&&binding.native_acceptance===false&&deps.native_acceptance===false&&js("status").native_acceptance===false);
 ck("root-source-author-disclosed",js("provenance").source_author==="Root95 /root"&&js("status").source_author==="Root95 /root");
 ck("no-global-closure-claim",src.includes("The five remaining prefixes are not claimed to be a closed return family.")&&js("status").p196_resolved===false);

 ck("actual-author-final",input.actual_author_final_commit.sha===cfg.author_final&&input.actual_author_final_commit.tree.sha===cfg.author_final_tree);
 ck("author-final-sole-author-parent",eq(input.actual_author_final_commit.parents.map(p=>p.sha),[input.actual_author_commit.sha]));
 ck("author-sole-binding-parent",eq(input.actual_author_commit.parents.map(p=>p.sha),[cfg.binding]));
 const receipt=js("author_receipt"),author=js("author_report"),leaves=input.actual_author_final_subtree.tree;
 ck("author-report-current-pins",author.source_commit===cfg.source_core&&author.binding_commit===cfg.binding&&pin(author.source,refs.source)&&pin(author.audit,refs.audit)&&author.checks_passed===88&&author.checks_failed===0);
 ck("author-receipt-current-identity",receipt.source_commit===cfg.source_core&&receipt.binding_commit===cfg.binding&&receipt.author_commit===input.actual_author_commit.sha&&receipt.returned_cjs_checks===88&&receipt.returned_cjs_failed===0);
 ck("current-status-still-native-pending",js("current_status").actual_source_commit===cfg.source_core&&js("current_status").source_binding_pending===false&&js("current_status").native_acceptance===false);
 const current=[...receipt.current_files,{path:refs.author_receipt.path,bytes:refs.author_receipt.bytes,git_blob:refs.author_receipt.git_blob}];
 ck("author-final-19-current-leaves",current.length===19&&leaves.filter(e=>e.type==="blob").length===19&&input.actual_author_final_subtree.truncated===false);
 for(const f of current){const e=leaves.find(e=>e.path===f.path.slice(cfg.prefix.length+1));ck("actual-author-final-leaf:"+f.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.size===f.bytes&&e.sha===f.git_blob);}
 return {schema:"p196-five-exit-independent-source-checks-v1",checks:rows,checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,evidence:{raw_type_bytes:H(raw).bytes,trimmed_type_bytes:H(raw.trim()).bytes,old_raw_type_bytes:H(parentRaw).bytes,type_delta_bytes:H(raw).bytes-H(parentRaw).bytes,old_constructor_fields:oldReturned,new_constructor_fields:returned,source_axiom_commands:printCommands(src),audit_axiom_commands:printCommands(aud)},operations:{native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_reads:0,old_suites:0,author_suite_replays:0}};
};