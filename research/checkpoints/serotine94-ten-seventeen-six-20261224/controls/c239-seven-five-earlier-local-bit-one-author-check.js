(function(P,U){
 const C=P.conservation,S=P.source.raw,A=P.audit.raw,checks=[],by=new Map(P.context.map(r=>[r.module,r]));
 const ck=(name,pass)=>checks.push({name,pass:!!pass}),N=s=>s.replace(/\s+/g," ").trim();
 const I=(s,p)=>U.git(s)===p.blob&&U.bytes(s)===p.bytes&&U.sha256(s)===p.sha256;
 function args(h){let i=h.indexOf("("),out=[];while(i>=0&&i<h.length){while(/\s/.test(h[i]||""))i++;if(h[i]!=="(")break;let st=++i,d=1;while(d&&i<h.length){if(h[i]==="(")d++;else if(h[i]===")")d--;i++;}const b=h.slice(st,i-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}return out;}
 function tuple(s,p,e,last=false){const i=last?s.lastIndexOf(p):s.indexOf(p),j=s.indexOf(e,i+p.length);return s.slice(i+p.length,j).split(",").map(x=>x.trim()).filter(Boolean);}
 ck("source identity",I(S,P.source.pin));ck("audit identity",I(A,P.audit.pin));
 ck("full readbacks",P.source.status==="FULL_READBACK_EXACT"&&P.audit.status==="FULL_READBACK_EXACT");
 ck("two complete endpoints",[...S.matchAll(/^theorem /gm)].length===2&&[...A.matchAll(/^example /gm)].length===2&&[...A.matchAll(/^#print axioms /gm)].length===2);
 ck("full27 plus10",U.eq(P.interfaces.map(x=>x.explicit_inputs),[27,10]));
 for(const e of P.interfaces){
 ck(e.short_name+" source header",S.includes(e.complete_source_header+" := by"));
 ck(e.short_name+" audit header",A.includes(e.complete_audit_header+" :="));
 ck(e.short_name+" type",N(e.complete_source_header.slice(e.complete_source_header.indexOf("(")))===N(e.complete_audit_header.slice(e.complete_audit_header.indexOf("("))));
 ck(e.short_name+" ordered inputs",U.eq(args(e.complete_source_header),e.ordered_inputs)&&e.explicit_inputs===e.ordered_inputs.length);
 ck(e.short_name+" application",N(A).includes(e.short_name+" "+e.ordered_inputs.join(" ")));
 ck(e.short_name+" query",A.includes("#print axioms "+e.name));
 }
 ck("default source options",U.eq([...S.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
 ck("default audit options",U.eq([...A.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
 ck("no escapes",!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^axiom |set_option (maxHeartbeats|maxRecDepth)/m.test(S+A));
 ck("source construction",S===C.source_construction.exact_order.map(k=>C.source_construction.parts[k]).join(""));
 ck("audit construction",A===C.source_construction.parts.audit);

 let d=C.actual_definition_extension.old_definition;
 for(const op of C.actual_definition_extension.operations){ck("definition span "+op.start,d.slice(op.start,op.start+op.old.length)===op.old&&U.bytes(op.old)===op.old_bytes&&U.bytes(op.new)===op.new_bytes&&U.sha256(op.old)===op.old_sha256&&U.sha256(op.new)===op.new_sha256);d=d.slice(0,op.start)+op.new+d.slice(op.start+op.old.length);}
 ck("three edit result",C.actual_definition_extension.operations.length===3&&d===C.actual_definition_extension.new_definition&&S.includes(d));
 for(const op of [...C.actual_definition_extension.operations].reverse()){if(d.slice(op.start,op.start+op.new.length)!==op.new)throw Error("inverse");d=d.slice(0,op.start)+op.old+d.slice(op.start+op.new.length);}
 ck("complete definition inverse",d===C.actual_definition_extension.old_definition&&by.get("P196.Direct196Nongrowth.FourFourteenFifteenReflectedThirdThirteenPorts").complete_text.includes(d));
 let head=C.actual_full10_header.old;for(const op of C.actual_full10_header.operations)head=head.replace(op.old,op.new);
 ck("unchanged full10 caller",head===P.interfaces[1].complete_source_header);
 const T=C.same_history,part=C.source_construction.parts,old=tuple(part.actual,"  obtain ⟨","⟩ := keep"),end=tuple(part.actual,"  exact ⟨","⟩",true);
 ck("old19 tuple",old.length===19&&U.eq(old,T.old_parent_fields));ck("new20 tuple",end.length===20&&U.eq(end,T.new_fields));
 ck("whole parent and old18 tail",end[0]==="data"&&U.eq(end.slice(1,19),old.slice(1))&&end[19]==="more");
 ck("guarded28 tuple",U.eq(["widthData",...tuple(part.actual,"    exact ⟨widthData,","⟩")],T.guarded_fields)&&T.guarded_fields.length===28);
 ck("generic20 tuple",U.eq(tuple(part.generic,"  exact ⟨","⟩",true),T.generic_fields)&&T.generic_fields.length===20);
 ck("old local-zero guard",S.includes("(carry v (LV - 2) = 0 → 13 ≤ K)"));
 ck("new conclusion-only local-one guard",part.actual_definition.includes("(carry v (LV - 2) = 1 →"));
 ck("five private helpers",U.eq([...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["bit_one","eight_predecessor_clocks","bit_cases","fourth_target_fit","seven_actual_clock"]));
 ck("no public omega",!part.generic.includes("omega")&&!part.actual.includes("omega"));
 for(const r of C.literal_reuse)ck("literal "+r.label,I(P.literal_donor.raw,r.source)&&P.literal_donor.raw.includes(r.raw)&&S.includes(r.raw)&&U.bytes(r.raw)===r.bytes&&U.sha256(r.raw)===r.sha256);
 ck("five new choices",(S.match(/:=\n      canonical_exists/g)||[]).length===5);
 ck("five physical maps",(S.match(/:= physical_step_of_orbit/g)||[]).length===5);
 ck("five qualified admissibilities",(S.match(/NormalizationBridge\.canonical_admissible/g)||[]).length===5);
 ck("no repeated a b c choice",!S.includes("obtain ⟨a, LA, canA⟩")&&!S.includes("obtain ⟨b, LB, canB⟩")&&!S.includes("obtain ⟨c, LC, canC⟩"));
 ck("same upper and clock",S.includes("have upper : 2 * LU ≤ K + 7 := parent.2.2.1.2")&&S.includes("seven_actual_clock K LA LU widthA widthAU upper"));
 ck("map3 fit and orientation",S.includes("(au.2 3 (fourth_target_fit LA LU fitA widthAU)).symm.trans uFourth"));
 ck("correct high2 bit",S.includes("carry c (LC - 2) = carry c 3")&&!S.includes("carry c (LC - 3) = carry c 3"));
 ck("both final rows",S.includes("(carry c 3 = 0 ∧ Prefix c LC 16 10 7 ∧ Prefix h LH 10 9 2)")&&S.includes("(carry c 3 = 1 ∧ Prefix c LC 16 10 16 ∧ Prefix h LH 10 9 3)"));

 ck("all context identities",P.context.every(r=>I(r.complete_text,r.pin)));
 ck("exact51 unique modules",P.context.length===51&&by.size===51);
 ck("all40 parent records literal",C.context.whole_parent_records.length===40&&C.context.whole_parent_records.every(r=>U.eq(r,by.get(r.module))));
 const E=[],X=[];for(const r of P.context){const im=[...r.complete_text.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1].trim());if(!U.eq(im,r.direct_imports))throw Error("imports");for(const to of im)(to==="Std"?X:E).push({from:r.module,to});}
 ck("exact85 edges plusStd",E.length===85&&U.eq(E,P.graph.edges)&&U.eq(X,P.graph.external_edges));
 ck("all import targets available",E.every(e=>by.has(e.from)&&by.has(e.to)));
 ck("topological graph",E.every(e=>P.graph.nodes.indexOf(e.to)<P.graph.nodes.indexOf(e.from)));
 ck("six direct imports",by.get(P.module).direct_imports.length===6&&P.graph.root===P.module);
 for(const a of P.called_apis)ck("whole API "+a.name,by.get(a.module).complete_text.includes(a.complete_header+" :=")&&U.eq(by.get(a.module).pin,a.source)&&U.eq(args(a.complete_header),a.ordered_inputs));
 ck("nine input signatures",U.eq(P.called_apis.map(a=>a.explicit_inputs),[20,8,24,25,4,2,3,8,4]));
 ck("all imported definitions",P.called_definitions.length===14&&P.called_definitions.every(d=>by.get(d.module).complete_text.includes(d.complete_definition)&&U.eq(by.get(d.module).pin,d.source)));
 ck("all new definitions",Object.values(P.definitions).length===3&&Object.values(P.definitions).every(d=>S.includes(d)));
 const O=C.explicit_lookup_overlay,R=by.get(O.module);
 ck("explicit0faa9ba overlay",O.baseline_lookup_record.pin.blob==="0faa2c0062ea3629950652f68ad6715718769930"&&R.pin.blob==="9ba484550455f9bad6acc66257e37eed9ff2cc8c"&&R.complete_text===O.selected_record.complete_text);
 ck("overlay imports and audit unchanged",U.eq(O.baseline_lookup_record.direct_imports,O.selected_record.direct_imports)&&U.eq(O.baseline_lookup_record.audit,O.selected_record.audit));
 ck("later18379 not substituted",!P.context.some(r=>r.pin.blob==="18379bfb0083776f7c822eb47e1e5be929e55076"));
 ck("21 whole original records source matched",P.original_bindings.length===21&&P.original_bindings.every(b=>U.eq(by.get(b.module).pin,b.source_pin)&&b.whole_original_binding.source.bytes===b.source_pin.bytes&&b.whole_original_binding.source.sha256===b.source_pin.sha256));
 ck("selected intake pin",P.selected_intake.blob==="a9370f84f41564f526db7e2ff7e6dd08bf813235"&&P.selected_intake.bytes===2545877);
 ck("no native or ref action",P.native==="NOT_RUN"&&P.new_original_acquisitions===0&&P.new_native_admissions===0&&P.ref_actions===0);
 return {schema:"p196.seven-five-earlier.author-checks.v1",check_count:checks.length,checks,all_checks_pass:checks.every(x=>x.pass),source:P.source.pin,audit:P.audit.pin,scope:P.scope,verification_kind:"AUTHOR_STATIC_SOURCE_CONSERVATION",native:"NOT_RUN"};
})
