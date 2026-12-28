function reviewSevenReturn(I,U,flatten){
 const checks=[],check=(name,pass,detail)=>{checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});if(pass!==true)throw Error(name);};
 const exact=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const literal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),copy=x=>JSON.parse(JSON.stringify(x));
 const samePin=(a,b)=>a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 for(const [name,d]of Object.entries(I))check("whole ordinary document:"+name,exact(d.raw,d.pin));
 const d=JSON.parse(I.subject.raw),x=d.author_checker_inputs,c=x.conservation,s=x.source.raw,a=x.audit.raw;
 check("BP source authorship and pending native boundary",d.author==="boundary_physical"&&d.independent_review==="PENDING"&&d.native==="NOT_RUN"&&d.p196==="OPEN");
 check("complete selected source and audit",exact(s,d.artifacts.source)&&exact(a,d.artifacts.audit)&&samePin(x.source.pin,d.artifacts.source)&&samePin(x.audit.pin,d.artifacts.audit));
 check("complete conservation and argument identities",exact(U.canonical(c),d.artifacts.conservation)&&exact(d.argument,d.artifacts.argument));
 const decls=raw=>{const ms=[...raw.matchAll(/^(?:(?:private )?theorem|def) ([\w']+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:raw.search(/^end /m),text=raw.slice(m.index,end<0?raw.length:end),at=text.indexOf(":=");return {name:m[1],text,header:text.slice(0,at).trimEnd()};});};
 const binders=header=>{const h=header.replace(/^(?:private )?(?:theorem|def)\s+[\w']+/,"");let p=0,out=[];while(p<h.length){while(/\s/.test(h[p]??"")&&p<h.length)p++;if(h[p]!=="(")break;let begin=++p,depth=1;while(p<h.length&&depth){if(h[p]==="(")depth++;else if(h[p]===")")depth--;p++;}if(depth)throw Error("unclosed binder");const b=h.slice(begin,p-1),colon=b.indexOf(":");if(colon<0)throw Error("untyped binder");out.push(...b.slice(0,colon).trim().split(/\s+/));}return out;};
 const ds=decls(s),publics=ds.filter(v=>v.text.startsWith("theorem ")),ep=d.complete_public_interfaces[0];
 check("one public endpoint, two projections and one predicate",publics.length===1&&ds.filter(v=>v.text.startsWith("private theorem ")).length===2&&ds.filter(v=>v.text.startsWith("def ")).length===1);
 check("exact full10 source header",publics[0].header===ep.complete_header&&U.eq(binders(publics[0].header),["K","dU","v","q","r","LU","LV","L","N","data"])&&ep.explicit_inputs===10);
 const sourceType=publics[0].header.replace(/^theorem [\w']+/,"").trim(),auditType=/^example\b([\s\S]*?) :=/m.exec(a)?.[1];
 check("complete full10 audit type",!!auditType&&norm(auditType)===norm(sourceType));
 check("ordered full10 audit and qualified query",a.includes("\n  "+ep.ordered_application+"\n")&&ep.ordered_application==="seven_five_earlier_canonical_return K dU v q r LU LV L N data"&&a.includes("#print axioms "+ep.name)&&(a.match(/^example\b/gm)||[]).length===1&&(a.match(/^#print axioms /gm)||[]).length===1);
 check("input has only whole existing data, no new clock premise",sourceType.includes("(data : ActualSevenFiveEarlierData K dU v q r LU LV L N)")&&!sourceType.includes("13 ≤")&&!sourceType.includes("19 ≤")&&!sourceType.includes("24 ≤"));
 const ctx=x.context,by=new Map(ctx.map(r=>[r.module,r]));
 check("66 unique whole source identities",ctx.length===66&&by.size===66&&ctx.every(r=>exact(r.complete_text,r.pin)));
 const imports=raw=>[...raw.matchAll(/^import ([\w.]+)\s*$/gm)].map(m=>m[1]);
 check("all literal imports",ctx.every(r=>U.eq(imports(r.complete_text),r.direct_imports)));
 const edges=ctx.flatMap(r=>r.direct_imports.filter(v=>v.startsWith("P196.")).map(to=>({from:r.module,to}))),external=ctx.flatMap(r=>r.direct_imports.filter(v=>!v.startsWith("P196.")).map(to=>({from:r.module,to})));
 check("119 complete project edges",edges.length===119&&U.eq(edges,x.graph.edges)&&U.eq(x.graph,d.minimal_import_graph));
 check("one exact Std edge",external.length===1&&external[0].from==="P196.Foundations.LychrelDigitSums"&&external[0].to==="Std"&&U.eq(external,x.graph.external_edges));
 check("all project imports close",edges.every(e=>by.has(e.to))&&U.eq(x.graph.nodes,ctx.map(r=>r.module)));
 const active=new Set(),done=new Set();
 function visit(m){if(active.has(m))throw Error("cycle:"+m);if(done.has(m))return;active.add(m);for(const imp of by.get(m).direct_imports)if(by.has(imp))visit(imp);active.delete(m);done.add(m);}
 visit(d.module);
 check("acyclic full root reachability",done.size===66&&x.graph.root===d.module);
 check("exact root record and direct three imports",by.get(d.module).complete_text===s&&samePin(by.get(d.module).pin,d.artifacts.source)&&U.eq(imports(s),["P196.Direct196Nongrowth.FiveRemainingSevenFiveEarlierRefinement","P196.Direct196Nongrowth.CanonicalTenNineTwoFourteenReturn","P196.Direct196Nongrowth.CanonicalTenNineThreeFourteenReturn"]));
 const parentNames=["local_bit_one","C0_return","C1_return"],parents=parentNames.map(k=>JSON.parse(I["parent_"+k].raw)),union=new Map();let duplicate=0;
 for(let n=0;n<parents.length;n++){
  const p=parents[n],records=p.author_checker_inputs.context,recordMeta=c.complete_parent_records[n];
  check("exact logical parent:"+parentNames[n],samePin(d.logical_parents[parentNames[n]],I["parent_"+parentNames[n]].pin)&&samePin(recordMeta.pin,I["parent_"+parentNames[n]].pin));
  check("whole parent context inverse:"+parentNames[n],records.length===recordMeta.records.length&&records.every((r,i)=>recordMeta.records[i].module===r.module&&U.sha256(U.canonical(r))===recordMeta.records[i].whole_record_sha256&&literal(r,by.get(r.module))));
  for(const r of records){if(union.has(r.module)){duplicate++;if(!literal(union.get(r.module),r))throw Error("overlap:"+r.module);}else union.set(r.module,r);}
 }
 check("65 inherited records and55 exact overlaps",union.size===65&&duplicate===55&&c.whole_overlap_joins.length===55&&c.whole_overlap_joins.every(j=>j.same_record&&j.same_source)&&[...union.keys()].every(m=>by.has(m)));
 const embedAudits=ctx.filter(r=>r.audit&&(r.audit.complete_text||r.audit.raw));
 check("embedded inherited audit identities",embedAudits.every(r=>exact(r.audit.complete_text||r.audit.raw,r.audit.pin||r.audit)));
 check("three exact direct supplier audits",x.direct_audits.length===3&&x.direct_audits.every(v=>exact(v.raw,v.pin)&&by.has(v.module)));
 check("two complete supplier APIs match actual declarations",d.complete_called_public_interfaces.length===2&&literal(d.complete_called_public_interfaces,x.called_apis)&&x.called_apis.every(v=>{const decl=decls(by.get(v.module).complete_text).find(t=>t.name===v.short_name);return decl&&decl.header===(v.complete_header||v.complete_source_header)&&U.eq(binders(decl.header),v.ordered_inputs)&&v.explicit_inputs===6;}));
 check("four complete consumed definitions match context",d.complete_consumed_data_definitions.length===4&&literal(d.complete_consumed_data_definitions,x.called_definitions)&&x.called_definitions.every(v=>by.get(v.module).complete_text.includes(v.complete_definition)));
 const defs=Object.fromEntries(x.called_definitions.map(v=>[v.name,v.complete_definition]));defs.ActualSevenFiveEarlierCanonicalReturnData=d.complete_result_definition;
 check("complete selected predicate matches source",s.includes(d.complete_result_definition)&&c.definition_extension.selected===d.complete_result_definition);
 const fields=Object.fromEntries(Object.entries(defs).map(([k,v])=>[k,flatten(v).fields]));
 const old=fields.ActualSevenFiveEarlierData,newer=fields.ActualSevenFiveEarlierCanonicalReturnData;
 check("independently parsed20 outer fields",old.length===20&&newer.length===20&&newer[0].text==="ActualSevenFiveEarlierData K dU v q r LU LV L N"&&literal(old.slice(1,19),newer.slice(1,19)));
 const consequent=t=>t.slice(t.indexOf("→")+1),oldGuard=flatten(consequent(old[19].text)).fields,newGuard=flatten(consequent(newer[19].text)).fields;
 check("exact original local-one guard",old[19].text.startsWith("carry v (LV - 2) = 1 →")&&newer[19].text.startsWith("carry v (LV - 2) = 1 →"));
 check("independently parsed28 to30 guard fields",oldGuard.length===28&&newGuard.length===30&&literal(oldGuard,newGuard.slice(0,28))&&newGuard[29].text==="19 ≤ K");
 check("both whole correlated return records retained",newGuard[28].text==="(carry (columnSum c LC) 3 = 0 ∧ CanonicalTenNineTwoFourteenReturnData K h LH ∧ 24 ≤ K) ∨ (carry (columnSum c LC) 3 = 1 ∧ CanonicalTenNineThreeFourteenReturnData K h LH ∧ 19 ≤ K)");
 check("generic20 tuple and same h row projection",fields.SevenFiveEarlierData.length===20&&fields.SevenFiveEarlierData[19].text==="(carry c 3 = 0 ∧ Prefix c LC 16 10 7 ∧ Prefix h LH 10 9 2) ∨ (carry c 3 = 1 ∧ Prefix c LC 16 10 16 ∧ Prefix h LH 10 9 3)");
 const returns=[["zero_return_clock","CanonicalTenNineTwoFourteenReturnData",48,44,24],["one_return_clock","CanonicalTenNineThreeFourteenReturnData",45,42,19]];
 for(const [name,type,count,index,bound]of returns){
  const f=fields[type],decl=ds.find(v=>v.name===name),m=/obtain ⟨([\s\S]*?)⟩ := data/.exec(decl.text),vars=m[1].split(",").map(v=>v.trim());
  check("actual whole record clock projection:"+name,f.length===count&&f[index-1].text===bound+" ≤ t"&&vars.length===count&&vars[index-1]==="clock"&&vars.filter(v=>v==="clock").length===1&&decl.header.includes(bound+" ≤ K")&&decl.text.includes("exact clock"));
 }
 const operations=c.definition_extension.operations;
 function apply(raw,reverse){let v=raw;for(const op of [...operations].reverse()){const at=reverse?op.new_start:op.start,remove=reverse?op.inserted:op.removed,insert=reverse?op.removed:op.inserted;if(v.slice(at,at+remove.length)!==remove)throw Error("definition edit");v=v.slice(0,at)+insert+v.slice(at+remove.length);}return v;}
 check("three precise definition edits and inverse",operations.length===3&&apply(c.definition_extension.old,false)===c.definition_extension.selected&&apply(c.definition_extension.selected,true)===c.definition_extension.old&&c.definition_extension.old===defs.ActualSevenFiveEarlierData);
 check("full source five-component reconstruction",Object.values(c.source_construction).join("")===s);
 check("same parent and refined witnesses reconstructed",s.includes("have keep := data")&&s.includes(":= more bitOne")&&s.includes("dc, ed, fe, gf, hg, refined, returnCases, uniformClock⟩")&&s.includes("clockA, clockB, clockC, au, ba, cb, older, ports, guardedClock, returnMore⟩"));
 check("same two six-argument calls",norm(s).includes("actual196_ten_nine_two_fourteen_return K h LH canH late zero.2.2")&&norm(s).includes("actual196_ten_nine_three_fourteen_return K h LH canH late one.2.2"));
 check("case return records not projected away",s.includes("exact Or.inl ⟨zero.1, returned, clock⟩")&&s.includes("exact Or.inr ⟨one.1, returned, clock⟩"));
 check("uniform guarded clock follows only24>=19 or19",s.includes("Nat.le_trans (by decide : 19 ≤ 24) zero.2.2")&&s.includes("· exact one.2.2"));
 check("current C remains source low3, no reflected-third alias",s.includes("carry (columnSum c LC) 3")&&!s.includes("(LC - 3)"));
 check("no direct repeated choices or transport",!/\b(?:canonical_exists|Classical\.choose|physical_step_of_orbit|physical_step_of_canonical|actual196_seven_five_earlier_refinement)\b/.test(s)&&c.new_canonical_choices===0&&c.new_direct_physical_maps===0);
 check("strict options and no proof/resource bypass",[s,a].every(raw=>U.eq([...raw.matchAll(/^set_option (.*)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]))&&!/\b(?:sorry|admit|native_decide|implemented_by|unsafe)\b|^axiom\b|maxHeartbeats|maxRecDepth|set_option.*linter/m.test(s));
 const basis=JSON.parse(I.original_basis.raw),basisMap=new Map(basis.modules.map(v=>[v.module,v]));
 check("21 exact preserved original source/object identities",x.original_bindings.length===21&&x.original_bindings.every(v=>{const b=basisMap.get(v.module),r=v.whole_original_binding,node=by.get(v.module);return b&&node&&samePin(v.source_pin,node.pin)&&b.source.bytes===r.source.bytes&&b.source.sha256===r.source.sha256&&b.object.bytes===r.object.bytes&&b.object.sha256===r.object.sha256;}));
 const peers=x.peer_bindings.map(v=>({...v,value:JSON.parse(v.raw)})),c1=d.dependency_review_context.C1_source_peer,c1Value=JSON.parse(c1.raw);
 check("all four genuine authority bodies exact",peers.every(v=>exact(v.raw,v.pin)&&v.value.all_checks_pass===true)&&exact(c1.raw,c1.pin)&&c1Value.all_checks_pass===true&&c1Value.genuine_independent===true);
 const p49=peers.find(v=>v.pin.blob==="2a6423bc7555f1b80a3a1a184a101064dab563b6"),p53=peers.find(v=>v.pin.blob==="9352a633c644f8dee7075e5177265df122164d43"),p39=peers.find(v=>v.pin.blob==="9d9ff6879ac91910861e03ebb4ffdde5f4d041ae");
 check("exact PI49/root53/root36 parent joins",samePin(p49.value.subject,I.parent_local_bit_one.pin)&&samePin(p53.value.subjects.returned,I.parent_C0_return.pin)&&samePin(c1Value.subject,I.parent_C1_return.pin));
 check("inherited VR41416 authority remains PI39",p39.value.reviewer==="proof_inventory"&&p39.value.author==="verification_route"&&ctx.some(v=>v.pin.blob===p39.value.source.blob));
 const meta=JSON.parse(I.metadata_conservation.raw),baseline=copy(d);
 for(const op of [...meta.changed_fields].reverse()){let box=baseline;for(const k of op.path.slice(0,-1))box=box[k];const k=op.path.at(-1);if(op.operation){if(op.path.join(".")!=="metadata_successor")throw Error("unexpected metadata addition");delete box[k];}else{if(!U.eq(box[k],op.new))throw Error("metadata inverse mismatch");box[k]=op.old;}}
 const oldRaw=U.canonical(baseline);
 check("complete metadata R1 inverse to original contract",meta.changed_fields.length===3&&exact(oldRaw,meta.baseline)&&samePin(meta.baseline,d.metadata_successor.baseline));
 const forward=copy(baseline);
 for(const op of meta.changed_fields){let box=forward;for(const k of op.path.slice(0,-1))box=box[k];const k=op.path.at(-1);if(op.operation)box[k]=copy(d.metadata_successor);else{if(!U.eq(box[k],op.old))throw Error("metadata forward mismatch");box[k]=op.new;}}
 check("complete metadata R1 forward and operative conservation",U.canonical(forward)===I.subject.raw&&literal(baseline.author_checker_inputs,x)&&literal(baseline.artifacts,d.artifacts)&&literal(baseline.argument,d.argument)&&meta.operative_inputs_changed===false);
 check("historical recipe status explicitly preserved",JSON.parse(I.author_recipe.raw).contract_path===meta.baseline.path&&d.metadata_successor.author_checker_inputs_changed===false&&d.metadata_successor.source_changed===false&&d.metadata_successor.audit_changed===false);
 const overlay=d.dependency_selection.inherited_exact_overlay,boundary=d.dependency_selection.later_repair_boundary,node=by.get(overlay.module);
 check("historical9ba source overlay unchanged",literal(node,overlay.selected_record)&&node.pin.blob==="9ba484550455f9bad6acc66257e37eed9ff2cc8c"&&boundary.later_source==="18379bfb0083776f7c822eb47e1e5be929e55076"&&boundary.later_source_selected_here===false&&d.dependency_selection.new_overlay===false&&d.dependency_selection.source_records_changed===0);
 check("recipe and frozen author artifact pins agree",samePin(d.artifacts.checker,I.author_checker.pin)&&samePin(d.artifacts.result,I.author_result.pin)&&samePin(d.artifacts.recipe,I.author_recipe.pin));
 const reproduced=eval(I.author_checker.raw)(x,U),expected=JSON.parse(I.author_result.raw);
 check("author67 reproduced separately",reproduced.check_count===67&&reproduced.all_checks_pass===true&&U.eq(reproduced.checks,expected.checks)&&U.eq(reproduced.findings,expected.findings)&&expected.author_verification_only===true);
 check("whole scope and no acceptance/control action",d.scope.new_modules===1&&d.scope.public_endpoints===1&&d.scope.explicit_inputs===10&&d.scope.project_nodes===66&&d.scope.project_edges===119&&d.scope.retained_parent_outer_fields===20&&d.scope.old_guarded_fields===28&&d.scope.new_guarded_fields===30&&Object.values(d.actions).every(v=>v===0));
 return {schema:"P196_SEVEN_CANONICAL_RETURN_INDEPENDENT_RESULT_V1",reviewer:"verification_route",all_checks_pass:checks.every(v=>v.pass),check_count:checks.length,checks,findings:[],source_scope:{modules:1,endpoints:1,explicit_inputs:10,whole_outer_fields:20,guard_fields:[28,30],context_nodes:66,project_edges:119,original_bindings_reused:21},parsed_clock_projections:returns.map(([helper,type,count,index,bound])=>({helper,type,fields:count,clock_index:index,clock_bound:bound})),metadata_inverse:{baseline:meta.baseline,whole_bytes_exact:true,fields:3,source_unchanged:true},author_reproduction:{checks:67,all_checks_pass:true,credit:"AUTHOR_REPRODUCTION_ONLY"},inherited_VR_authorship:"Unchanged FourFourteenSixteenReflectedZero source reused under genuine PI39 and root36; no independent self-proof credit.",native:"NOT_RUN"};
}