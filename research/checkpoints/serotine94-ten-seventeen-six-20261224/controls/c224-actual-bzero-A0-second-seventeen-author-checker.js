function verifyAZeroSecondSeventeen(packet,h) {
  const checks=[];function check(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  const same=(a,b)=>h.canonical(a)===h.canonical(b),norm=s=>s.replace(/\s+/g," ").trim();
  const pinOK=(p,s)=>typeof s==="string"&&h.git(s)===p.blob&&h.bytes(s)===p.bytes&&h.sha256(s)===p.sha256;
  function apply(s,ops,reverse=false){let x=s;for(const o of reverse?[...ops].reverse():ops){const before=reverse?o.after:o.before,after=reverse?o.before:o.after;if(x.slice(o.offset_before,o.offset_before+before.length)!==before)throw Error(o.label);x=x.slice(0,o.offset_before)+after+x.slice(o.offset_before+before.length);}return x;}
  function tuple(s){s=s.slice(s.lastIndexOf("  exact ⟨parent, t"));return s.slice(s.indexOf("⟨")+1,s.indexOf("⟩")).split(",").map(x=>x.trim());}
  const src=packet.complete_source,aud=packet.complete_audit,ctx=packet.complete_source_context,c=packet.complete_construction_conservation,int=packet.public_interfaces[0],ov=c.source_context.complete_record_overlays[0];
  check("new source and audit exact identities",pinOK(packet.source,src)&&pinOK(packet.audit,aud));
  check("all65 source identities",ctx.length===65&&ctx.every(x=>pinOK(x.pin,x.complete_text)));
  check("every embedded complete audit authenticated and four inherited direct pins preserved",ctx.every(x=>!x.audit||(typeof x.audit.complete_text==="string"?pinOK(x.audit.pin,x.audit.complete_text):typeof x.audit.blob==="string"&&typeof x.audit.bytes==="number"&&typeof x.audit.sha256==="string"))&&ctx.filter(x=>x.audit&&typeof x.audit.complete_text!=="string").length===4);
  check("one selected version per module",new Set(ctx.map(x=>x.module)).size===65);
  check("whole selected source and audit join to context",same(ctx.at(-1).pin,packet.source)&&ctx.at(-1).complete_text===src&&same(ctx.at(-1).audit.pin,packet.audit)&&ctx.at(-1).audit.complete_text===aud);
  check("one explicit interface overlay at58",c.source_context.complete_record_overlays.length===1&&ov.index===58&&ov.before.pin.blob==="2e6148b4a1140f1e3b199351759f5ee1461de71f"&&ov.after.pin.blob==="0faa2c0062ea3629950652f68ad6715718769930"&&same(ctx[58],ov.after));
  const parent=JSON.parse(JSON.stringify(ctx.slice(0,63)));parent[58]=ov.before;
  check("complete63-record context inverse",h.sha256(h.canonical(parent))===c.source_context.parent_context_canonical_sha256&&c.source_context.parent_context_canonical_sha256===c.source_context.restored_parent_context_canonical_sha256);
  check("selected first63 record binding",h.sha256(h.canonical(ctx.slice(0,63)))===c.source_context.selected_first63_canonical_sha256);
  const ic=ov.complete_interface_conservation;
  check("exact wrapper source insertion inverse",ov.after.complete_text.split(ic.complete_inserted_source).length===2&&ov.after.complete_text.replace(ic.complete_inserted_source,"")===ov.before.complete_text);
  check("exact wrapper audit append inverse",ov.after.audit.complete_text===ov.before.audit.complete_text+ic.complete_appended_audit);
  check("old full8/full12 headers remain literal",ic.old_endpoints.length===2&&ic.old_endpoints.every(x=>ov.before.complete_text.includes(x.complete_source_header)&&ov.after.complete_text.includes(x.complete_source_header)&&ov.before.audit.complete_text.includes(x.complete_audit_header)&&ov.after.audit.complete_text.includes(x.complete_audit_header)));
  check("full5 wrapper only calls the existing private theorem",ic.complete_inserted_source.includes("exact outer_one_second_le_ten p L ha hL head")&&(ic.complete_inserted_source.match(/theorem /g)||[]).length===1);
  check("three complete generic overlaps are literal",c.source_context.complete_literal_overlap_joins.length===3&&c.source_context.complete_literal_overlap_joins.every(x=>h.sha256(h.canonical(ctx.find(r=>r.module===x.module)))===x.record_canonical_sha256));
  check("only full19 donor and actual consumer appended",ctx.slice(63).map(x=>x.module).join("|")==="P196.Direct196Nongrowth.TwelveEightSixteenFourOlderSteps|"+packet.module);
  const names=new Set(ctx.map(x=>x.module)),edges=[],outside=[];let literal=true;
  for(const r of ctx){const imports=[...r.complete_text.matchAll(/^import (.+)$/gm)].map(x=>x[1]);literal=literal&&same(imports,r.direct_imports);for(const to of imports)(names.has(to)?edges:outside).push({from:r.module,to});}
  check("all65 direct import lists literal",literal);
  check("complete65-node106-edge graph",edges.length===106&&same(edges,packet.literal_import_graph.edges)&&same([...names],packet.literal_import_graph.nodes));
  check("only inherited external Std",outside.length===1&&outside[0].to==="Std"&&same(outside,packet.literal_import_graph.external_edges));
  check("new module imports common actual and four-edge donor",same(ctx.at(-1).direct_imports,["P196.Direct196Nongrowth.NineNineElevenActualBZeroFiveOlderAncestry","P196.Direct196Nongrowth.TwelveEightSixteenFourOlderSteps"]));
  check("one full6 public theorem and two retained-data definitions",(src.match(/^theorem /gm)||[]).length===1&&(src.match(/^def /gm)||[]).length===2&&(src.match(/^private theorem /gm)||[]).length===1);
  check("complete full6 original caller groups",int.explicit_inputs===6&&same(int.ordered_arguments,["k","d","L","hcan","prefixData","fourth"])&&same(int.binder_groups,packet.immediate_parent_public_interface.binder_groups));
  check("source and audit complete type equality",src.includes(int.complete_source_header+" := by")&&aud.includes(int.complete_audit_header+" :=")&&norm(int.complete_source_header.slice(int.complete_source_header.indexOf("\n")))===norm(int.complete_audit_header.slice("example".length)));
  check("complete audit call and qualified query",norm(aud).includes(int.complete_audit_application)&&aud.includes(int.qualified_axiom_query)&&(aud.match(/^example /gm)||[]).length===1&&(aud.match(/^#print axioms /gm)||[]).length===1);
  check("15 whole-source operations invert",c.source.operations.length===15&&apply(c.complete_parent_source,c.source.operations)===src&&apply(src,c.source.operations,true)===c.complete_parent_source);
  check("five whole-audit operations invert",c.audit.operations.length===5&&apply(c.complete_parent_audit,c.audit.operations)===aud&&apply(aud,c.audit.operations,true)===c.complete_parent_audit);
  let d=c.actual_predicate.parent_complete_definition;for(const o of c.actual_predicate.operations)d=d.replace(o.before,o.after);let back=d;for(const o of [...c.actual_predicate.operations].reverse())back=back.replace(o.after,o.before);
  check("three predicate operations invert",c.actual_predicate.operations.length===3&&d===c.actual_predicate.selected_complete_definition&&back===c.actual_predicate.parent_complete_definition&&src.includes(d));
  const oldTuple=tuple(c.complete_parent_source),newTuple=tuple(src);
  check("all64 parent constructor entries retained before a0Second",oldTuple.length===64&&newTuple.length===65&&same(oldTuple,newTuple.slice(0,-1))&&newTuple.at(-1)==="a0Second"&&same(newTuple,c.same_constructor.selected_constructor_entries));
  const o=src.slice(src.indexOf("  obtain ⟨t, u, v"),src.indexOf("⟩ := parent.2")+1);const entries=o.slice(o.indexOf("⟨")+1,o.lastIndexOf("⟩")).split(",").map(x=>x.trim());
  check("same63 tail entries destructured",same(entries,oldTuple.slice(1)));
  check("no new canonical or physical choices",!src.includes("canonical_exists")&&!src.includes("physical_step_of_orbit")&&c.same_constructor.new_canonical_choices===0&&c.same_constructor.new_physical_edges===0);
  check("same earlier witnesses obtained from retained guard",src.includes("⟩ := fiveOlder highTwoZero")&&src.includes("⟨incoming, rows⟩ := a0Refined highTwoZero cNongrowing"));
  check("one full19 same row width proof map application",norm(src).includes("physical_four_older_steps_no_twelve_eight_sixteen (columnSum e LE) (columnSum f LF) (columnSum g LG) (columnSum h LH) (columnSum i LI) LE LF LG LH LI haF haG haH haI fe gf hg ih forbidden"));
  check("whole incoming and growing data retained",src.includes("IncomingData e c LE LC ∧ GrowingRows e LE LC ∧")&&src.includes("have rowFields := rows")&&src.includes("⟩ := rowFields")&&src.includes("exact ⟨incoming, rows, noPrefix, highOne,"));
  check("fit precedes construction of same e prefix",src.includes("have eFit : 4 ≤ LE := incoming.2.2.2.2.1")&&src.includes("Nat.le_trans (by decide : 3 ≤ 4) eFit, eHead, secondEight, eThird"));
  check("carry result uses existing bit and second equation",src.includes("carry_bounded e LE haE.2.2.1 (LE - 1) (Nat.sub_le LE 1)")&&src.includes("simpa only [highOne, Nat.reduceMul, Nat.reduceAdd] using eSecond")&&src.includes("lowTwo.trans highOne"));
  check("B0 and c nongrowth remain conclusion-side guards",norm(src).includes("carry (columnSum v LV) (LV - 2) = 0 → carry (columnSum c LC) LC = 0 → AZeroSecondSeventeenData")&&!int.complete_type.includes("Nongrowing")&&!int.complete_type.includes("highTwoZero"));
  check("three complete external API headers",packet.complete_called_public_interfaces.length===3&&packet.complete_called_public_interfaces.every(x=>{const r=ctx.find(y=>y.module===x.module);return r&&same(r.pin,x.source)&&r.complete_text.includes(x.complete_source_header);}));
  check("both exact A0 data layouts",packet.complete_called_data_definitions.length===2&&packet.complete_called_data_definitions.every(x=>{const r=ctx.find(y=>y.module===x.module);return r&&same(r.pin,x.source)&&r.complete_text.includes(x.complete_definition);}));
  check("argument and construction identity",pinOK(packet.argument,packet.complete_argument)&&pinOK(packet.construction_conservation,JSON.stringify(c,null,2)+"\n"));
  check("default resource options no proof escape",same([...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"])&&!/(maxHeartbeats|maxRecDepth|native_decide|\bsorry\b|\badmit\b|^axiom |#eval|by_contra)/m.test(src));
  check("whole parent source preserved in selected context",ctx.some(x=>x.pin.blob==="67e49bc2fc03ba99cdc9f888e5d100b4c918dece")&&packet.logical_parents.common_actual_parent.blob==="e55049fa992124f78c33d615f2de98c5cc57202b");
  check("source-only independent/native pending boundary",packet.native==="NOT_RUN"&&packet.independent_review==="PENDING"&&Object.values(packet.actions).every(x=>x===false));
  check("new scope full6 with explicit one-record overlay",packet.scope.new_modules===1&&packet.scope.new_endpoints===1&&packet.scope.new_explicit_inputs===6&&packet.scope.project_nodes===65&&packet.scope.project_edges===106&&packet.scope.explicit_context_overlays===1);
  return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}
