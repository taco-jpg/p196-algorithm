function verifyActualFiveOlder(packet, h) {
  const checks=[];
  function check(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  const same=(a,b)=>h.canonical(a)===h.canonical(b);
  const norm=s=>s.replace(/\s+/g," ").trim();
  function pinOK(pin,text){return typeof text==="string"&&h.git(text)===pin.blob&&h.bytes(text)===pin.bytes&&h.sha256(text)===pin.sha256;}
  function forward(text,ops){let x=text;for(const o of ops){if(x.slice(o.offset_before,o.offset_before+o.before.length)!==o.before)throw Error("forward offset "+o.label);x=x.slice(0,o.offset_before)+o.after+x.slice(o.offset_before+o.before.length);}return x;}
  function inverse(text,ops){let x=text;for(const o of [...ops].reverse()){if(x.slice(o.offset_before,o.offset_before+o.after.length)!==o.after)throw Error("inverse offset "+o.label);x=x.slice(0,o.offset_before)+o.before+x.slice(o.offset_before+o.after.length);}return x;}
  function tuple(text){const a=text.lastIndexOf("  exact ⟨parent, t"),s=text.slice(a);return s.slice(s.indexOf("⟨")+1,s.indexOf("⟩")).split(",").map(x=>x.trim());}
  const src=packet.complete_source,aud=packet.complete_audit,ctx=packet.complete_source_context,c=packet.complete_construction_conservation,p=packet.public_interfaces[0];
  check("selected source and full audit identities",pinOK(packet.source,src)&&pinOK(packet.audit,aud));
  check("all63 complete source identities",ctx.length===63&&ctx.every(x=>pinOK(x.pin,x.complete_text)));
  check("source-context selected audit exact",ctx.at(-1).complete_text===src&&same(ctx.at(-1).pin,packet.source)&&ctx.at(-1).audit.complete_text===aud&&same(ctx.at(-1).audit.pin,packet.audit));
  check("whole60 parent records remain literal",h.sha256(h.canonical(ctx.slice(0,60)))===c.source_context.parent_context_canonical_sha256&&c.source_context.parent_context_canonical_sha256===c.source_context.selected_first_60_canonical_sha256);
  check("three generic original overlaps remain literal",c.source_context.complete_overlap_joins.length===3&&c.source_context.complete_overlap_joins.every(x=>{const r=ctx.find(y=>y.module===x.module);return h.sha256(h.canonical(r))===x.record_canonical_sha256;}));
  check("two exact generic modules plus one new actual module",ctx.slice(60).map(x=>x.module).join("|")==="P196.Direct196Nongrowth.OneZeroThirdLower|P196.Direct196Nongrowth.SixteenOneZeroFiveOlderSteps|"+packet.module);
  const nodes=new Set(ctx.map(x=>x.module)),edges=[],external=[];
  for(const r of ctx){const imports=[...r.complete_text.matchAll(/^import (.+)$/gm)].map(x=>x[1]);check("literal imports "+r.module,same(imports,r.direct_imports));for(const to of imports)(nodes.has(to)?edges:external).push({from:r.module,to});}
  check("63-node103-edge complete graph",edges.length===103&&same(edges,packet.literal_import_graph.edges)&&same([...nodes],packet.literal_import_graph.nodes));
  check("only Std external import",external.length===1&&external[0].to==="Std"&&same(external,packet.literal_import_graph.external_edges));
  check("new module direct imports are the common parent and five-edge donor",same(ctx.at(-1).direct_imports,["P196.Direct196Nongrowth.NineNineElevenActualBZeroOldestAZeroAncestry","P196.Direct196Nongrowth.SixteenOneZeroFiveOlderSteps"]));
  check("one public theorem one definition one private helper",(src.match(/^theorem /gm)||[]).length===1&&(src.match(/^def /gm)||[]).length===1&&(src.match(/^private theorem /gm)||[]).length===1);
  check("full6 exact ordered caller",p.explicit_inputs===6&&same(p.ordered_arguments,["k","d","L","hcan","prefixData","fourth"])&&p.binder_groups.length===6);
  check("complete public source header",src.includes(p.complete_source_header+" := by"));
  check("complete audit header application and query",aud.includes(p.complete_audit_header+" :=")&&norm(aud).includes(p.complete_audit_application)&&aud.includes(p.qualified_axiom_query));
  check("source and audit complete types match",norm(p.complete_source_header.slice(p.complete_source_header.indexOf("\n"))).trim()===norm(p.complete_audit_header.slice("example".length)).trim());
  check("all six original caller groups literal",same(p.binder_groups,packet.immediate_parent_public_interface.binder_groups));
  check("15 source substitutions and complete inverse",c.source.operations.length===15&&forward(c.complete_parent_source,c.source.operations)===src&&inverse(src,c.source.operations)===c.complete_parent_source);
  check("five audit substitutions and complete inverse",c.audit.operations.length===5&&forward(c.complete_parent_audit,c.audit.operations)===aud&&inverse(aud,c.audit.operations)===c.complete_parent_audit);
  let pred=c.actual_predicate.parent_complete_definition;for(const o of c.actual_predicate.operations){if(pred.split(o.before).length!==2)throw Error("predicate uniqueness");pred=pred.replace(o.before,o.after);}
  let back=pred;for(const o of [...c.actual_predicate.operations].reverse())back=back.replace(o.after,o.before);
  check("three predicate substitutions and inverse",c.actual_predicate.operations.length===3&&pred===c.actual_predicate.selected_complete_definition&&back===c.actual_predicate.parent_complete_definition&&src.includes(pred));
  const oldTuple=tuple(c.complete_parent_source),newTuple=tuple(src);
  check("all63 old constructor entries retained before one append",oldTuple.length===63&&newTuple.length===64&&same(oldTuple,newTuple.slice(0,-1))&&newTuple.at(-1)==="fiveOlder"&&same(newTuple,c.same_constructor.selected_constructor_entries));
  const obtain=src.slice(src.indexOf("  obtain ⟨t, u, v"),src.indexOf("⟩ := parent.2")+1);const obtainNames=obtain.slice(obtain.indexOf("⟨")+1,obtain.lastIndexOf("⟩")).split(",").map(x=>x.trim());
  check("same62 parent witness and proof entries destructured",same(obtainNames,oldTuple.slice(1)));
  check("exact21-entry guarded constructor",c.new_guarded_constructor.entries.length===21&&norm(src).includes("exact ⟨"+c.new_guarded_constructor.entries.join(", ")+"⟩"));
  check("exactly one unchanged parent call",(src.match(/have parent := actual196_nine_nine_eleven_bzero_oldest_azero_ancestry/g)||[]).length===1&&src.includes("k d L hcan prefixData fourth"));
  check("only three new canonical choices",(src.match(/:= canonical_exists/g)||[]).length===3&&["g","h","i"].every(x=>src.includes("obtain ⟨"+x+", L"+x.toUpperCase()+", can"+x.toUpperCase()+"⟩ := canonical_exists"))&&!src.includes("obtain ⟨f, LF, canF⟩")&&!src.includes("obtain ⟨e, LE, canE⟩"));
  check("three accepted maps and qualified admissibility calls",(src.match(/:= physical_step_of_orbit/g)||[]).length===3&&(src.match(/:= NormalizationBridge.canonical_admissible/g)||[]).length===3);
  check("all three same-target canonical transports",["gClock","hClock","iClock"].every(x=>src.includes("simpa only ["+x+"] using can")));
  check("exact inherited width projections and derived clock",src.includes("have sameOldest := oldest.2 qNine highTwoZero")&&src.includes("sameOldest.1.2.2.2.1")&&src.includes("sameOldest.1.1.2.2.1")&&src.includes("have uWidth : LU = LA + 1 := au.1.trans aGrowthWidth")&&src.includes("have enoughClock : 13 ≤ t := by omega"));
  check("full23 same row width admissibility and map order",norm(src).includes("physical_five_older_steps_no_sixteen_one_zero (columnSum c LC) (columnSum e LE) (columnSum f LF) (columnSum g LG) (columnSum h LH) (columnSum i LI) LC LE LF LG LH LI haE haF haG haH haI ec fe gf hg ih forbidden"));
  check("same growing parent supplies third zero",src.includes("have thirdZero : c 2 = 0 := (data.2.2.2 cGrows).2.1")&&src.includes("LE LC LB LA (growingRefined highTwoZero) noSixteenOneZero cGrows"));
  check("existing B0 guard preserved and no outer guard added",c.new_guarded_constructor.guard==="carry (columnSum v LV) (LV - 2) = 0"&&p.complete_type.indexOf("highTwoZero")<0&&p.complete_type.indexOf("13 ≤")<0);
  check("growing consequence remains conditional",norm(src).includes("carry (columnSum c LC) LC = 1 → carry (columnSum c LC) (LC - 1) = 1 ∧ columnSum c LC 1 = 10 ∧ carry (columnSum c LC) 2 = 1"));
  check("whole A0 result and same f edge retained",c.same_constructor.original_constructor_entries.includes("a0Refined")&&c.same_constructor.original_constructor_entries.includes("fe")&&c.same_constructor.original_constructor_entries.includes("canF"));
  check("six complete called public headers",packet.complete_called_public_interfaces.length===6&&packet.complete_called_public_interfaces.every(x=>{const r=ctx.find(y=>y.module===x.module);return r&&same(r.pin,x.source)&&r.complete_text.includes(x.complete_source_header);}));
  check("eight complete retained data definitions",packet.complete_called_data_definitions.length===8&&packet.complete_called_data_definitions.every(x=>{const r=ctx.find(y=>y.module===x.module);return r&&same(r.pin,x.source)&&r.complete_text.includes(x.complete_definition);}));
  check("generic independent56 binds corrected metadata source subject",packet.complete_five_edge_review.all_checks_pass===true&&packet.five_edge_review.blob==="45c0e1624289b07e6fe072c512a3541a1e17365d");
  check("same head5R2 and prior width repair source identities",ctx.some(x=>x.pin.blob==="850fccda3916eed1d72c9c48c9dad63318f3423e")&&packet.retained_dependency_boundary.extended_911_native_custody==="UNESTABLISHED");
  check("no late A0 interface extension silently selected",same(ctx.find(x=>x.module==="P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming").pin,packet.inherited_A0_source_pin));
  check("argument and construction identities",pinOK(packet.argument,packet.complete_argument)&&pinOK(packet.construction_conservation,JSON.stringify(c,null,2)+"\n"));
  check("no extra resources or proof escape",!/(maxHeartbeats|maxRecDepth|maxRecursionDepth|native_decide|\bsorry\b|\badmit\b|^axiom |#eval|by_contra)/m.test(src)&&same([...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]));
  check("source only no original native ref or control actions",packet.native==="NOT_RUN"&&Object.values(packet.actions).every(x=>x===false));
  check("new scope full6 one module",packet.scope.new_modules===1&&packet.scope.new_endpoints===1&&packet.scope.new_explicit_inputs===6&&packet.scope.project_nodes===63&&packet.scope.project_edges===103);
  return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}
