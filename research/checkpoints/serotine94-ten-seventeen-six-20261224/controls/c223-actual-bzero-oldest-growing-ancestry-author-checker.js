function verifyActualBZeroGrowing(packet, h) {
  const checks = [];
  function check(name, value) { checks.push({name, pass: !!value}); if (!value) throw Error(name); }
  function exactPin(pin, raw) { return typeof raw === "string" && h.git(raw) === pin.blob && h.bytes(raw) === pin.bytes && h.sha256(raw) === pin.sha256; }
  function apply(text, ops, reverse) {
    for (const o of (reverse ? ops.slice().reverse() : ops)) {
      const from = reverse ? o.after : o.before, to = reverse ? o.before : o.after;
      const i = text.indexOf(from);
      if (i < 0 || text.indexOf(from, i + 1) !== -1) throw Error("nonunique span " + o.label);
      text = text.slice(0, i) + to + text.slice(i + from.length);
    }
    return text;
  }
  function header(raw, name) { const i=raw.indexOf("theorem "+name+"\n"); const j=raw.indexOf(" := by",i); if(i<0||j<0)throw Error("header "+name); return raw.slice(i,j); }
  function argumentsOf(headerText) {
    let tail=headerText.slice(headerText.indexOf("\n")+1).trimStart(), names=[];
    while(tail.startsWith("(")) {
      let depth=0,end=-1;for(let i=0;i<tail.length;i++){if(tail[i]==="(")depth++;if(tail[i]===")")depth--;if(depth===0){end=i;break;}}
      if(end<0)throw Error("unbalanced binder");
      const inside=tail.slice(1,end),colon=inside.indexOf(":");
      if(colon<0)throw Error("missing type");
      names.push(...inside.slice(0,colon).trim().split(/\s+/));
      tail=tail.slice(end+1).trimStart();
    }
    return names;
  }
  function tuple(raw) {const i=raw.lastIndexOf("  exact ⟨parent,")+9,j=raw.indexOf("⟩",i);return raw.slice(i,j).split(",").map(x=>x.trim());}
  const s=packet.complete_source,a=packet.complete_audit,c=packet.complete_construction_conservation,ctx=packet.complete_source_context;
  check("selected source full identity", exactPin(packet.source,s));
  check("selected audit full identity", exactPin(packet.audit,a));
  check("complete argument full identity", exactPin(packet.argument,packet.complete_argument));
  check("conservation exact serialization identity", exactPin(packet.construction_conservation,JSON.stringify(c,null,2)+"\n"));
  check("two public theorem declarations and two retained-data definitions",(s.match(/^theorem /gm)||[]).length===2&&(s.match(/^def /gm)||[]).length===2);
  check("exact full11 and full6 input counts",JSON.stringify(packet.public_interfaces.map(x=>x.explicit_inputs))==="[11,6]");
  check("both complete source and audit headers, ordered applications and qualified queries",packet.public_interfaces.every(x=>header(s,x.short_name)===x.complete_source_header && a.includes(x.complete_audit_header) && JSON.stringify(argumentsOf(x.complete_source_header))===JSON.stringify(x.ordered_arguments) && x.ordered_arguments.length===x.explicit_inputs && a.replace(/\s+/g," ").includes(x.complete_audit_application) && a.includes(x.qualified_axiom_query)));
  check("two complete audit examples and two queries",(a.match(/^example$/gm)||[]).length===2&&(a.match(/^#print axioms /gm)||[]).length===2);
  check("source15 forward exact",c.source.operations.length===15&&apply(c.complete_parent_source,c.source.operations,false)===s);
  check("source15 inverse exact",apply(s,c.source.operations,true)===c.complete_parent_source);
  check("audit4 forward exact",c.audit.operations.length===4&&apply(c.complete_parent_audit,c.audit.operations,false)===a);
  check("audit4 inverse exact",apply(a,c.audit.operations,true)===c.complete_parent_audit);
  check("predicate3 forward and inverse exact",c.actual_predicate.operations.length===3&&apply(c.actual_predicate.parent_complete_definition,c.actual_predicate.operations,false)===c.actual_predicate.selected_complete_definition&&apply(c.actual_predicate.selected_complete_definition,c.actual_predicate.operations,true)===c.actual_predicate.parent_complete_definition);
  check("unchanged six actual caller binders",header(s,packet.public_interfaces[1].short_name).slice(header(s,packet.public_interfaces[1].short_name).indexOf("\n"),header(s,packet.public_interfaces[1].short_name).lastIndexOf(" :\n"))===c.complete_parent_source.slice(c.complete_parent_source.indexOf("\n",c.complete_parent_source.indexOf("theorem actual196_")),c.complete_parent_source.indexOf(" :\n    ActualBZeroOldestAncestryHistory")));
  const oldTuple=tuple(c.complete_parent_source),newTuple=tuple(s);
  check("all55 old constructor entries retained in order",oldTuple.length===55&&newTuple.length===56&&JSON.stringify(newTuple.slice(0,55))===JSON.stringify(oldTuple));
  check("only growingRefined appended to constructor",newTuple.at(-1)==="growingRefined"&&JSON.stringify(newTuple)===JSON.stringify(c.same_constructor.selected_constructor_entries));
  check("actual destructuring retains all54 prior tail entries",JSON.stringify(s.slice(s.indexOf("  obtain ⟨t,"),s.indexOf("⟩ := parent.2")).replace(/^  obtain ⟨/,"").split(",").map(x=>x.trim()))===JSON.stringify(oldTuple.slice(1)));
  check("whole immediate parent remains first predicate field",c.actual_predicate.selected_complete_definition.includes("  ActualBZeroOldestAncestryHistory k d L ∧"));
  check("no independent canonical selection or new physical-step construction",!s.includes("canonical_exists")&&!s.includes("previous_columns")&&!s.includes("physical_step_of_orbit"));
  check("one actual parent call with original ordered arguments",s.split("  have parent := actual196_nine_nine_eleven_bzero_oldest_ancestry\n    k d L hcan prefixData fourth").length===2);
  check("one same-edge local helper application",s.includes("LE LC LB LA haE ec (refined highTwoZero)")&&s.split("    exact bzero_oldest_growing_ancestry").length===2);
  check("same physical obstruction call keeps all eight arguments",s.includes("e c LE LC haE ec forbidden fourthEighteen"));
  check("guarded result retains whole data and incoming edge",s.includes("BZeroOldestAncestryData c b a LC LB LA ∧\n  Admissible LE e ∧ PhysicalStep e c LE LC ∧\n  (carry c LC = 1 →"));
  check("all58 complete context source identities",ctx.length===58&&ctx.every(x=>exactPin(x.pin,x.complete_text)));
  check("all complete context audits retain exact identities",ctx.every(x=>!x.audit||typeof x.audit.complete_text!=="string"||exactPin(x.audit.pin,x.audit.complete_text)));
  check("all56 immediate parent context records canonical bytes literal",h.sha256(h.canonical(ctx.slice(0,56)))===c.source_context.parent_context_canonical_sha256&&c.source_context.parent_context_canonical_sha256===c.source_context.selected_first_56_canonical_sha256);
  check("exact two appended records",JSON.stringify(ctx.slice(56))===JSON.stringify(c.source_context.appended_records)&&ctx[56].pin.blob===packet.logical_parents.physical_obstruction_source.blob&&ctx[57].pin.blob===packet.source.blob);
  const nodes=ctx.map(x=>x.module),edges=[],external=[];
  for(const x of ctx)for(const dep of x.direct_imports)(nodes.includes(dep)?edges:external).push({from:x.module,to:dep});
  check("literal58-node94-edge source graph",new Set(nodes).size===58&&edges.length===94&&JSON.stringify(nodes)===JSON.stringify(packet.literal_import_graph.nodes)&&JSON.stringify(edges)===JSON.stringify(packet.literal_import_graph.edges)&&JSON.stringify(external)===JSON.stringify(packet.literal_import_graph.external_edges));
  check("all declared context imports parse literally",ctx.every(x=>JSON.stringify(x.direct_imports)===JSON.stringify(Array.from(x.complete_text.matchAll(/^import ([^\n]+)$/gm),m=>m[1]))));
  check("only inherited Std external import",external.length===1&&external[0].to==="Std");
  check("all90 parent import edges literal prefix",JSON.stringify(edges.slice(0,90))===JSON.stringify(c.graph.parent.edges));
  check("three shared physical-supplier dependency records literal",c.source_context.complete_overlap_joins.length===3&&c.source_context.complete_overlap_joins.every(x=>x.literal_complete_record&&ctx.find(y=>y.module===x.module).pin.blob===x.pin.blob));
  check("no new context rebase or original dependency row",c.source_context.no_original_dependency_additions===true&&c.source_context.new_rebases.length===0);
  check("both external called public headers are exact source substrings",packet.complete_called_public_interfaces.length===2&&packet.complete_called_public_interfaces.every(x=>ctx.find(y=>y.module===x.module).complete_text.includes(x.complete_source_header)));
  check("source and audit options identical to parent",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(c.complete_parent_source.match(/^set_option .+$/gm))&&JSON.stringify(a.match(/^set_option .+$/gm))===JSON.stringify(c.complete_parent_audit.match(/^set_option .+$/gm)));
  check("no proof escapes or raised resources",!(/\b(sorry|admit|native_decide|by_contra)\b/.test(s+a))&&!/maxHeartbeats|maxRecDepth|debug.skipKernelTC|axiom\s/.test(s));
  check("all current artifacts remain source only",packet.status==="SOURCE_ONLY_NOT_RUN"&&packet.native.status==="NOT_RUN"&&Object.values(packet.actions).every(x=>x===false));
  return {checks,count:checks.length,all_pass:checks.every(x=>x.pass)};
}