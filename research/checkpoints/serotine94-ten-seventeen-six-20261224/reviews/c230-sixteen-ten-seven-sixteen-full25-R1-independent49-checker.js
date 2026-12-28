function reviewSixteenTenSevenSixteen(subject, prep, peer, baselineRaw, H) {
  const checks=[], check=(id,x)=>checks.push({id,pass:Boolean(x)}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=(raw,p)=>H.git(raw)===p.blob&&H.bytes(raw)===p.bytes&&H.sha256(raw)===p.sha256;
  const src=subject.complete_source,audit=subject.complete_audit,v=subject.conservation.complete,ctx=subject.complete_source_context;
  const parent=ctx.find(r=>r.module==="P196.Direct196Nongrowth.SixteenTenZeroFiveOlderSteps"),parentRaw=parent.complete_text;
  const fitDonor=prep.complete_source_context.find(r=>r.pin.blob===v.separate_fit_helper_reuse.donor.blob);
  function decs(t){const ms=[...t.matchAll(/^(private theorem|theorem|def) ([A-Za-z0-9_]+)\b/gm)];return ms.map((m,i)=>({kind:m[1],name:m[2],text:t.slice(m.index,i+1<ms.length?ms[i+1].index:t.indexOf("\nend ",m.index)).trimEnd()}));}
  const d=decs(src),pd=decs(parentRaw),pub=d.filter(x=>x.kind==="theorem"),defs=d.filter(x=>x.kind==="def"),priv=d.filter(x=>x.kind==="private theorem");
  const norm=t=>t.replace(/\s+/g," ").trim(),header=t=>t.slice(0,t.indexOf(" := by"));
  function binders(h){const names=[];let i=h.indexOf("\n");while(i<h.length){if(h[i]===":")break;if(h[i]!=="("){i++;continue;}let depth=1,j=i+1;for(;j<h.length&&depth;j++){if(h[j]==="(")depth++;if(h[j]===")")depth--;}const text=h.slice(i+1,j-1);names.push(...text.slice(0,text.indexOf(":")).trim().split(/\s+/));i=j;}return names;}
  check("selected R1 complete identity",identity(src,subject.source));
  check("unchanged audit complete identity",identity(audit,subject.audit));
  check("complete conservation identity",identity(JSON.stringify(v,null,2)+"\n",subject.conservation.pin));
  check("paper argument identity",identity(subject.paper_argument.complete,subject.paper_argument.pin));
  check("five complete source identities",ctx.length===5&&ctx.every(r=>identity(r.complete_text,r.pin)));
  check("context embeds exact selected pair",ctx[4].complete_text===src&&eq(ctx[4].pin,subject.source)&&ctx[4].audit.complete_text===audit&&eq(ctx[4].audit.pin,subject.audit));
  check("literal construction context",eq(v.literal_context,ctx)&&eq(v.literal_import_graph,subject.literal_import_graph));
  const imports=t=>[...t.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  check("every direct import exact",ctx.every(r=>eq(imports(r.complete_text),r.direct_imports))&&eq(imports(src),subject.direct_imports));
  const edges=ctx.flatMap(r=>r.direct_imports.filter(i=>i!=="Std").map(i=>({from:r.module,to:i})));
  check("five nodes five project edges",edges.length===5&&eq(edges,subject.literal_import_graph.edges)&&eq(ctx.map(r=>r.module),subject.literal_import_graph.nodes));
  check("external Std edge exact",eq(subject.literal_import_graph.external_edges,[{from:ctx[0].module,to:"Std"}]));
  check("four prior context records literal",ctx.slice(0,4).every(r=>eq(r,prep.complete_source_context.find(p=>p.module===r.module))));
  check("three full original descriptors literal",subject.original_dependency_reuse.length===3&&eq(subject.original_dependency_reuse,prep.accepted_original_imports)&&eq(v.original_dependency_reuse,subject.original_dependency_reuse));
  check("three original source/object bindings literal",eq(v.exact_original_source_object_bindings,prep.exact_source_object_bindings)&&v.preserved_original_provider_rows===3);
  check("original bytes join to complete source context",subject.original_dependency_reuse.every(r=>{const c=ctx.find(c=>c.module===r.module);return c.pin.bytes===r.source.bytes&&c.pin.sha256===r.source.sha256&&eq(c.direct_imports,r.direct_imports);}));
  check("parent peer57 exact source/audit",peer.all_checks_pass===true&&peer.subjects.source.blob===parent.pin.blob&&peer.subjects.audit.blob===parent.audit.pin.blob);
  check("one full25 public endpoint",pub.length===1&&subject.public_interfaces.length===1&&subject.public_interfaces[0].explicit_inputs===25);
  check("two definitions and seventeen private helpers",defs.length===2&&priv.length===17);
  const api=subject.public_interfaces[0],h=header(pub[0].text),args=binders(h),ah=audit.slice(audit.indexOf("example"),audit.indexOf(" := by"));
  check("complete public header exact",h===api.complete_source_header&&eq(args,api.ordered_inputs)&&args.length===25);
  check("complete source/audit type match",ah===api.complete_audit_header&&norm(ah)===norm(h.replace(/^theorem\s+\S+/,"example")));
  const application=audit.slice(audit.indexOf("  exact ")+8,audit.indexOf("\n\n#check")).trim();
  check("ordered full25 application",norm(application)===api.name+" "+args.join(" ")&&norm(application)===norm(api.complete_audit_application));
  check("qualified check and axiom query",audit.includes("#check "+api.name)&&audit.includes(api.qualified_axiom_query)&&api.qualified_axiom_query==="#print axioms "+api.name);
  check("single predecessor module import",eq(subject.direct_imports,[parent.module]));
  check("source and audit default options",src.includes("set_option autoImplicit false\nset_option Elab.async false")&&audit.includes("set_option autoImplicit false\nset_option Elab.async false")&&!/^set_option (maxHeartbeats|maxRecDepth)/m.test(src));
  check("no trust bypass or actual witness choices",!/\b(sorry|admit|native_decide|canonical_exists|previous_columns|physical_step_of_orbit)\b|^axiom /m.test(src));
  const cp=v.literal_private_reuse.copies;
  check("seven complete literal helper copies",cp.length===7&&cp.every(c=>{const at=parentRaw.indexOf(c.complete_text);return at===c.source_code_unit_start&&H.bytes(parentRaw.slice(0,at))===c.source_byte_start&&identity(parentRaw,c.source)&&H.bytes(c.complete_text)===c.bytes&&H.sha256(c.complete_text)===c.sha256&&src.includes(c.complete_text);}));
  check("seven declaration bodies identical",priv.filter(n=>pd.some(o=>o.name===n.name&&o.text===n.text)).length===7);
  const fit=v.separate_fit_helper_reuse.complete,ft=fitDonor.complete_text;
  check("separate source-fit donor exact",identity(ft,v.separate_fit_helper_reuse.donor)&&ft.slice(fit.source_code_unit_start,fit.source_code_unit_end)===fit.complete_source&&src.includes(fit.complete_source));
  check("source-fit UTF8 offsets and hash",H.bytes(ft.slice(0,fit.source_code_unit_start))===fit.source_byte_start&&H.bytes(ft.slice(0,fit.source_code_unit_end))===fit.source_byte_end&&H.bytes(fit.complete_source)===fit.bytes&&H.sha256(fit.complete_source)===fit.sha256);
  check("two imported public carry definitions exact",v.whole_imported_public_definitions.length===2&&v.whole_imported_public_definitions.every(x=>{const at=parentRaw.indexOf(x.complete_text);return identity(parentRaw,x.source)&&at===x.source_code_unit_start&&H.bytes(parentRaw.slice(0,at))===x.source_byte_start&&H.bytes(x.complete_text)===x.bytes&&H.sha256(x.complete_text)===x.sha256;}));
  const transformResults=[];
  for(const t of v.transformations){let f=t.complete_before;let unique=true;for(const [before,after]of t.ordered_replacements){unique&&=f.split(before).length===2;f=f.replace(before,after);}const forward=f===t.complete_after;for(const [before,after]of [...t.ordered_replacements].reverse()){unique&&=f.split(after).length===2;f=f.replace(after,before);}transformResults.push({name:t.name,operations:t.ordered_replacements.length,unique,forward,inverse:f===t.complete_before});}
  check("two complete helper transformations",v.transformations.length===2&&transformResults.every(x=>x.unique&&x.forward&&x.inverse));
  check("helper transformed texts fit parent/new source",v.transformations.every(t=>identity(parentRaw,t.donor)&&parentRaw.includes(t.complete_before)&&src.includes(t.complete_after)));
  check("five plus seven exact helper substitutions",eq(transformResults.map(x=>x.operations),[5,7]));
  const parts=v.source_construction.ordered_parts;
  check("all eight construction parts exact",parts.length===8&&parts.every(x=>H.bytes(x.complete)===x.bytes&&H.sha256(x.complete)===x.sha256));
  check("whole selected source assembled",parts.map(x=>x.complete).join("")===src);
  check("complete audit construction exact",v.audit_construction.complete===audit&&eq(v.audit_construction.interfaces,subject.public_interfaces));
  const fix=v.source_review_correction;
  check("unselected original source exact",identity(baselineRaw,fix.baseline));
  check("one source correction forward and inverse",baselineRaw.split(fix.from).length===2&&src.split(fix.to).length===2&&baselineRaw.replace(fix.from,fix.to)===src&&src.replace(fix.to,fix.from)===baselineRaw&&identity(src,fix.selected));
  check("correction is decide to omega only",fix.from.replace("(by decide)","(by omega)")===fix.to&&H.bytes(baselineRaw)-H.bytes(src)===1);
  check("public header and complete audit unchanged by correction",header(decs(baselineRaw).find(x=>x.kind==="theorem").text)===h&&audit===v.audit_construction.complete);
  check("nine complete called public headers",subject.called_public_APIs.length===9&&subject.called_public_APIs.every(x=>{const r=ctx.find(r=>r.module===x.source_module),at=r.complete_text.indexOf(x.complete_header);return identity(r.complete_text,x.source_pin)&&at===x.source_code_unit_start&&H.bytes(r.complete_text.slice(0,at))===x.source_byte_start&&H.bytes(x.complete_header)===x.header_bytes&&H.sha256(x.complete_header)===x.header_sha256;}));
  const data=defs.find(x=>x.name==="SixteenTenSevenSixteenData").text.split(":=")[1].trim(),fields=data.split("∧").map(norm);
  const expected=[
   "Admissible LE e","Admissible LF f","Admissible LG g","Admissible LH h","Admissible LI i",
   "PhysicalStep e c LE LC","PhysicalStep f e LF LE","PhysicalStep g f LG LF","PhysicalStep h g LH LG","PhysicalStep i h LI LH",
   "B ≤ 1","Prefix c LC 16 10 (7 + 9 * B)",
   "NongrowingThreeData e LE LC 8 5 (3 + 5 * B) 0 0 0 0 0 (1 - B)",
   "NongrowingThreeData f LF LE 4 2 (11 + 3 * B) 0 0 1 0 1 (1 - B)",
   "NongrowingThreeData g LG LF 2 1 (5 + 2 * B) 0 0 0 0 0 (1 - B)",
   "NongrowingThreeData h LH LG 1 0 (12 + B) 0 0 1 0 1 1",
   "GrowingTenNineBitData i LI LH B"
  ];
  check("whole seventeen-field result literal",eq(fields,expected));
  check("seventeen-field final constructor order",src.includes("exact ⟨haE, haF, haG, haH, haI, ec, fe, gf, hg, ih, bit, prefixData,\n    eData, fData, gData, hData, iData⟩"));
  const growing=defs.find(x=>x.name==="GrowingTenNineBitData").text;
  check("final growth width and all carry ports retained",growing.includes("4 ≤ L ∧ N = L + 1 ∧ carry p L = 1")&&growing.includes("Prefix p L 10 9 (2 + B)")&&growing.includes("carry p 1 = 1 ∧ carry p 2 = 1 ∧ carry p 3 = 0")&&growing.includes("carry p (L - 1) = 0 ∧ carry p (L - 2) = 0")&&growing.trimEnd().endsWith("carry p (L - 3) ≤ 1"));
  const body=pub[0].text;
  check("critical width via same e odd center",body.includes("physical_even_head_second e c LE LC 8 5 0")&&body.includes("by_cases widthThree : LE = 3")&&body.includes("have centerEven := haE.2.2.2.2 1 (by omega) (by omega)")&&!body.includes("input_width_ge_four"));
  check("all four nongrowing rows use same supplied maps",body.includes("physical_zero_ports_third e c LE LC")&&body.includes("physical_high_one_third f e LF LE")&&body.includes("physical_zero_ports_third g f LG LF")&&body.includes("physical_high_one_third h g LH LG"));
  check("same final ih map and B retained",body.includes("physical_one_zero_twelve_bit i h LI LH B haI ih bit hData.2.2.2.1"));
  check("same source fit before middle mode calls",["F","G","H"].every(n=>body.indexOf("have sourceFit"+n)<body.indexOf("have "+n.toLowerCase()+"NG")));
  const scalar=subject.scalar_corroboration.complete_rows;
  check("twelve retained row instances and free final high3",scalar.length===12&&[0,1].every(B=>{const rows=scalar.filter(r=>r.B===B);return rows.length===6&&rows.filter(r=>r.name==="i").length===2&&eq(rows.filter(r=>r.name==="i").map(r=>r.hi[2]),[0,1]);})&&scalar.every(r=>r.occurrence_claim===false));
  check("source-only native boundary",subject.native.status==="NOT_RUN"&&subject.native.acceptance_claim===false&&v.scope.global_occurrence_claim===false&&v.scope.new_width_assumption===false);
  return {checks,check_count:checks.length,all_pass:checks.every(x=>x.pass),full_inputs:args,complete_public_header:h,transformation_results:transformResults,independently_derived_graph:{nodes:ctx.map(r=>r.module),edges},result_fields:fields,correction:{before:fix.from,after:fix.to,baseline:fix.baseline,selected:fix.selected}};
}
