function extract(raw,module,pin){
 const re=/^(?:@\[[^\]\n]+\]\s+)?(?:(private|protected)\s+)?(?:(noncomputable)\s+)?(def|theorem|lemma|abbrev|structure|inductive|instance)\s+([A-Za-z0-9_]+)/gm;
 const matches=[...raw.matchAll(re)];
 return matches.map((m,i)=>{
  let block=raw.slice(m.index,matches[i+1]?.index??raw.length);
  const stop=block.search(/\n(?:\/--|\/-!|#print axioms|end(?:\s|$))/);if(stop>=0)block=block.slice(0,stop);
  block=block.trimEnd();
  let depth=0,cut=block.length;
  for(let j=m[0].length;j<block.length;j++){const ch=block[j];if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(depth===0&&(block.slice(j,j+2)===":="||/^where\b/.test(block.slice(j)))){cut=j;break;}}
  const header=block.slice(0,cut).trimEnd(),start=header.replace(/^@\[[^\]\n]+\]\s+/,""),prefix=(m[1]?m[1]+" ":"")+(m[2]?m[2]+" ":"")+m[3]+" "+m[4],rest=start.slice(prefix.length).trim();
  depth=0;let colon=-1;for(let j=0;j<rest.length;j++){if("([{".includes(rest[j]))depth++;else if(")]}".includes(rest[j]))depth--;else if(rest[j]===":"&&depth===0){colon=j;break;}}
  const binders=colon>=0?rest.slice(0,colon).trim():"",return_type=colon>=0?rest.slice(colon+1).trim():rest;
  return {module,source:pin,name:module+"."+m[4],local_name:m[4],kind:m[3],visibility:m[1]||"public",header,binders,return_type,full_type:binders?"∀ "+binders+",\n  "+return_type:return_type,source_start_utf16:m.index,source_end_utf16:m.index+block.length,complete_declaration:block};
 });
}

function checkH5(x,H) {
 const checks=[], add=(id,pass)=>checks.push({id,pass:!!pass}), eq=(id,a,b)=>add(id,H.equal(a,b)), pin=(id,s,p)=>eq(id,H.textPin(s),p);
 const norm=s=>s.replace(/\s+/g," ").trim(),imps=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 function header(s){let depth=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))depth++;else if(")]}".includes(s[j]))depth--;else if(depth===0&&(s.slice(j,j+2)===":="||/^where\b/.test(s.slice(j))||/^\n\s*\|/.test(s.slice(j))))return s.slice(0,j).trimEnd();}return s.trimEnd();}
 const a=x.api,c=x.closure,o=x.overlay,subject=a.subject,raw=x.source,mod=subject.module,ms=new Map(c.modules.map(m=>[m.module,m]));
 pin("subject.full_identity",raw,subject.source);eq("subject.complete_api_text",raw,subject.source_text);eq("subject.native_pending",subject.status,"UNCOMPILED_SOURCE_ONLY");
 eq("subject.one_import",imps(raw),["P196.OriginalArithmeticGuard.GrowingCollarThirdStep"]);
 eq("subject.import_metadata",subject.imports,imps(raw));
 eq("api.closure_pin",a.complete_source_closure.bundle,x.pins.closure);eq("api.provider_overlay",a.current_provider_overlay,x.pins.overlay);
 eq("api.driver_pin",a.imported_type_driver.source,x.pins.driver);eq("api.driver_text",a.imported_type_driver.source_text,x.driver);
 eq("api.draft_inverse",a.source_draft_inverse,x.pins.draft_inverse);eq("api.sdk_inverse",a.sdk_reference_inverse,x.pins.sdk_inverse);
 eq("api.history_extract",a.saved_history_extract,x.pins.history_extract);
 const parsed=extract(raw,mod,subject.source),pub=parsed.filter(d=>d.visibility==="public");
 eq("source.declaration_count",parsed.length,25);eq("source.public_count",pub.length,16);eq("source.private_count",parsed.length-pub.length,9);
 eq("api.own_names",a.own_declarations.map(d=>d.name),parsed.map(d=>d.local_name));
 for(const d of a.own_declarations){
  const fresh=parsed.find(e=>e.local_name===d.name),id="own."+d.name;
  eq(id+".kind",d.kind,fresh?.kind);eq(id+".visibility",d.modifier,fresh?.visibility);
  eq(id+".complete_header",d.full_header,fresh?.header);
  eq(id+".literal_interval",raw.slice(d.start,d.end),d.full_declaration);
  pin(id+".header_identity",d.full_header,d.header_pin);pin(id+".declaration_identity",d.full_declaration,d.declaration_pin);
 }
 eq("public.catalogue_names",a.public_contracts.map(d=>d.name),pub.map(d=>d.local_name));
 for(const d of a.public_contracts){
  const f=pub.find(p=>p.local_name===d.name);
  eq("public.full_type."+d.name,d.full_type,f?.full_type);
  eq("public.complete_declaration."+d.name,d.full_declaration,a.own_declarations.find(z=>z.name===d.name)?.full_declaration);
 }
 const starts=[...x.driver.matchAll(/^example\b/gm)];
 eq("driver.example_count",starts.length,16);
 for(let i=0;i<pub.length;i++)eq("driver.full_type."+pub[i].local_name,norm(header(x.driver.slice(starts[i]?.index,starts[i+1]?.index??x.driver.length))),norm("example : "+pub[i].full_type));
 pin("driver.identity",x.driver,x.pins.driver);eq("driver.imports",imps(x.driver),[mod]);
 add("driver.child_namespace",x.driver.includes("namespace "+mod+".PublicTypeAudit\n"));
 add("driver.noncomputable",x.driver.includes("noncomputable section\n"));
 const sourceAud=[...raw.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),driverAud=[...x.driver.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 eq("audits.count",sourceAud.length,13);eq("audits.literal",a.ordered_audits.map(d=>d.literal),sourceAud);
 eq("audits.expected",a.ordered_audits.map(d=>d.expected_output),sourceAud.map(n=>mod+"."+n));
 eq("audits.driver_order",driverAud,a.ordered_audits.map(d=>d.expected_output));
 for(const d of a.ordered_audits)eq("audit.allowed."+d.literal,d.allowed_axioms,["propext","Classical.choice","Quot.sound"]);
 add("source.no_admitted_proof",!/\b(?:sorry|admit|native_decide)\b/.test(raw));add("source.no_axiom",!/^\s*axiom\b/m.test(raw));
 const project=[],sdk=[];
 for(const m of c.modules){
  pin("closure.source."+m.module,m.source_text,m.source);
  eq("closure.imports."+m.module,m.imports,imps(m.source_text));
  const prior=x.independentGraph.modules.find(z=>z.module===m.module);
  eq("closure.independent_source."+m.module,m.source,prior?.source);
  for(const im of m.imports)(ms.has(im)?project:sdk).push([m.module,im]);
 }
 const es=xs=>xs.map(v=>JSON.stringify(v)).sort();
 eq("closure.project_edges",es(project),es(c.edges.filter(e=>e.kind==="project").map(e=>[e.from,e.to])));
 eq("closure.sdk_edges",es(sdk),es(c.edges.filter(e=>e.kind==="sdk").map(e=>[e.from,e.to])));
 eq("closure.independent_graph",es(project),es(x.independentGraph.project_edges));eq("closure.sdk_std",sdk,[["P196.Foundations.LychrelDigitSums","Std"]]);
 eq("closure.counts",c.counts,{whole_sources:15,actual_providers:14,own_sources:1,project_edges:17,sdk_edges:1});
 eq("closure.unique_modules",new Set(c.modules.map(m=>m.module)).size,15);
 eq("closure.current_overlay",c.current_overlay,x.pins.overlay);
 eq("providers.count",o.providers.length,14);eq("providers.cache",o.current_authority.cache,x.pins.cache);
 const cm=new Map(x.cache.restored_rows.map(p=>[p.module,p]));
 for(const p of o.providers){
  const r=cm.get(p.module),id="provider."+p.module;
  add(id+".cache_member",!!r);eq(id+".source",p.source,r?.source);eq(id+".object",p.object,r?.object);
  eq(id+".full_receipt_custody",p.original_receipt_and_custody,r);
  eq(id+".cache_pin",p.current_cache,x.pins.cache);
  eq(id+".closure_source",p.source,ms.get(p.module)?.source);eq(id+".closure_object",p.object,ms.get(p.module)?.object);
  eq(id+".status",p.current_status,"ACTUAL_PASS_OBJECT_RESTORED_IN_GUARD11");
 }
 eq("providers.unique",new Set(o.providers.map(p=>p.module)).size,14);
 eq("providers.exact_dependency_set",o.providers.map(p=>p.module).sort(),c.modules.filter(m=>m.module!==mod).map(m=>m.module).sort());
 eq("providers.native_status",o.own_status,"UNCOMPILED_SOURCE_ONLY");
 eq("contracts.count",a.direct_defining_contracts.length,21);
 for(const d of a.direct_defining_contracts){
  const m=ms.get(d.module),id="contract."+d.qualified_name;
  eq(id+".source",d.source,m?.source);
  eq(id+".literal_interval",m?.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(id+".complete_header",header(d.full_declaration),d.full_header);
  pin(id+".header_identity",d.full_header,d.header_identity);pin(id+".declaration_identity",d.full_declaration,d.declaration_identity);
  if(d.provider_object)eq(id+".object_binding",d.provider_object,ms.get(d.module)?.object);
 }
 const d=x.draftInverse;
 pin("draft.before",d.before_source,d.before);pin("draft.after",d.after_source,d.after);
 eq("draft.one_whole_operation",d.operations.length,1);eq("draft.operation",d.operations[0].operation,"replace_whole_source");
 eq("draft.literal_before",d.operations[0].before,d.before_source);eq("draft.literal_after",d.operations[0].after,d.after_source);eq("draft.offset",d.operations[0].start_utf16,0);
 eq("draft.before_sdk",d.after_source,x.sdkInverse.before_source);
 const si=x.sdkInverse;
 pin("sdk.before_identity",si.before_source,si.before);pin("sdk.after_identity",si.after_source,si.after);eq("sdk.current_source",si.after_source,raw);
 eq("sdk.one_rule",si.operations.length,1);const op=si.operations[0];
 eq("sdk.old_name",op.before,"List.replicate_add");eq("sdk.current_name",op.after,"← List.replicate_append_replicate");
 eq("sdk.exact_occurrences",si.before_source.split(op.before).length-1,2);eq("sdk.forward",si.before_source.split(op.before).join(op.after),si.after_source);
 eq("sdk.reverse",si.after_source.split(op.after).join(op.before),si.before_source);
 const old=extract(si.before_source,mod,si.before);
 for(const q of parsed){const p=old.find(e=>e.local_name===q.local_name);eq("sdk.preserved_header."+q.local_name,q.header,p?.header);if(!["stock_transfer","fifth_eight_positive"].includes(q.local_name))eq("sdk.preserved_body."+q.local_name,q.complete_declaration,p?.complete_declaration);}
 eq("sdk.reference_blob",H.textPin(x.sdkRaw).git_blob,si.reference.git_blob);
 add("sdk.exact_lemma",x.sdkRaw.includes("@[simp] theorem replicate_append_replicate : replicate n a ++ replicate m a = replicate (n + m) a"));
 add("sdk.old_name_absent",!/\breplicate_add\b/.test(x.sdkRaw));
 const ai=x.addition;
 eq("addition.empty_before",ai.before,{exists:false,content:""});eq("addition.current_source",ai.after.source,subject.source);eq("addition.full_content",ai.after.content,raw);eq("addition.provider_edits",ai.existing_provider_source_edits,0);
 eq("addition.single_operation",ai.operations,[{operation:"add_exact_module",source:subject.source}]);
 eq("history.reference",x.history.original,x.authorInputs.historical_full_saved_history);
 eq("history.rows",x.history.rows.length,24);eq("history.stored_count",x.history.rows.reduce((n,r)=>n+r.stored.length,0),72);
 eq("history.read_only_operation",x.history.operation,"literal field selection only, no transition recomputation");
 eq("index.source",x.index.source,subject.source);eq("index.api",x.index.api,x.pins.api);eq("index.driver",x.index.driver,x.pins.driver);
 eq("index.closure",x.index.whole_source_bundle,x.pins.closure);eq("index.overlay",x.index.current_overlay,x.pins.overlay);
 const expected=new Map(x.index.files.map(r=>[x.map.root+"/"+r.path,r.pin]));expected.set(x.map.root+"/INDEX.json",x.pins.index);
 eq("map.base_count",x.map.entries.length,16);eq("map.append_count",x.append.entries.length,2);eq("map.append_base",x.append.base_map,x.pins.map);
 expected.set(x.map.root+"/MAP.json",x.pins.map);expected.set(x.map.root+"/HANDOFF.json",x.pins.handoff);
 for(const e of [...x.map.entries,...x.append.entries]){
  eq("map.pin."+e.path,e.pin,expected.get(e.path));eq("map.sha."+e.path,e.sha,e.pin.git_blob);eq("map.mode."+e.path,[e.mode,e.type],["100644","blob"]);
 }
 eq("map.unique_paths",new Set([...x.map.entries,...x.append.entries].map(e=>e.path)).size,18);
 eq("handoff.source",x.handoff.source,subject.source);eq("handoff.api",x.handoff.api,x.pins.api);
 eq("author.total",x.authorChecks.total,x.authorChecks.checks.length);eq("author.failures",x.authorChecks.failures,[]);
 for(const [k,v]of Object.entries(a.execution))eq("execution."+k,v,0);
 return {schema:"P196_H5_EIGHTEEN_DISTINCT_CHECKS_V1",comparisons:checks.length,open_findings:checks.filter(c=>!c.pass).length,checks,source_execution:0,provider_execution:0,trajectory_recomputation:0};
}