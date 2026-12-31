
function extractSimpleLeanModule(raw,module,source,P){
 const ns=(raw.match(/^namespace\s+([A-Za-z0-9_.]+)/m)||[])[1];
 if(!ns)throw new Error("namespace missing: "+module);
 const matches=[...raw.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];
 const records=matches.map((m,i)=>{
  let end=i+1<matches.length?matches[i+1].index:raw.length;
  const tail=raw.slice(m.index,end);const stop=tail.search(/^#print axioms|^end\s/m);if(stop>=0)end=m.index+stop;
  const before=raw.slice(m.index,end);const doc=before.search(/\n\/--[\s\S]*?-\s*\/\s*$/);if(doc>=0)end=m.index+doc;
  const full=raw.slice(m.index,end).trimEnd()+"\n";
  const delim=m[2]==="structure"?full.indexOf(" where"):full.indexOf(":=");
  if(delim<0)throw new Error("declaration delimiter missing: "+m[3]);
  const fullType=full.slice(0,delim).trimEnd();
  return {module,name:m[3],qualified_name:ns+"."+m[3],kind:m[2],visibility:m[1]||"public",full_type:fullType,full_declaration:full,source,declaration_identity:{...P.textPin(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"},source_start_utf16:m.index};
 });
 return {namespace:ns,imports:[...raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),options:[...raw.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]),audits:[...raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>({name:m[1],qualified_name:m[1].startsWith(ns+".")?m[1]:ns+"."+m[1],command:m[0]})),declarations:records,qualification:"Text inventory extractor for the two single-namespace subjects only; not a Lean parser or elaborator."};
}


function reviewSixNinth(input,P){
 const checks=[];function ck(id,ok){checks.push({id,pass:!!ok});}function eq(id,a,b){ck(id,P.equal(a,b));}
 function pin(id,raw,p){const got=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])eq(id+"."+k,got[k],p[k]);}
 const A=input.api.parsed,B=A.current_boundary,PA=input.parentApi.parsed,I=input.inverse.parsed;
 for(const [k,v] of Object.entries(input.artifacts)){pin("input."+k,v.raw,v.identity);ck("input."+k+".readback",v.readback===true);}
 const wholes=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(B.nodes.map(x=>[x.module,x]));
 eq("own.count",A.own_declarations.length,34);eq("retained.count",A.retained_defining_contracts.length,641);
 eq("whole.count",A.whole_sources.length,45);eq("whole.unique",wholes.size,45);
 const parsed=A.subjects.map((s,i)=>{
   pin("subject."+i,s.full_source,s.source);eq("subject."+i+".direct",s.full_source,input.subjects[i].raw);
   const p=extractSimpleLeanModule(s.full_source,s.module,s.source,P);
   eq("subject."+i+".imports",p.imports,s.imports);eq("subject."+i+".options",p.options.map(x=>x.replace(/^set_option /,"")),s.options);
   eq("subject."+i+".audit_order",p.audits.map(x=>x.name),s.audits);
   for(const d of p.declarations){
     const found=A.own_declarations.find(x=>x.module===d.module&&x.name===d.name);
     ck("own."+d.name+".record",!!found);if(!found)continue;
     for(const k of ["module","name","qualified_name","kind","visibility","full_type","source_start_utf16"])eq("own."+d.name+"."+k,d[k],found[k]);
     eq("own."+d.name+".full_body",d.full_declaration.trimEnd(),found.full_declaration.trimEnd());
   }return p;
 });
 eq("audit.total",parsed.reduce((s,p)=>s+p.audits.length,0),18);
 for(const w of A.whole_sources){
   pin("whole."+w.module,w.full_source,w.source);
   eq("whole."+w.module+".imports",[...w.full_source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),w.imports);
   if(nodes.has(w.module))eq("whole."+w.module+".node_pin",w.source,nodes.get(w.module).source);
   else ck("whole."+w.module+".context_exception",A.supporting_context_modules.includes(w.module));
 }
 const allDecls=[...A.own_declarations,...A.retained_defining_contracts];
 for(const [i,d] of allDecls.entries()){
   const w=wholes.get(d.module);ck("declaration."+i+".whole",!!w);if(!w)continue;
   eq("declaration."+i+".source",d.source,w.source);
   ck("declaration."+i+".full_body_occurrence",w.full_source.includes(d.full_declaration));
   ck("declaration."+i+".header_occurrence",w.full_source.includes(d.full_type));
   pin("declaration."+i+".identity",d.full_declaration,d.declaration_identity);
   ck("declaration."+i+".visibility",d.visibility==="private"?d.full_type.startsWith("private "):d.visibility==="protected"?d.full_type.startsWith("protected "):!d.full_type.startsWith("private "));
 }
 const parentWholes=new Map(PA.whole_sources.map(x=>[x.module,x]));
 for(const [module,w] of parentWholes){const now=wholes.get(module);ck("parent.whole."+module+".retained",!!now);if(now){eq("parent.whole."+module+".source",now.source,w.source);eq("parent.whole."+module+".body",now.full_source,w.full_source);}}
 for(const [i,d] of [...PA.own_declarations,...PA.retained_defining_contracts].entries()){
   const cur=A.retained_defining_contracts.find(x=>x.module===d.module&&x.name===d.name&&x.source.git_blob===d.source.git_blob);
   ck("parent.declaration."+i+".retained",!!cur);if(cur){eq("parent.declaration."+i+".header",cur.full_type,d.full_type);eq("parent.declaration."+i+".body",cur.full_declaration,d.full_declaration);}
 }
 const comp=I.partial_actual_completion;
 pin("partial",input.partial.raw,comp.before);pin("completed",input.subjects[1].raw,comp.after);
 eq("partial.whole_insert",input.partial.raw.slice(0,comp.offset_utf16)+comp.inserted_body+input.partial.raw.slice(comp.offset_utf16),input.subjects[1].raw);
 eq("partial.whole_reverse",input.subjects[1].raw.slice(0,comp.offset_utf16)+input.subjects[1].raw.slice(comp.offset_utf16+comp.inserted_body.length),input.partial.raw);
 eq("inverse.new_count",I.new_sources.length,2);
 I.new_sources.forEach((s,i)=>{eq("inverse.new."+i+".source",s.source,A.subjects[i].source);eq("inverse.new."+i+".body",s.full_source,A.subjects[i].full_source);});
 I.parent_sources.forEach((s,i)=>eq("inverse.parent."+i+".source",s.source,PA.subjects.find(p=>p.module===s.module)?.source));


 const registry=new Map(input.registry.parsed.map(x=>[x.module,x])),selection=new Map(input.selection.parsed.subjects.map(x=>[x.module,x])),consumed=new Set(input.ledger.parsed.consumed_source_ids);
 eq("boundary.registry",B.registry,input.registry.identity);eq("boundary.consumption",B.consumption,input.ledger.identity);
 eq("boundary.nodes",B.nodes.length,576);eq("boundary.unique_nodes",nodes.size,576);
 const expectedEdges=[];const statusRows=[];const counts={accepted:0,selected60:0,outside:0};
 for(const n of B.nodes){
   const r=registry.get(n.module),s=selection.get(n.module),w=wholes.get(n.module);
   const accepted=r?.source.git_blob===n.source.git_blob,selected=s?.source.git_blob===n.source.git_blob;
   const classification=accepted?"ACCEPTED1038_RESTORE_ONLY":selected?"NATIVE60_SELECTED_ORIGINAL_OUTCOME_UNKNOWN":"SOURCE_ONLY_OUTSIDE_NATIVE60";
   if(accepted){counts.accepted++;eq("accepted."+n.module+".source",n.source,r.source);eq("accepted."+n.module+".imports",n.imports,r.imports);}
   else if(selected){counts.selected60++;eq("selected."+n.module+".source",n.source,s.source);eq("selected."+n.module+".imports",n.imports,s.imports);ck("selected."+n.module+".not_preconsumed",!consumed.has(n.source.git_blob));}
   else{counts.outside++;ck("outside."+n.module+".whole",!!w);ck("outside."+n.module+".not_consumed",!consumed.has(n.source.git_blob));}
   statusRows.push({module:n.module,source:n.source,historical_status:n.status,historical_native60_selection_observed:n.native60_selection_observed??null,current_status:classification,native60_index:selected?s.index:null,native60_selection_observed:selected});
   for(const to of n.imports){const kind=nodes.has(to)?"project":"sdk";ck("import."+n.module+"->"+to+".resolves",kind==="project"||to==="Std"||to==="Lean");expectedEdges.push({from:n.module,to,kind});}
 }
 function edgeKey(e){return e.from+"\u0000"+e.to+"\u0000"+e.kind;}
 eq("boundary.exact_edges",expectedEdges.map(edgeKey).sort(),B.edges.map(edgeKey).sort());
 eq("boundary.project_edges",expectedEdges.filter(e=>e.kind==="project").length,1200);eq("boundary.sdk_edges",expectedEdges.filter(e=>e.kind==="sdk").length,31);
 eq("boundary.no_duplicate_edges",new Set(B.edges.map(edgeKey)).size,B.edges.length);
 const reachable=new Set(),active=new Set(),cycles=[];function visit(m){if(active.has(m)){cycles.push(m);return;}if(reachable.has(m))return;reachable.add(m);active.add(m);for(const d of nodes.get(m)?.imports||[])if(nodes.has(d))visit(d);active.delete(m);}
 A.subjects.forEach(s=>visit(s.module));eq("boundary.all_reachable",reachable.size,nodes.size);eq("boundary.no_cycles",cycles,[]);
 eq("boundary.status_counts",counts,{accepted:529,selected60:42,outside:5});
 eq("boundary.author_missing",B.missing,[]);eq("boundary.author_cycles",B.cycles,[]);
 for(const [i,a] of A.direct_private_helper_bindings.entries()){
   const bw=wholes.get(a.binding_module),tw=wholes.get(a.target_module),uw=wholes.get(a.use_module);
   ck("alias."+i+".binding_whole",!!bw);ck("alias."+i+".target_whole",!!tw);ck("alias."+i+".use_whole",!!uw);
   if(bw){eq("alias."+i+".binding_source",a.binding_source,bw.source);ck("alias."+i+".binding_body",bw.full_source.includes(a.full_binding));}
   if(tw){eq("alias."+i+".target_source",a.target_source,tw.source);ck("alias."+i+".target_body",tw.full_source.includes(a.target_declaration.full_declaration));}
   if(uw){eq("alias."+i+".use_source",a.use_source,uw.source);ck("alias."+i+".local_body",uw.full_source.includes(a.local_declaration.full_declaration));}
   eq("alias."+i+".target_visibility",a.target_declaration.visibility,"private");
   ck("alias."+i+".exact_module",a.full_binding.includes(String.fromCharCode(96)+a.target_module));ck("alias."+i+".exact_target",a.full_binding.includes(String.fromCharCode(96)+a.target_qualified_name));
   for(const [label,path] of [["binding",a.import_route],["target",a.target_import_route]])for(let j=0;j+1<path.length;j++)ck("alias."+i+"."+label+".edge."+j,nodes.get(path[j])?.imports.includes(path[j+1]));
 }
 eq("witness.prior_count",A.witnesses.prior.length,105);eq("witness.current_count",A.witnesses.current.length,105);
 eq("witness.identity_order",A.witnesses.current,A.witnesses.prior);eq("witness.parent_order",A.witnesses.prior,PA.witnesses.current);
 eq("witness.new_nats",A.witnesses.new_conditional_nat,["s67","e68","n68","r69","t66","r66","m67"]);
 eq("witness.new_bits",A.witnesses.new_conditional_bits,["J66","I66","J67","I67","I68"]);
 const oldOriginal=PA.own_declarations.find(d=>d.name==="OriginalProfile"),newOriginal=A.own_declarations.find(d=>d.name==="OriginalProfile");
 eq("caller.structure_binders",newOriginal.full_type,oldOriginal.full_type);
 eq("caller.original_assumptions",A.caller.unchanged_assumptions,A.caller.parent_unchanged_assumptions);
 const witnessArgs=A.witnesses.current.map(x=>x.name).join(" ");
 ck("caller.full_prior",newOriginal.full_declaration.includes("prior : Terminal69SixSeventhColumnRefined.OriginalProfile width rows base "+witnessArgs));
 const profile=A.own_declarations.find(d=>d.qualified_name===A.caller.profile_endpoint),value=A.own_declarations.find(d=>d.qualified_name===A.caller.value_endpoint);
 ck("caller.profile_scope",profile.full_type.includes(A.caller.unchanged_assumptions));ck("caller.value_scope",value.full_type.includes(A.caller.unchanged_assumptions));
 ck("caller.conditional_only",value.full_type.includes("(six : (Q rows base 69).getD 6 0=6)"));
 ck("caller.profile_keeps_conditional",newOriginal.full_declaration.includes("columns : (Q rows base 69).getD 6 0=6 →"));
 const act=A.subjects[1].full_source;
 for(const [id,fragment] of [
   ["width_internal","have hw9 : 9≤width := old.source.width_nine"],
   ["same_old67cut8","rw [←old.source.J67cut,←I67cut] at link67"],
   ["same_old68cut9","I68cut := old.I68cut"],
   ["no_trap_actual66_67","p66 t66 r66 I66 I67 hp66 tvalues q66 I66cut I67cut"],
   ["old_range69","⟨old.sharp_bounds.1,old.sharp_bounds.2.1⟩ no_trap"],
   ["old_history","exact ⟨old,columns,selected⟩"],
   ["typed_length","have length : (Q rows base 66).length=width := ports.1"],
   ["ordinary_trap","ShiftedColumnTrap.shifted_no_trap width (base+66)"],
   ["dual_trap","ShiftedColumnDualTrap.shifted_no_dual_trap width (base+66)"],
   ["actual_index9","9 (by decide) hw9 (low.trans lo) (dcut.symm.trans high)"]
 ])ck("binding."+id,act.includes(fragment));
 const pure=A.subjects[0].full_source;eq("certificate.kernel_syntax_occurrences",(pure.match(/decide \+kernel/g)||[]).length,2);
 return {schema:"P196_SIX_NINTH_INDEPENDENT_STATIC_CHECKS_V1",scope:"Static text/hash/import/caller comparisons; no Lean, finite-certificate or author-checker execution.",count:checks.length,checks,findings:checks.filter(x=>!x.pass),current_status_rows:statusRows,status_counts:counts};
}

