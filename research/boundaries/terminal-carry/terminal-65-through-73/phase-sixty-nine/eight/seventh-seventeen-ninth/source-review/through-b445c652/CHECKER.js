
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


function reviewSource3Ninth(input,P){
 const checks=[];function ck(id,ok){checks.push({id,pass:!!ok});}function eq(id,a,b){ck(id,P.equal(a,b));}
 function pin(id,raw,p){const got=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])eq(id+"."+k,got[k],p[k]);}
 const A=input.api.parsed,B=A.current_boundary,PA=input.parentApi.parsed,I=input.inverse.parsed;
 for(const [k,v] of Object.entries(input.artifacts)){pin("input."+k,v.raw,v.identity);ck("input."+k+".readback",v.readback===true);}
 const wholes=new Map(A.whole_sources.map(x=>[x.module,x])),nodes=new Map(B.nodes.map(x=>[x.module,x]));
 eq("own.count",A.own_declarations.length,59);eq("retained.count",A.retained_defining_contracts.length,614);
 eq("whole.count",A.whole_sources.length,43);eq("whole.unique",wholes.size,43);
 const parsed=A.subjects.map((s,i)=>{
   pin("subject."+i,s.full_source,s.source);eq("subject."+i+".direct",s.full_source,input.subjects[i].raw);
   const p=extractSimpleLeanModule(s.full_source,s.module,s.source,P);
   eq("subject."+i+".imports",p.imports,s.imports);eq("subject."+i+".options",p.options,s.options);
   eq("subject."+i+".audit_order",p.audits.map(x=>x.command),s.audits);
   eq("subject."+i+".audit_lines",p.audits.map(x=>x.command),s.audit_lines);
   eq("subject."+i+".qualified_audits",p.audits.map(x=>x.qualified_name),s.qualified_audits);
   for(const d of p.declarations){
     const found=A.own_declarations.find(x=>x.module===d.module&&x.name===d.name);
     ck("own."+d.name+".record",!!found);if(!found)continue;
     for(const k of ["module","name","qualified_name","kind","visibility","source_start_utf16"])eq("own."+d.name+"."+k,d[k],found[k]);
     const header=found.kind==="structure"?found.full_type.split(" where")[0].trimEnd():found.full_type.trimEnd();
     eq("own."+d.name+".header",d.full_type,header);
     eq("own."+d.name+".full_body",d.full_declaration.trimEnd(),found.full_declaration.trimEnd());
   }return p;
 });
 eq("audit.total",parsed.reduce((s,p)=>s+p.audits.length,0),38);
 eq("audit.per_subject",parsed.map(p=>p.audits.length),[31,7]);
 eq("own.per_subject",parsed.map(p=>p.declarations.length),[40,19]);
 for(const w of A.whole_sources){
   pin("whole."+w.module,w.full_source,w.source);
   eq("whole."+w.module+".imports",[...w.full_source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),w.imports);
   ck("whole."+w.module+".node",nodes.has(w.module));if(nodes.has(w.module))eq("whole."+w.module+".node_pin",w.source,nodes.get(w.module).source);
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
 eq("selected.count",A.selected_defining_contracts.length,42);
 for(const [i,d] of A.selected_defining_contracts.entries()){
   const w=wholes.get(d.module),ret=allDecls.find(x=>x.module===d.module&&x.name===d.name&&x.source.git_blob===d.source.git_blob);
   ck("selected.contract."+i+".whole",!!w);ck("selected.contract."+i+".retained",!!ret);
   if(w){eq("selected.contract."+i+".source",d.source,w.source);ck("selected.contract."+i+".body",w.full_source.includes(d.full_declaration));}
   if(ret){eq("selected.contract."+i+".type",d.full_type,ret.full_type);eq("selected.contract."+i+".record",d,ret);}
 }
 for(const w of PA.whole_sources){
   const now=wholes.get(w.module);ck("parent.whole."+w.module+".retained",!!now);if(now){eq("parent.whole."+w.module+".source",now.source,w.source);eq("parent.whole."+w.module+".body",now.full_source,w.full_source);}
 }
 for(const [i,d] of [...PA.own_declarations,...PA.retained_defining_contracts].entries()){
   const cur=A.retained_defining_contracts.find(x=>x.module===d.module&&x.name===d.name&&x.source.git_blob===d.source.git_blob);
   ck("parent.declaration."+i+".retained",!!cur);if(cur){eq("parent.declaration."+i+".header",cur.full_type,d.full_type);eq("parent.declaration."+i+".body",cur.full_declaration,d.full_declaration);}
 }
 eq("parent.api_pin",A.parents.complete_api,input.parentApi.identity);
 eq("parent.inverse_api_pin",I.parents.api,input.parentApi.identity);
 eq("inverse.embedded",A.whole_addition_body,I);
 eq("inverse.parent_changes",I.existing_sources_changed,[]);
 eq("inverse.operation_count",I.operations.length,2);
 I.operations.forEach((o,i)=>{
   const s=A.subjects[i];eq("inverse."+i+".operation",o.operation,"ADD_NEW_FILE");eq("inverse."+i+".before",o.before,null);
   eq("inverse."+i+".body",o.after,s.full_source);eq("inverse."+i+".identity",o.after_identity,s.source);pin("inverse."+i+".body_pin",o.after,o.after_identity);
   eq("inverse."+i+".path",o.path,s.relative_source);eq("inverse."+i+".imports",o.imports,s.imports);eq("inverse."+i+".audits",o.audits,s.audits);
   eq("inverse."+i+".reverse",o.reverse,{operation:"DELETE_NEW_FILE",only_if_identity:s.source,restored_value:null});
 });
 const registry=new Map(input.registry.parsed.map(x=>[x.module,x])),selection=new Map(input.selection.parsed.subjects.map(x=>[x.module,x])),consumed=new Set(input.ledger.parsed.consumed_source_ids);
 eq("boundary.registry",B.registry,input.registry.identity);eq("boundary.consumption",B.consumption,input.ledger.identity);
 eq("boundary.nodes",B.nodes.length,577);eq("boundary.unique_nodes",nodes.size,577);
 const expectedEdges=[],statusRows=[],counts={accepted:0,selected60:0,outside:0};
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
 eq("boundary.project_edges",expectedEdges.filter(e=>e.kind==="project").length,1202);eq("boundary.sdk_edges",expectedEdges.filter(e=>e.kind==="sdk").length,31);
 eq("boundary.no_duplicate_edges",new Set(B.edges.map(edgeKey)).size,B.edges.length);
 const reachable=new Set(),active=new Set(),cycles=[];function visit(m){if(active.has(m)){cycles.push(m);return;}if(reachable.has(m))return;reachable.add(m);active.add(m);for(const d of nodes.get(m)?.imports||[])if(nodes.has(d))visit(d);active.delete(m);}
 A.subjects.forEach(s=>visit(s.module));eq("boundary.all_reachable",reachable.size,nodes.size);eq("boundary.no_cycles",cycles,[]);
 eq("boundary.status_counts",counts,{accepted:529,selected60:42,outside:6});
 eq("boundary.author_missing",B.missing,[]);eq("boundary.author_cycles",B.cycles,[]);
 eq("alias.count",A.direct_private_helper_bindings.length,4);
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
 eq("witness.prior_count",A.witnesses.original105.length,105);eq("witness.current_count",A.witnesses.current.length,105);
 eq("witness.identity_order",A.witnesses.current,A.witnesses.original105);eq("witness.parent_order",A.witnesses.current,PA.witnesses.current);
 eq("witness.retained_parent_history",A.witnesses.retained_parent_history,PA.witnesses);
 eq("witness.new_nats",A.witnesses.conditional_new_nat,["t66","r66","m67","n68new","u66","z67","p68next","x69","y70new","z71new","w72new","t73new","u74new","v75new"]);
 eq("witness.new_bits",A.witnesses.conditional_new_bits.map(x=>[x.witness,x.row,x.cut]),[["A66",66,8],["D66",66,9],["B67",67,9],["C68",68,9],["F66",66,10],["F67",67,10],["F68",68,10],["F69",69,9],["F70",70,9],["F71",71,9],["F72",72,9],["F73",73,8],["F74",74,8],["F75",75,8]]);
 eq("witness.conditional_count",A.witnesses.total_conditional_new,28);
 const oldOriginal=PA.own_declarations.find(d=>d.name==="OriginalProfile"),newOriginal=A.own_declarations.find(d=>d.name==="OriginalProfile");
 eq("caller.structure_binders",newOriginal.full_type.split(" where")[0],oldOriginal.full_type.split(" where")[0]);
 eq("caller.original_assumptions",A.caller.unchanged_assumptions,PA.caller.unchanged_assumptions);
 const witnessArgs=A.witnesses.current.map(x=>x.name).join(" ");
 ck("caller.full_prior",newOriginal.full_declaration.includes("prior : Terminal69EightSeventhSeventeenSource.OriginalProfile width rows base "+witnessArgs));
 const profile=A.own_declarations.find(d=>d.qualified_name===A.caller.public_main);
 eq("caller.whole_main",profile.full_declaration,A.caller.whole_main);
 ck("caller.profile_scope",profile.full_type.includes(A.caller.unchanged_assumptions));
 ck("caller.conditional_only",newOriginal.full_declaration.includes("columns : (Q rows base 69).getD 6 0=8 →"));
 const value=A.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_eight_seventeen_ninth_values");
 ck("caller.value_scope",value.full_type.includes(A.caller.unchanged_assumptions));
 ck("caller.value_conditional",value.full_type.includes("(Q rows base 69).getD 6 0=8 →"));
 const act=A.subjects[1].full_source;
 for(const [id,fragment] of [
   ["same_source_three","hi.source.svalue.trans (old.source67_three eight)"],
   ["same_source_eight","hi.source.evalue.trans (old.source68_eight eight)"],
   ["same69_eighth","hi.rvalue.trans ninth.selected.2.2.2"],
   ["old66_length","have len66 : (Q rows base 66).length=width := ports66.1"],
   ["ordinary_trap","ShiftedColumnTrap.shifted_no_trap width (base+66)"],
   ["old_future_source","have source69 := profile.source69 eight"],
   ["old_cut73","col.J73cut.symm.trans col.fresh_cuts.1"],
   ["old_cut75","col.J75cut.symm.trans col.fresh_cuts.2.1"],
   ["all_history","exact { prior := old, columns := columns, values := values }"],
   ["bad_source66","simpa only [earlier.1,earlier.2.1] using old.q66"],
   ["new66cut10","old.F66cut.symm.trans earlier.2.2.2"],
   ["new67cut10","old.F67cut.symm.trans bad.2.1"],
   ["same_old69gate","old.link69 gate70 gate71 gate73 gate75"],
   ["same_sourcepreimage","old.link67 old.image67 (selected.1.symm.trans old.image68)"],
   ["full_forced_rows","forced := forced"],
   ["source_final","source_final := final"]
 ])ck("binding."+id,act.includes(fragment));
 eq("certificate.kernel_syntax_occurrences",(A.subjects[0].full_source.match(/decide \+kernel/g)||[]).length,0);
 const std=A.whole_sources.find(w=>w.module==="P196.W20ScalarT240.Spec").full_source;
 ck("scalar.exact_period",std.includes("([8,16,14,10,2,4] : List Nat).getD (t % 6) 0"));
 const scalar=A.own_declarations.find(d=>d.name==="scalar66_67_disjoint").full_declaration;
 for(const s of ["change 10=16 at tail67","change r=14 at tail66","change 10=4 at tail67"])ck("scalar.explicit_case."+s,scalar.includes(s));
 return {schema:"P196_SOURCE3_NINTH_INDEPENDENT_STATIC_CHECKS_V1",scope:"Static text/hash/import/caller comparisons; no Lean, finite-certificate, author-checker, provider or controller execution.",count:checks.length,checks,findings:checks.filter(x=>!x.pass),current_status_rows:statusRows,status_counts:counts};
}
