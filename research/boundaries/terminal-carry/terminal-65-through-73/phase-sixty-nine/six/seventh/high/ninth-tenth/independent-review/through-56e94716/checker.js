
function reviewHigh910(original,H){
 const oa=original.api,oi=original.inverse;
 const api={...oa,subjects:oa.subjects.map(s=>({...s,audits:s.ordered_audits.map(x=>x.name),audit_records:s.ordered_audits.map((x,i)=>({...x,expected_printed_name:s.expected_printed_names[i]}))})),direct_private_helper_bindings:oa.direct_private_helper_bindings.map(b=>({...b,own_module:b.use_module,local_declaration:b.local_declaration.full_declaration}))};
 const inverse={operations:oi.additions.map(x=>({path:x.module.replaceAll(".","/")+".lean",before:"",after:x.full_source,after_identity:x.source,reverse:"DELETE_EXACT_NEW_SOURCE_ONLY"})),partial_completion:oi.partial_completion?{before:oi.partial_completion.old,after:oi.partial_completion.new,common_prefix_utf16:oi.partial_completion.unchanged_prefix_utf16,before_suffix:oi.partial_completion.old_suffix,after_suffix:oi.partial_completion.new_suffix}:null};
 const ctx={...original,packets:[{tag:"high910",api,inverse,partial:original.partial}]};
 
 const checks=[],notes=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass)=>checks.push({id,pass:!!pass});
 const samePin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const audits=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1].trim());
 function header(s){
  let depth=0,block=0,line=false,str=false,esc=false;
  for(let i=0;i<s.length;i++){
   const c=s[i],d=s[i+1];
   if(line){if(c==="\n")line=false;continue;}
   if(block){if(c==="/"&&d==="-"){block++;i++;}else if(c==="-"&&d==="/"){block--;i++;}continue;}
   if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}
   if(c==="-"&&d==="-"){line=true;i++;continue;}if(c==="/"&&d==="-"){block=1;i++;continue;}
   if(c==='"'){str=true;continue;}if("([{".includes(c)){depth++;continue;}if(")]}".includes(c)){depth--;continue;}
   if(depth===0&&c===":"&&d==="="){const linePrefix=s.slice(s.lastIndexOf("\n",i)+1,i);if(/^\s*let\s+[A-Za-z0-9_]+(?:\s*:\s*[^=]+)?\s*$/.test(linePrefix))continue;return s.slice(0,i).trimEnd();}
   if(depth===0&&/\s/.test(s[i-1]||" ")&&s.slice(i,i+5)==="where"&&/\s/.test(s[i+5]||" "))return s.slice(0,i).trimEnd();
   if(depth===0&&c==="|"&&/^\s*$/.test(s.slice(s.lastIndexOf("\n",i)+1,i)))return s.slice(0,i).trimEnd();
  }return s.trimEnd();
 }
 const registry=new Map(ctx.registry.map(x=>[x.module,x.source]));
 const consumed=new Set(ctx.ledger.consumed_source_ids),selected=new Map(ctx.selection.subjects.map(x=>[x.module,x]));
 const allWhole=new Map(),contracts=new Map();

 for(const p of ctx.packets){
  const a=p.api,tag=p.tag,ws=new Map(a.whole_sources.map(x=>[x.module,x])),ns=new Map(a.current_boundary.nodes.map(x=>[x.module,x]));
  check(tag+":unique_sources",ws.size===a.whole_sources.length&&ns.size===a.current_boundary.nodes.length);
  check(tag+":canonical",a.current_boundary.canonical.registry.git_blob===ctx.registry_pin.git_blob&&samePin(a.current_boundary.canonical.consumed,ctx.ledger_pin));
  check(tag+":no_missing_cycle",a.current_boundary.missing.length===0&&a.current_boundary.cycles.length===0);
  for(const w of a.whole_sources){
   check(tag+":whole:"+w.module,samePin(H.textPin(w.full_source),w.source)&&samePin(w.source,ns.get(w.module)?.source));
   check(tag+":imports:"+w.module,eq(imports(w.full_source),w.imports));
   if(allWhole.has(w.module))check(tag+":shared:"+w.module,allWhole.get(w.module).full_source===w.full_source);else allWhole.set(w.module,w);
  }
  for(const s of a.subjects){
   check(tag+":own:"+s.module,ws.get(s.module)?.full_source===s.full_source&&samePin(H.textPin(s.full_source),s.source)&&s.relative_source===s.module.replaceAll(".","/")+".lean");
   check(tag+":own_imports_options:"+s.module,eq(imports(s.full_source),s.imports)&&eq(s.full_source.split("\n").filter(x=>x.startsWith("set_option ")),s.options));
   check(tag+":audit_order:"+s.module,eq(audits(s.full_source),s.audits));
   check(tag+":fresh:"+s.module,!registry.has(s.module)&&!selected.has(s.module)&&!consumed.has(s.source.git_blob));
   for(let i=0;i<s.audit_records.length;i++){
    const r=s.audit_records[i],d=a.own_declarations.find(x=>x.module===s.module&&x.name===r.name);
    const expected=d?.visibility==="private"?"_private."+s.module+".0."+d.qualified_name:d?.qualified_name;
    check(tag+":audit:"+s.module+":"+i,r.command==="#print axioms "+s.audits[i]&&r.qualified_name===d?.qualified_name&&r.expected_printed_name===expected);
   }
  }

  for(const[group,rs]of [["own",a.own_declarations],["retained",a.retained_defining_contracts],["direct",a.direct_contracts]]){
   for(const d of rs){
    const id=tag+":"+group+":"+d.qualified_name,w=ws.get(d.module),body=d.full_declaration;
    check(id+":source",!!w&&samePin(w.source,d.source));
    check(id+":body",body.trim().length>10&&!!w&&w.full_source.includes(body)&&samePin(H.textPin(body),d.declaration_identity));
    check(id+":prefix",typeof d.full_type==="string"&&body.startsWith(d.full_type));
    if(d.source_start_utf16!==undefined)check(id+":offset",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+body.length)===body);
    if(group!=="retained")check(id+":full_type",header(body)===d.full_type);
    const declarationKey=d.visibility==="private"?d.module+"::"+d.qualified_name:d.qualified_name;
    if(contracts.has(declarationKey))check(id+":shared",contracts.get(declarationKey).full_declaration===body);else contracts.set(declarationKey,d);
   }
  }
  for(const b of a.direct_private_helper_bindings){
   const own=ws.get(b.own_module),bind=ws.get(b.binding_module),target=ws.get(b.target_module),bt=String.fromCharCode(96);
   check(tag+":alias_local:"+b.local_alias,!!own&&own.full_source.includes(b.local_declaration));
   check(tag+":alias_binding:"+b.local_alias,!!bind&&samePin(bind.source,b.binding_source)&&bind.full_source.includes(b.full_binding));
   check(tag+":alias_target:"+b.local_alias,!!target&&samePin(target.source,b.target_source)&&target.full_source.includes(b.target_declaration.full_declaration)&&b.full_binding.includes(bt+b.target_module)&&b.full_binding.includes(bt+b.target_qualified_name)&&b.target_declaration.visibility==="private");
  }
  const topo=new Map(a.current_boundary.topological_modules.map((x,i)=>[x,i])),edges=[];
  for(const n of a.current_boundary.nodes){
   check(tag+":disposition:"+n.module,n.status==="ACCEPTED1073_RESTORE_ONLY"?samePin(registry.get(n.module),n.source):!registry.has(n.module)&&!consumed.has(n.source.git_blob));
   for(const m of n.imports){
    const sdk=!m.startsWith("P196.");edges.push(n.module+"|"+m+"|"+(sdk?"sdk":"project"));
    check(tag+":edge:"+n.module+"->"+m,sdk||ns.has(m)&&topo.get(m)<topo.get(n.module));
   }
  }
  check(tag+":edges",eq(edges.sort(),a.current_boundary.edges.map(e=>e.from+"|"+e.to+"|"+e.kind).sort()));
  check(tag+":counts",a.counts.whole_sources===a.whole_sources.length&&a.counts.own_declarations===a.own_declarations.length&&a.counts.ordered_audits===a.subjects.reduce((n,x)=>n+x.audits.length,0)&&a.counts.own_source_bytes===a.subjects.reduce((n,x)=>n+x.source.bytes,0)&&a.counts.recursive_modules===ns.size);
  for(const o of p.inverse.operations){
   const s=a.subjects.find(x=>x.relative_source===o.path);
   check(tag+":inverse:"+o.path,o.before===""&&!!s&&o.after===s.full_source&&samePin(H.textPin(o.after),o.after_identity)&&o.reverse==="DELETE_EXACT_NEW_SOURCE_ONLY");
  }
  if(p.inverse.partial_completion){
   const x=p.inverse.partial_completion,b=p.partial,n=a.subjects.find(s=>s.source.git_blob===x.after.git_blob)?.full_source;
   check(tag+":partial_pins",samePin(H.textPin(b),x.before)&&samePin(H.textPin(n),x.after));
   check(tag+":partial_forward",b.slice(0,x.common_prefix_utf16)+x.after_suffix===n&&b.slice(x.common_prefix_utf16)===x.before_suffix);
   check(tag+":partial_reverse",n.slice(0,x.common_prefix_utf16)+x.before_suffix===b&&n.slice(x.common_prefix_utf16)===x.after_suffix);
  }
 }
 const a=oa,ws=new Map(a.whole_sources.map(x=>[x.module,x])),ns=new Map(a.current_boundary.nodes.map(x=>[x.module,x]));
 const get=(name,module)=>[...a.own_declarations,...a.direct_contracts,...a.retained_defining_contracts].find(d=>d.name===name&&(!module||d.module===module));
 check("fixed_input:api",samePin(H.textPin(JSON.stringify(a,null,2)+"\n"),original.api_pin));
 check("fixed_input:subjects",a.subjects[0].full_source===original.pure&&a.subjects[1].full_source===original.actual);
 check("fixed_input:current_selection",samePin(a.current_boundary.frozen_native64_selection,ctx.selection_pin));
 check("fixed_input:zero_entry63",samePin(a.current_boundary.original63_zero_entry_record,ctx.original63_pin));
 const currentCounts={};
 for(const n of a.current_boundary.nodes){
  currentCounts[n.status]=(currentCounts[n.status]||0)+1;
  if(n.status==="FROZEN_NATIVE64_OUTCOME_NOT_ASSESSED")check("selected64:"+n.module,samePin(selected.get(n.module)?.source,n.source));
  if(n.status==="SOURCE_ONLY_OWN_UNCOMPILED_OUTSIDE_NATIVE64")check("own_boundary:"+n.module,a.subjects.some(s=>s.module===n.module&&samePin(s.source,n.source)));
 }
 check("status_counts",eq(currentCounts,a.current_boundary.status_counts));
 check("fixed_counts",a.counts.own_sources===2&&a.counts.own_source_bytes===42498&&a.counts.own_declarations===34&&a.counts.ordered_audits===12&&a.counts.retained_contracts===1058&&a.counts.whole_sources===81&&a.counts.direct_contracts===54&&a.counts.direct_private_bindings===2&&a.counts.recursive_modules===586&&a.counts.project_import_edges===1222&&a.counts.sdk_import_edges===31);
 for(const d of a.retained_defining_contracts)check("retained_complete_type:"+d.module+"::"+d.name,header(d.full_declaration)===d.full_type);
 for(const s of a.subjects)check("own_declaration_inventory:"+s.module,eq(s.declarations,a.own_declarations.filter(d=>d.module===s.module)));
 for(const b of a.direct_private_helper_bindings){
  check("private_use_pin:"+b.alias,samePin(ws.get(b.use_module)?.source,b.use_source));
  check("private_local_body:"+b.alias,original.actual.includes(b.local_declaration.full_declaration));
  for(const path of [b.import_route,b.target_import_route])for(let i=1;i<path.length;i++)check("alias_import:"+b.alias+":"+path[i-1]+"->"+path[i],ns.get(path[i-1])?.imports.includes(path[i]));
 }
 for(const x of oi.additions){
  check("addition_exact:"+x.module,ws.get(x.module)?.full_source===x.full_source&&samePin(H.textPin(x.full_source),x.source)&&x.inverse.operation==="delete_exact_new_source"&&samePin(x.inverse.expected,x.source));
 }
 const r=oi.root_pure_history,x=r.exact_insertion;
 check("pure_history_old",samePin(H.textPin(r.full_old_source),r.old)&&r.full_old_source===original.pure_old);
 check("pure_history_current",samePin(r.current,a.subjects[0].source)&&samePin(x.before,r.old)&&samePin(x.after,r.current));
 const marker=x.inserted_before,ending="end "+a.namespace;
 let rebuilt=original.pure_old.replace(marker,x.inserted_text+marker);
 rebuilt=rebuilt.replace(ending,x.appended_audits.map(n=>"#print axioms "+n+"\n").join("")+ending);
 check("pure_history_forward",rebuilt===original.pure);
 const reversed=original.pure.replace(x.inserted_text,"").replace(x.appended_audits.map(n=>"#print axioms "+n+"\n").join(""),"");
 check("pure_history_reverse",reversed===original.pure_old);
 check("partial_full_old",oi.partial_completion.full_old_source===original.partial);
 const op=get("OriginalProfile",a.subjects[1].module),witnesses=a.original_caller.ordered_witnesses;
 const binderText=op.full_type.slice(op.full_type.indexOf("(m y"));
 const names=[...binderText.matchAll(/\(([A-Za-z0-9_ ]+)\s*:\s*(?:Fin (?:19|2)|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 check("same105:count",witnesses.length===105&&eq(names,witnesses));
 check("same105:prior",op.full_declaration.includes("  prior : Terminal69SixSeventhSevenNinthFuture.OriginalProfile width rows base "+witnesses.join(" ")));
 check("same105:no_public_width_or_carry",a.original_caller.new_public_width_or_carry_premises===false||eq(a.original_caller.new_public_width_or_carry_premises,[]));
 for(const row of a.original_caller.same_prior_chain){
  const d=a.direct_contracts.find(d=>d.qualified_name===row.name);
  check("prior_chain:"+row.depth,!!d&&d.source.git_blob===row.source&&d.full_declaration.includes("prior : "+row.prior+".OriginalProfile"));
 }
 const pure=a.subjects[0].full_source,actual=a.subjects[1].full_source;
 check("closed_certificate",pure.includes("theorem high_return_certificate : ∀ (p a b c d e f g h i j : Fin 2)")&&pure.includes("decide +kernel"));
 check("closed_zero_certificate",pure.includes("theorem zero_profile : ∀ (p a b c d e f g h i j : Fin 2)")&&pure.includes("row5 (9+p.val) a.val b.val c.val d.val e.val f.val g.val h.val i.val j.val=[7,10,6,3]"));
 const locations=[["75","I75","base",75,7],["76","I76","base",76,7],["77","I77","base",77,6],["78","I78","base",78,6],["79","I79","base",79,6],["0","K0","(nextBase base)",0,6],["1","K1","(nextBase base)",1,5],["2","K2","(nextBase base)",2,5],["3","K3","(nextBase base)",3,5],["4","K4","(nextBase base)",4,5]];
 for(const[tag,bit,b,t,k]of locations)check("transport_cut:"+tag,actual.includes("cut"+tag+" : "+bit+".val=H rows "+b+" "+t+" "+k));
 for(const[tag,left,right]of [["75","I75","j75"],["76","I76","j76"],["77","I77","j77"]])check("future_join:"+tag,actual.includes("have join"+tag+" : "+left+"="+right+" := by\n      apply Fin.ext\n      exact transport.cut"+tag+".trans futurecol.prior.J"+tag+"cut.symm"));
 check("same_p75",actual.includes("futurecol.prior.v75value.trans nine")&&actual.includes("futurecol.prior.v75value.trans ten")&&actual.includes("simpa only [row75] using futurecol.prior.q75"));
 check("same_z0_p2",actual.includes("rw [←futurecol.prior.v75value,early.zvalue,early.pvalue]"));
 check("width_internal",actual.includes("have hw10 := (old.prior.seven_eight six seven eight).width_ten"));
 check("trap_78",actual.includes("exact ShiftedColumnTrap.shifted_no_trap width (base+78)")&&actual.includes("6 (by decide) hw6 low high78")&&actual.includes("old.cut79.symm.trans cut79one"));
 check("zero_obstruction",actual.includes("old.q5.trans terminal")&&actual.includes("Terminal5TenSixFourth.caps_phase5_ten_six_fourth_values")&&get("caps_phase5_ten_six_fourth_values").source.git_blob==="08e54e45879878bd1fcec5181aa7ee0dd6585a23"&&samePin(registry.get("P196.W20ScalarT240.Terminal5TenSixFourthActual"),get("caps_phase5_ten_six_fourth_values").source));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_HIGH9_10_INDEPENDENT_STATIC_CHECKS_V1",scope:"Exact source text, contracts, identities, metadata and graph checks only",counts:{checks:checks.length,failures:failures.length},checks,failures,execution:{lean:0,source:0,provider:0,certificate_evaluation:0,workflow:0}};
}
