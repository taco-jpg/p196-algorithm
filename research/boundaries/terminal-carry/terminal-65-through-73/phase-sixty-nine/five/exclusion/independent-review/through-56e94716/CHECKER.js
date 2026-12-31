
function reviewR13Five(ctx,H){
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
   if(depth===0&&c===":"&&d==="=")return s.slice(0,i).trimEnd();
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

 const r13=ctx.packets.find(x=>x.tag==="r13").api,five=ctx.packets.find(x=>x.tag==="five").api;
 const chain=five.witnesses.same_prior_chain;
 for(let i=0;i<chain.length;i++){
  const r=chain[i],d=contracts.get(r.qualified_name);
  check("chain_source:"+i,!!d&&samePin(d.source,r.source)&&d.module===r.module&&r.depth===i);
  if(i+1<chain.length)check("prior_field:"+i,!!d&&d.full_declaration.includes("\n  prior : "+chain[i+1].qualified_name.replace(/^W20ScalarT240\./,"")+" width rows base "));
 }
 const original=r13.own_declarations.find(x=>x.name==="OriginalProfile"),h=original.full_type.slice(original.full_type.indexOf("(m "),original.full_type.lastIndexOf(": Prop"));
 const binders=[...h.matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).map(n=>({name:n,type:m[2]})));
 check("witnesses105",binders.length===105&&new Set(binders.map(x=>x.name)).size===105);
 const args=binders.map(x=>x.name).join(" ");
 for(const p of ctx.packets)for(const d of p.api.own_declarations.filter(x=>["OriginalProfile","profile_original"].includes(x.name)||x.name.startsWith("caps_"))){
  const ms=[...d.full_declaration.matchAll(/OriginalProfile width rows base ([^\n]+)/g)];
  for(let i=0;i<ms.length;i++)check(p.tag+":same105:"+d.name+":"+i,ms[i][1].startsWith(args));
 }
 const ns="W20ScalarT240.",common=contracts.get(ns+"Terminal69FiveSeventhNextPhase2.OriginalProfile"),refined=contracts.get(ns+"Terminal69FiveSeventhColumnRefined.OriginalProfile"),remaining=contracts.get(ns+"Terminal69FiveSixSeventhRemaining.OriginalProfile");
 check("common_to_refined",common.full_declaration.includes("prior : Terminal69FiveSeventhColumnRefined.OriginalProfile width rows base "+args));
 check("refined_to_remaining",refined.full_declaration.includes("prior : Terminal69FiveSixSeventhRemaining.OriginalProfile width rows base "+args));
 check("remaining_cover",remaining.full_declaration.includes("seventh69_values : (Q rows base 69).getD 6 0=5 ∨ (Q rows base 69).getD 6 0=6"));
 check("common_fourteen",common.full_declaration.includes("fourteen : Terminal69FiveFourteenNextThirteen.OriginalProfile width rows base "+args));
 const caller="(hfive : (Q rows base 57).getD 2 0=5)\n    (hseventeen : (Q rows base 57).getD 3 0=17)\n    (hfifth : (Q rows base 57).getD 4 0=17)\n    (hone : (Q rows base 69).getD 2 0=1)\n    (htwo : (Q rows base 69).getD 3 0=2)";
 for(const p of ctx.packets)for(const d of p.api.own_declarations.filter(x=>x.name.startsWith("caps_")))check(p.tag+":caller:"+d.name,d.full_type.includes(caller));
 const boundary=five.current_boundary.nodes.map(n=>{
  const sel=selected.get(n.module),accepted=registry.get(n.module),status=accepted?"ACCEPTED1073_RESTORE_ONLY":sel?"FROZEN_NATIVE64_OUTCOME_NOT_ASSESSED":"SOURCE_ONLY_OUTSIDE_NATIVE64";
  if(sel)check("selected64:"+n.module,samePin(sel.source,n.source));
  return {module:n.module,source:n.source,historical_status:n.status,current_status:status,current_selection_index:sel?.index??null};
 });
 const status_counts={};for(const n of boundary)status_counts[n.current_status]=(status_counts[n.current_status]||0)+1;
 check("original63_no_entry",ctx.original63_record.source_invocations===0&&ctx.original63_record.all_selected_sources_uninvoked===true);
 return {schema:"P196_R13_FIVE_INDEPENDENT_STATIC_CHECKS_V1",counts:{checks:checks.length,failures:checks.filter(x=>!x.pass).length,unique_whole_sources:allWhole.size,unique_contracts:contracts.size,witnesses:binders.length,status_counts},checks,notes,boundary,original105:binders};
}
