
function reviewIncomingNine(ctx,H){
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


 const a=ctx.packets[0].api,original=a.own_declarations.find(x=>x.name==="OriginalProfile");
 const h=original.full_type.slice(original.full_type.indexOf("(m "),original.full_type.lastIndexOf(": Prop"));
 const binders=[...h.matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).map(n=>({name:n,type:m[2]})));
 const args=binders.map(x=>x.name).join(" ");check("same105:count",binders.length===105&&new Set(binders.map(x=>x.name)).size===105);
 for(const d of a.own_declarations.filter(x=>["OriginalProfile","profile_original"].includes(x.name)||x.name.startsWith("caps_"))){
  const ms=[...d.full_declaration.matchAll(/OriginalProfile width rows base ([^\n]+)/g)];
  for(let i=0;i<ms.length;i++)check("same105:"+d.name+":"+i,ms[i][1].startsWith(args));
 }
 const physical=new Map(ctx.physical_sources.map(x=>[x.pin.git_blob,x]));
 for(const s of a.subjects){
  check("physical_source:"+s.module,physical.has(s.source.git_blob)&&physical.get(s.source.git_blob).raw===s.full_source);
  const file=ctx.author_index.files.find(x=>x.git_blob===s.source.git_blob);
  check("physical_author_path:"+s.module,!!file&&file.path.endsWith(s.module.split(".").at(-1)+".lean.txt")&&samePin(file,s.source));
 }
 const column=a.own_declarations.find(x=>x.name==="ColumnProfile").full_declaration;
 const attach=a.own_declarations.find(x=>x.name==="profile_columns").full_declaration;
 const phases=[69,70,71,72,73],sourceDepth=[9,9,9,9,8],targetDepth=[9,9,9,8,8],targets=[70,71,72,73,74];
 for(let j=0;j<phases.length;j++){
  const t=phases[j],k=sourceDepth[j],r=targetDepth[j],n="N"+t;
  check("fresh_cut:"+t,column.includes(n+"cut : "+n+".val=H rows base "+t+" "+k));
  check("fresh_forward:"+t,column.includes("forward"+t+" : (Q rows base "+targets[j]+").take "+r+"=\n    (step "+t+" ((Q rows base "+t+").take "+k+") "+n+".val).take "+r));
  check("fresh_source:"+t,attach.includes("obtain ⟨"+n+","+n+"cut,out"+t+"⟩ := Terminal73ThirdLower.late_forward"));
  check("fresh_bound:"+t,attach.includes("change "+n+".val=H rows base "+t+" "+k+" at "+n+"cut"));
 }
 const oldGates=[[69,8,0],[71,8,1],[72,8,1],[73,7,0]];
 for(const[t,k,v]of oldGates)check("retained_gate:"+t,column.includes("old"+t+" : H rows base "+t+" "+k+"="+v));
 const coords=[[69,8],[70,8],[71,8],[72,8],[73,7],[74,7]];
 for(const[t,i]of coords)check("actual_value:"+t,column.includes("value"+t+" : s"+t+"=(Q rows base "+t+").getD "+i+" 0"));
 check("exact_crops",eq(a.crops,phases.map((x,i)=>[x,sourceDepth[i],targetDepth[i]])));
 check("exact_fresh_metadata",eq(a.witnesses.new.physical_coordinates,coords)&&eq(a.witnesses.new.fresh_cuts,phases.map((x,i)=>[x,sourceDepth[i]]))&&eq(a.witnesses.new.old_gates,oldGates));

 const chain=["Terminal69FiveThirteenLateOne","Terminal69FiveThirteenNextSixth","Terminal5TenThreeNineEightSixth","Terminal5TenThreeNineIncoming","Terminal5TenThreeNineFifth","Terminal5TenThreeNineFuture","Terminal69FiveSeventhReturnSixth","Terminal69FiveSeventhNextPhase2"];
 for(let i=0;i+1<chain.length;i++){
  const d=contracts.get("W20ScalarT240."+chain[i]+".OriginalProfile");
  check("original_prior_chain:"+i,!!d&&d.full_declaration.includes("prior : "+chain[i+1]+".OriginalProfile width rows base "+args));
 }
 const common=contracts.get("W20ScalarT240.Terminal69FiveSeventhNextPhase2.OriginalProfile");
 const thirteen=contracts.get("W20ScalarT240.Terminal69FiveSeventhThirteenReturn.OriginalProfile");
 check("same_thirteen_branch",common.full_declaration.includes("thirteen : Terminal69FiveSeventhThirteenReturn.OriginalProfile width rows base "+args));
 check("same_root5",thirteen.full_declaration.includes("prior : Terminal69FiveSeventhColumnRefined.OriginalProfile width rows base "+args));
 const originalBody=a.own_declarations.find(x=>x.name==="profile_original").full_declaration;
 check("exact_prior_projection",originalBody.includes("have original := old.prior.prior.prior.prior.prior.prior.prior.thirteen"));
 check("same_early_source",originalBody.includes("original.prior.early_columns five")&&originalBody.includes("early.rvalue.trans thirteen")&&originalBody.includes("early.J69cut.trans old69")&&originalBody.includes("early.source.width_nine"));
 const late=a.own_declarations.find(x=>x.name==="profile_late_incoming").full_declaration;
 check("old72_identity",late.includes("old.prior.prior.J72cut.symm.trans j72one"));
 check("old73_identity",late.includes("old.prior.prior.J73cut.symm.trans j73zero"));
 check("same_late_value",late.includes("obtain ⟨u,w,s,r,a,b,c,d,late⟩ := old.columns")&&late.includes("rw [late.uvalue]")&&late.includes("rw [late.wvalue] at hw"));
 check("same_late_preserved",late.includes("prior:=old"));
 const caller="(hfive : (Q rows base 57).getD 2 0=5)\n    (hseventeen : (Q rows base 57).getD 3 0=17)\n    (hfifth : (Q rows base 57).getD 4 0=17)\n    (hone : (Q rows base 69).getD 2 0=1)\n    (htwo : (Q rows base 69).getD 3 0=2)";
 for(const d of a.own_declarations.filter(x=>x.name.startsWith("caps_")))check("original_caller:"+d.name,d.full_type.includes(caller));
 const boundary=a.current_boundary.nodes.map(n=>{
  const sel=selected.get(n.module),accepted=registry.get(n.module),status=accepted?"ACCEPTED1073_RESTORE_ONLY":sel?"FROZEN_NATIVE64_OUTCOME_NOT_ASSESSED":"SOURCE_ONLY_OUTSIDE_NATIVE64";
  if(sel)check("selected64:"+n.module,samePin(sel.source,n.source));
  return {module:n.module,source:n.source,historical_status:n.status,current_status:status,current_selection_index:sel?.index??null};
 });
 for(const f of ctx.physical_file_records)check("author_file_custody:"+f.path,f.pass);
 const status_counts={};for(const n of boundary)status_counts[n.current_status]=(status_counts[n.current_status]||0)+1;
 check("original63_no_entry",ctx.original63_record.source_invocations===0&&ctx.original63_record.all_selected_sources_uninvoked===true);
 return {schema:"P196_INCOMING_NINE_INDEPENDENT_STATIC_CHECKS_V1",counts:{checks:checks.length,failures:checks.filter(x=>!x.pass).length,whole_sources:allWhole.size,contracts:contracts.size,witnesses:binders.length,status_counts},checks,notes,boundary,original105:binders};
}
