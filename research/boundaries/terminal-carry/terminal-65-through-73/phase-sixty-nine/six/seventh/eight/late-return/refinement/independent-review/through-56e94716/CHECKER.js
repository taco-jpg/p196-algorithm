function reviewEightRefined(input,H) {
 const {api,index,inverse,overlay,baseline,registry,ledger,selection,pure,actual}=input;
 const checks=[]; const chk=(topic,pass,detail)=>checks.push({topic,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const q=H.textPin(s);return q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 const imports=s=>[...s.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const words=s=>s.trim().replace(/\s+/g," ");
 const sources=new Map(api.whole_sources.map(s=>[s.module,s]));
 const nodes=new Map(api.current_boundary.nodes.map(s=>[s.module,s]));
 const regs=new Map(registry.map(s=>[s.module,s]));
 const sels=new Map(selection.subjects.map(s=>[s.module,s]));
 const all=[...api.own_declarations,...api.retained_defining_contracts];
 const declarations=new Map(all.map(c=>[c.module+"::"+c.name,c]));
 const qdecls=new Map(all.map(c=>[c.qualified_name,c]));
 const consumed=new Set(ledger.consumed_source_ids);
 chk("subject count",api.subjects.length===2);
 chk("own declaration count",api.own_declarations.length===15);
 chk("retained declaration count",api.retained_defining_contracts.length===1473);
 chk("whole source count",sources.size===105&&sources.size===api.whole_sources.length);
 chk("boundary node count",nodes.size===610&&nodes.size===api.current_boundary.nodes.length);
 chk("canonical registry count",registry.length===1073&&regs.size===1073);
 chk("consumed count",ledger.count===756&&consumed.size===756);
 chk("selected64 count",selection.subjects.length===73&&sels.size===73);
 chk("own pure exact",api.subjects[0].full_source===pure&&pin(pure,api.subjects[0].source));
 chk("own actual exact",api.subjects[1].full_source===actual&&pin(actual,api.subjects[1].source));
 for (const s of api.whole_sources) {
  chk("whole-source hash "+s.module,pin(s.full_source,s.source));
  chk("whole-source literal imports "+s.module,eq(imports(s.full_source),s.imports));
  chk("whole-source current node "+s.module,nodes.has(s.module)&&eq(s.source,nodes.get(s.module).source));
 }
 for(const s of api.subjects){
  chk("subject index source "+s.module,index.subjects.some(x=>x.module===s.module&&eq(x.source,s.source)));
  chk("subject import dictionary "+s.module,eq(imports(s.full_source),s.imports));
  chk("subject options "+s.module,eq(s.full_source.match(/^set_option[^\r\n]+/gm)||[],s.options));
  chk("literal audit order "+s.module,eq(s.full_source.match(/^#print axioms [^\r\n]+/gm)||[],s.ordered_audits.map(a=>a.command)));
  chk("expected names "+s.module,eq(s.expected_printed_names,s.ordered_audits.map(a=>a.qualified_name)));
  chk("subject no consumed identity "+s.module,!consumed.has(s.source.git_blob));
  chk("subject absent selected64 "+s.module,!sels.has(s.module));
  chk("subject new source full body "+s.module,sources.get(s.module)?.full_source===s.full_source);
  for(const c of s.declarations)chk("own declaration indexed "+c.qualified_name,eq(c,declarations.get(c.module+"::"+c.name)));
  for(const a of s.ordered_audits){
   const c=qdecls.get(a.qualified_name);
   chk("audit resolves public own theorem "+a.qualified_name,c?.module===s.module&&c.kind==="theorem"&&c.visibility==="public");
  }
  chk("no proof escape "+s.module,!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.full_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\r\n]*/g,"").replace(/^#print axioms[^\r\n]*/gm,"")));
 }
 function prefixBalanced(t){
  const stack=[];let str=false,comment=0,line=false,esc=false;
  for(let i=0;i<t.length;i++){
   const c=t[i],n=t[i+1];
   if(line){if(c==="\n")line=false;continue;}
   if(comment){if(c==="/"&&n==="-"){comment++;i++;}else if(c==="-"&&n==="/"){comment--;i++;}continue;}
   if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}
   if(c==="-"&&n==="-"){line=true;i++;continue;}if(c==="/"&&n==="-"){comment=1;i++;continue;}if(c==='"'){str=true;continue;}
   if("([{".includes(c))stack.push(c);if(")]}".includes(c)){if(stack.pop()!==({")":"(","]":"[","}":"{"}[c]))return false;}
  }
  return !stack.length&&!str&&!comment;
 }
 for(const c of all){
  const s=sources.get(c.module), raw=c.full_declaration;
  chk("declaration source exists "+c.qualified_name,!!s);
  chk("declaration source pin "+c.qualified_name,!!s&&eq(c.source,s.source));
  chk("declaration complete embedded "+c.qualified_name,!!s&&typeof raw==="string"&&s.full_source.includes(raw.trimEnd()));
  if(c.source_start_utf16!==undefined)chk("declaration offset "+c.qualified_name,!!s&&s.full_source.slice(c.source_start_utf16,c.source_start_utf16+raw.trimEnd().length)===raw.trimEnd());
  if(c.declaration_identity)chk("declaration content identity "+c.qualified_name,pin(raw,c.declaration_identity));
  chk("full type nonempty source prefix "+c.qualified_name,typeof c.full_type==="string"&&c.full_type.length>0&&raw.startsWith(c.full_type));
  chk("full type brackets complete "+c.qualified_name,prefixBalanced(c.full_type));
  const tail=raw.slice(c.full_type.length).trimStart();
  chk("full type terminates before body "+c.qualified_name,/^(?::=|where\b|\|)/.test(tail));
  chk("no truncated type-level let "+c.qualified_name,!/(?:^|\n)\s*let\s+[A-Za-z_][A-Za-z0-9_']*\s*$/.test(c.full_type));
 }
 for(const c of api.direct_contracts){
  const d=declarations.get(c.module+"::"+c.name),s=sources.get(c.module);
  chk("direct complete type "+c.qualified_name,!!d&&c.full_type===d.full_type);
  chk("direct full body "+c.qualified_name,!!d&&c.full_declaration.trimEnd()===d.full_declaration.trimEnd());
  chk("direct defining source "+c.qualified_name,!!s&&eq(c.source,s.source));
 }
 const topo=api.current_boundary.topological_modules, pos=new Map(topo.map((n,i)=>[n,i]));
 chk("topological unique coverage",topo.length===610&&pos.size===610&&[...nodes.keys()].every(n=>pos.has(n)));
 const derived=[];
 for(const n of nodes.values()){
  for(const im of n.imports)derived.push({from:n.module,to:im,kind:im.startsWith("P196.")?"project":"sdk"});
  if(n.status==="ACCEPTED1073_RESTORE_ONLY"){
   const r=regs.get(n.module);
   chk("accepted exact source "+n.module,!!r&&eq(r.source,n.source));
   chk("accepted literal imports "+n.module,!!r&&eq(r.imports,n.imports));
   chk("accepted exact object "+n.module,!!r&&eq(r.object,n.accepted_object));
   chk("accepted authority "+n.module,n.authority.git_blob===api.current_boundary.canonical.registry.git_blob);
  } else if(n.status==="SELECTED_NATIVE64_OUTCOME_UNASSESSED"){
   const s=sels.get(n.module);
   chk("selected64 exact source "+n.module,!!s&&eq(s.source,n.source));
   chk("selected64 exact imports "+n.module,!!s&&eq(s.imports,n.imports));
   chk("selected64 unconsumed baseline "+n.module,!consumed.has(n.source.git_blob));
  } else{
   chk("outside64 source status "+n.module,["SOURCE_ONLY_PARENT_OUTSIDE_NATIVE64","SOURCE_ONLY_NEW_OUTSIDE_NATIVE64"].includes(n.status));
   chk("outside64 not consumed "+n.module,!consumed.has(n.source.git_blob));
   chk("outside64 not selected "+n.module,!sels.has(n.module));
  }
 }
 const edgekey=e=>e.from+"|"+e.to+"|"+e.kind;
 chk("whole graph exact import edges",eq(derived.map(edgekey).sort(),api.current_boundary.edges.map(edgekey).sort()));
 for(const e of api.current_boundary.edges){
  chk("edge caller exists "+edgekey(e),nodes.has(e.from));
  if(e.kind==="project"){
   chk("project edge provider exists "+edgekey(e),nodes.has(e.to));
   chk("project edge provider earlier "+edgekey(e),pos.get(e.to)<pos.get(e.from));
  }else chk("SDK edge explicitly external "+edgekey(e),!e.to.startsWith("P196."));
 }
 const reached=new Set();
 function walk(n){if(reached.has(n))return;reached.add(n);for(const im of nodes.get(n)?.imports??[])if(im.startsWith("P196."))walk(im);}
 api.subjects.forEach(s=>walk(s.module));
 chk("full dependency closure reached",reached.size===610&&[...nodes.keys()].every(n=>reached.has(n)));
 chk("no missing or cycle records",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
 const counts={};for(const n of nodes.values())counts[n.status]=(counts[n.status]??0)+1;
 chk("current status totals",eq(counts,api.current_boundary.status_counts)||eq(Object.entries(counts).sort(),Object.entries(api.current_boundary.status_counts).sort()));
 chk("overlay node dictionary literal",eq(overlay.current_nodes,api.current_boundary.nodes));
 chk("overlay edge dictionary literal",eq(overlay.current_edges,api.current_boundary.edges));
 chk("canonical pins consistent",eq(overlay.canonical,api.current_boundary.canonical)&&eq(baseline.canonical,api.current_boundary.canonical));
 for(const b of api.direct_private_helper_bindings){
  const src=sources.get(b.binding_module),target=sources.get(b.target_module),use=sources.get(b.use_module);
  chk("alias literal binding "+b.alias,src?.full_source.includes(b.full_binding));
  chk("alias binding source "+b.alias,!!src&&eq(src.source,b.binding_source));
  chk("alias target source "+b.alias,!!target&&eq(target.source,b.target_source));
  chk("alias private target "+b.alias,b.target_declaration.visibility==="private"&&target?.full_source.includes(b.target_declaration.full_declaration.trimEnd()));
  chk("alias local use "+b.alias,use?.full_source.includes(b.local_declaration.full_declaration.trimEnd()));
  chk("alias target module encoded "+b.alias,b.full_binding.includes("\u0060"+b.target_module));
  chk("alias target name encoded "+b.alias,b.full_binding.includes("\u0060"+b.target_qualified_name));
  for(const route of [b.import_route,b.target_import_route])for(let i=0;i+1<route.length;i++)chk("alias import edge "+route[i]+"->"+route[i+1],nodes.get(route[i])?.imports.includes(route[i+1]));
 }
 for(const p of inverse.original_sources_unchanged)chk("retained source unchanged "+p.module,eq(sources.get(p.module)?.source,p.source));
 for(const x of inverse.additions){
  chk("addition has no previous source "+x.module,x.before===null);
  chk("addition full body identity "+x.module,pin(x.full_after,x.after));
  chk("addition matches current "+x.module,sources.get(x.module)?.full_source===x.full_after);
  chk("addition inverse removes only added file "+x.module,x.operation==="add_new_file"&&x.inverse_operation==="delete_only_this_new_file");
 }
 const pc=inverse.partial_completion;
 function apply(s,op){return s.slice(0,op.offset_utf16)+op.after+s.slice(op.offset_utf16+op.before.length);}
 chk("partial before hash",pin(pc.full_before,pc.before));
 chk("partial after hash",pin(pc.full_after,pc.after));
 chk("partial exact replaced region",pc.full_before.slice(pc.operation.offset_utf16,pc.operation.offset_utf16+pc.operation.before.length)===pc.operation.before);
 chk("partial whole forward",apply(pc.full_before,pc.operation)===pc.full_after);
 chk("partial inverse replaced region",pc.full_after.slice(pc.inverse.offset_utf16,pc.inverse.offset_utf16+pc.inverse.before.length)===pc.inverse.before);
 chk("partial whole inverse",apply(pc.full_after,pc.inverse)===pc.full_before);
 chk("partial completion equals actual",pc.full_after===actual);
 const witness=api.original_caller.original_witness_order;
 chk("105 original witness count",witness.length===105&&new Set(witness).size===105);
 const args="width rows base "+witness.join(" ");
 const ownOriginal=qdecls.get(api.namespace+".OriginalProfile");
 const parentOriginal=qdecls.get("W20ScalarT240.Terminal69SixSeventhEightLateReturn.OriginalProfile");
 chk("all105 prior arguments literal",words(ownOriginal.full_declaration).includes("prior : Terminal69SixSeventhEightLateReturn.OriginalProfile "+args));
 chk("original105 same binder header",ownOriginal.full_type===parentOriginal.full_type);
 chk("old late16 retained",api.witnesses.retained_late_naturals.length===8&&api.witnesses.retained_late_cuts.length===8);
 chk("ten inlets retained",api.witnesses.retained_ten_inlets.length===10);
 chk("thirteen new columns",api.witnesses.new_naturals.length===7&&api.witnesses.new_cuts.length===6);
 chk("conditional39 witnesses",api.witnesses.conditional_outer_binders===39);
 for(const f of ["prior : Terminal69SixSeventhEightLateReturn.ReturnProfile","ten : Terminal5TenThird.ActualProfile","column : Terminal5TenThreeNineFuture.ColumnProfile"])
  chk("full refined history retains "+f,actual.includes(f));
 chk("generic call only ordinary columns",actual.includes("Terminal5TenThreeNineFuture.profile_columns")&&actual.includes("Terminal5TenThreeNineFuture.profile_values")&&!actual.includes("Terminal5TenThreeNineFuture.profile_original")&&!actual.includes("Terminal5TenThreeNineFuture.profile_return_columns"));
 chk("width internally inherited",actual.includes("have hw4 : 4≤width := by have bound := old.prior.width_seven; omega"));
 chk("same cut3 to cut4 recurrence",actual.includes("change H rows (nextBase base) 5 3=(u+H rows (nextBase base) 5 4)/10 at link")&&actual.includes("rw [←ten.acut,←Acut] at link"));
 chk("same three old inlet joins retained",actual.includes("I75=j75 ∧ I76=j76 ∧ I77=j77"));
 chk("pure finite certificate preserves ten Fin2",pure.includes("∀ (a b c d e f g h i j : Fin 2)")&&pure.includes("Gate a.val b.val c.val d.val e.val f.val g.val h.val i.val j.val"));
 chk("pure additional bound explicit",pure.includes("9≤(row5 a.val b.val c.val d.val e.val f.val g.val h.val i.val j.val).getD 3 0"));
 chk("kernel decision spelling",pure.includes("decide +kernel")&&!pure.includes("native_decide"));
 return {schema:"P196_EIGHT_REFINED_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,findings:checks.filter(c=>!c.pass),executed:{lean:false,classifier:false,certificate:false,provider:false,native:false,refs:false}};
}
