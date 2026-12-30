function actual31InventoryProjection(input, pin) {
  const checks=[];
  const check=(name,condition,detail={})=>{checks.push({name,pass:!!condition,...detail});if(!condition)throw Error(name);};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function sourceAPI(text) {
    const imports=[...text.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    const scope=[], prints=[], literal=[];
    for(const line of text.split(/\r?\n/)){
      let m;
      if((m=/^namespace\s+(\S+)\s*$/.exec(line))){scope.push({kind:"namespace",name:m[1]});continue;}
      if((m=/^section(?:\s+(\S+))?\s*$/.exec(line))){scope.push({kind:"section",name:m[1]||""});continue;}
      if(/^end(?:\s+\S+)?\s*$/.test(line)){check("source_scope_end",scope.length>0);scope.pop();continue;}
      if((m=/^#print axioms\s+(\S+)\s*$/.exec(line))){
        const names=scope.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
        const n=m[1].startsWith("_root_.")?m[1].slice(7):m[1].startsWith("W20ScalarT240.")?m[1]:names+"."+m[1];
        prints.push(n);literal.push(line);
      }
    }
    check("source_scope_closed",scope.length===0);
    return {imports,axiom_commands:prints,literal_print_commands:literal};
  }
  const base=input.base, originalSubjects=base.subjects, additions=[], parsed=[];
  for(const item of input.additions){
    check("source_pin:"+item.module,equal(pin(item.text),item.source));
    const api=sourceAPI(item.text);
    check("source_imports:"+item.module,equal(api.imports,item.imports));
    if(item.literal_print_commands) check("source_print_literals:"+item.module,equal(api.literal_print_commands,item.literal_print_commands));
    const row={family:item.family,module:item.module,source:item.source,imports:api.imports,prior_status:"NOT_INVOKED",axiom_commands:api.axiom_commands,stored_source:"source/"+item.module.replaceAll(".","/")+".lean.txt",source_reviews:item.source_reviews,origin:item.origin};
    additions.push(row);
    parsed.push({module:item.module,source:item.source,imports:api.imports,axiom_commands:api.axiom_commands,literal_print_commands:api.literal_print_commands});
  }
  const all=[...originalSubjects,...additions], byModule=new Map(all.map(x=>[x.module,x]));
  check("unique_new_subject_modules",byModule.size===all.length);
  const graph=JSON.parse(JSON.stringify(base.imports));
  for(const x of additions){check("new_module_absent_from_old_graph:"+x.module,!(x.module in graph));graph[x.module]=x.imports;}
  const external=new Set(base.external), state=new Map(), postorder=[];
  function visit(m){
    if(external.has(m))return;
    check("import_resolved:"+m,m in graph);
    if(state.get(m)===2)return;
    check("acyclic:"+m,state.get(m)!==1);
    state.set(m,1);for(const d of graph[m])visit(d);state.set(m,2);postorder.push(m);
  }
  visit(input.target);
  const reachable=new Set(postorder);
  for(const x of all)check("subject_reachable:"+x.module,reachable.has(x.module));
  const fixedMap=new Map(input.fixed103.subjects.map(x=>[x.module,x]));
  const originals=new Map(base.original_records.map(x=>[x.module,x]));
  const phase27=base.pending_dependency_cohorts.native218_phase27.unchanged_subject_record;
  const roles={remaining_sources:[],fixed103:[],phase27:[],originals:[]};
  for(const m of postorder){
    const categories=[byModule.has(m),fixedMap.has(m),m===phase27.module,originals.has(m)];
    check("unique_module_role:"+m,categories.filter(Boolean).length===1);
    const k=categories[0]?"remaining_sources":categories[1]?"fixed103":categories[2]?"phase27":"originals";roles[k].push(m);
  }
  const priority=[...base.build_order,...additions.map(x=>x.module)];
  check("priority_subject_set",priority.length===all.length && new Set(priority).size===all.length);
  const done=new Set(), buildOrder=[];
  while(buildOrder.length<all.length){
    const m=priority.find(n=>!done.has(n)&&graph[n].every(d=>!byModule.has(d)||done.has(d)));
    check("topological_subject_available",!!m);
    done.add(m);buildOrder.push(m);
  }
  check("old132_build_order_preserved",equal(buildOrder.filter(m=>originalSubjects.some(x=>x.module===m)),base.build_order));
  check("old132_subject_records_preserved",equal(originalSubjects,base.subjects));
  check("old_original_records_exact_and_complete",equal([...originals.keys()].sort(),roles.originals.slice().sort()));
  const requiredFixed=input.fixed103.compile_order.filter(m=>reachable.has(m)).map(m=>fixedMap.get(m));
  check("fixed103_required_old_records_exact",equal(requiredFixed.map(x=>x.module).sort(),base.pending_dependency_cohorts.fixed103.required_sources.map(x=>x.module).sort()));
  for(const row of base.pending_dependency_cohorts.fixed103.required_sources) check("fixed103_row_preserved:"+row.module,equal(row,fixedMap.get(row.module)));
  check("phase27_only_one",roles.phase27.length===1&&roles.phase27[0]===phase27.module);
  check("moving_boundary_excluded",!reachable.has("P196.W20ScalarT240.MovingBoundaryCompatibility"));
  const forbidden=input.excluded_modules||[];
  for(const m of forbidden)check("excluded_not_reachable:"+m,!reachable.has(m));
  const orderedSubjects=buildOrder.map(m=>byModule.get(m));
  const groups={};for(const x of all)groups[x.family]=(groups[x.family]||0)+1;
  const counts={remaining_sources:all.length,preserved_prior_sources:originalSubjects.length,added_sources:additions.length,remaining_axiom_commands:all.reduce((n,x)=>n+x.axiom_commands.length,0),full_repository_closure:postorder.length,external_modules:external.size,required_fixed103_sources:requiredFixed.length,required_native218_phase27_sources:roles.phase27.length,existing_originals:roles.originals.length,foundation_originals:base.original_records.filter(r=>r.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY").length,other_originals:base.other_original_records.length};
  const audits=[];let ordinal=0;
  for(const m of buildOrder)for(const command of byModule.get(m).axiom_commands)audits.push({ordinal:++ordinal,module:m,command:"#print axioms "+command,printed_declaration:command,source:byModule.get(m).source,observed_axioms:null});
  return {checks,counts,groups,subjects:orderedSubjects,additions,parsed_source_interfaces:parsed,build_order:buildOrder,imports:Object.fromEntries(postorder.map(m=>[m,graph[m]])),full_repository_order:postorder,external:[...external],required_fixed103:requiredFixed,unused_fixed103:input.fixed103.subjects.filter(x=>!reachable.has(x.module)).map(x=>({module:x.module,source:x.source})),axiom_inventory:audits,roles};
}
