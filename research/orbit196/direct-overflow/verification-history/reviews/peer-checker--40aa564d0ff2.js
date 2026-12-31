return function review(input,H) {
  "use strict";
  const checks=[];
  const add=(name,ok,detail=null)=>checks.push({name,ok:!!ok,...(detail===null?{}:{detail})});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=s=>s.replace(/\s+/g," ").trim();
  const shapePin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const text=n=>input.files[n].body;
  const json=n=>JSON.parse(text(n));
  const sig=w=>JSON.stringify(w);
  const sortedWords=ws=>ws.map(sig).sort();
  const imports=s=>Array.from(s.matchAll(/^import ([^\n]+)$/gm),m=>m[1].trim()).flatMap(x=>x.split(/\s+/));
  function literalAt(s,offset) {
    let pos=offset;
    const ws=()=>{while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;};
    function value() {
      ws();
      const start=pos,ch=s[pos];
      if(ch==="["||ch==="(") {
        pos++;const end=ch==="["?"]":")",out=[];
        ws();
        if(s[pos]===end){pos++;return out;}
        while(true){
          out.push(value());ws();
          if(s[pos]===end){pos++;break;}
          if(s[pos]!==",")throw Error("Malformed numeric literal at "+pos);
          pos++;
        }
        if(ch==="("&&out.length!==2)throw Error("Non-pair tuple");
        return out;
      }
      const m=/^\d+/.exec(s.slice(pos));
      if(!m)throw Error("Unexpected numeric-literal token at "+start);
      pos+=m[0].length;return Number(m[0]);
    }
    const start=pos,data=value();
    return {data,start,end:pos,body:s.slice(start,pos)};
  }
  function decl(s,name) {
    const token="theorem "+name,at=s.indexOf(token);
    if(at<0)throw Error("Missing declaration "+name);
    const sep=s.indexOf(":= by",at);
    const rest=s.slice(sep+5);
    const stop=rest.search(/^\s*(?:(?:private )?theorem |#print axioms |end )/m);
    return {header:s.slice(at+token.length,sep).trim(),proof:(stop<0?rest:rest.slice(0,stop)).trim()};
  }
  for(const [n,x] of Object.entries(input.files)) add("input.identity."+n,same(H.pin(x.body),shapePin(x.pin)));
  add("utility.identity",same(H.pin(input.hash_utility.body),shapePin(input.hash_utility.pin)));
  const source=text("source"),full=text("full"),imported=text("imported");
  const delta=json("delta"),plan=json("plan"),contracts=json("contracts"),basis=json("ProviderBasis");
  const prior=json("PriorFrontier"),replay=json("replay"),ns="Direct196Overflow.BCOneOneEighthDepthSevenRows";
  const moduleName="P196."+ns,names=["newRows","new_rows_fast_exact","new_rows_ordinary_exact","new_rows_compatible_exact"];
  const definition="def newRows : List (List Nat × List (List Nat)) :=";
  const dataStart=source.indexOf("[",source.indexOf(definition)+definition.length);
  const src=literalAt(source,dataStart),rows=src.data;
  const fullPrefix="example : "+ns+".newRows = (";
  const aud=literalAt(full,full.indexOf("[",full.indexOf(fullPrefix)+fullPrefix.length));
  const contractData=literalAt(contracts.contracts[0].body,0);
  const selected=prior.added_history.open_frontier.filter(r=>r.depth===7);
  add("source.imports",same(imports(source),["P196.Agent104P620Witness.FastInverse"]));
  add("source.namespace",source.includes("namespace "+ns+"\n")&&source.endsWith("end "+ns+"\n"));
  add("source.settings",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 100000000"].every(x=>source.includes(x+"\n")));
  add("source.no_unchecked_admissions",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"")));
  add("data.row_count",rows.length===270&&delta.added.length===270&&selected.length===270);
  add("data.unique_source_words",new Set(rows.map(r=>sig(r[0]))).size===270);
  add("data.full_literal_identity",src.body.trim()===aud.body.trim());
  add("data.contract_literal_identity",src.body.trim()===contractData.body.trim());
  add("data.source_definition_boundary",source.slice(src.end,source.indexOf("private theorem row000")).trim()==="");
  add("data.audit_definition_boundary",full.slice(aud.end,full.indexOf("\n\nexample (row",aud.end)).trim()===") := rfl");
  add("data.contract_definition_boundary",contracts.contracts[0].body.slice(contractData.end).trim()==="");
  let total=0,ordinaryTotal=0,empty=0,filteredEmpty=0,edges=0,blocked=0;
  const reportRows=[];
  for(let i=0;i<rows.length;i++){
    const row=rows[i],saved=delta.added[i],old=selected[i],label=String(i).padStart(3,"0");
    const isWord=w=>Array.isArray(w)&&w.length===7&&w.every(x=>Number.isInteger(x)&&0<=x&&x<19);
    add("row."+label+".selected_input",same(row[0],saved.word)&&same(saved.word,old.word)&&saved.authorized_depth===7&&same(saved.initial_eighth_states,old.states));
    add("row."+label+".whole_fast_list",same(row[1],saved.all));
    add("row."+label+".full_and_contract_row",same(row,aud.data[i])&&same(row,contractData.data[i]));
    add("row."+label+".recorded_ordinary_membership",same([...new Set(sortedWords(row[1]))],[...new Set(sortedWords(saved.ordinary_all))]));
    add("row."+label+".recorded_ordinary_multiplicity",same(sortedWords(row[1]),sortedWords(saved.ordinary_all)));
    add("row."+label+".word_bounds",isWord(row[0])&&row[1].every(w=>isWord(w)&&w[0]>0));
    add("row."+label+".saved_partition",same(sortedWords(saved.all),sortedWords(saved.edges.concat(saved.blocked))));
    const proofName="row"+label;
    const expected="private theorem "+proofName+" :\n    fastPrefixPredecessors (newRows.getD "+i+" ([],[])).1 =\n      (newRows.getD "+i+" ([],[])).2 := by decide";
    const start=source.indexOf("private theorem "+proofName+" :");
    const end=i===269?source.indexOf("theorem new_rows_fast_exact",start):source.indexOf("private theorem row"+String(i+1).padStart(3,"0")+" :",start);
    add("row."+label+".kernel_check_index",i<rows.length&&source.slice(start,end).trim()===expected);
    total+=row[1].length;ordinaryTotal+=saved.ordinary_all.length;edges+=saved.edges.length;blocked+=saved.blocked.length;
    empty+=row[1].length===0;filteredEmpty+=saved.edges.length===0;
    reportRows.push({index:i,word:row[0],unfiltered_entries:row[1].length,ordinary_entries:saved.ordinary_all.length,filtered_entries:saved.edges.length,blocked_entries:saved.blocked.length});
  }
  add("data.all_unfiltered_entries",total===1150&&ordinaryTotal===1150);
  add("data.saved_filter_accounting",edges===858&&blocked===292&&edges+blocked===total);
  add("data.empty_counts_distinguished",empty===50&&filteredEmpty===145);
  add("source.exact_private_count",(source.match(/^private theorem row\d{3} :$/gm)||[]).length===270);
  const first=decl(source,"new_rows_fast_exact");
  const firstHeader="(row : List Nat × List (List Nat)) (member : row ∈ newRows) :\n    fastPrefixPredecessors row.1=row.2";
  const firstProof="simp only [newRows,List.mem_cons,List.not_mem_nil,or_false] at member\n  rcases member with "+Array(270).fill("rfl").join(" | ")+"\n"+rows.map((_,i)=>"  · exact row"+String(i).padStart(3,"0")).join("\n");
  add("public.fast_complete_type",first.header===firstHeader);
  add("public.fast_all_membership_cases",compact(first.proof)===compact(firstProof));
  const ordinary=decl(source,"new_rows_ordinary_exact"),compatible=decl(source,"new_rows_compatible_exact");
  const ordinaryHeader="(row : List Nat × List (List Nat)) (member : row ∈ newRows)\n    (predecessor : List Nat) :\n    predecessor ∈ prefixPredecessors row.1 ↔ predecessor ∈ row.2";
  const compatibleHeader="(row : List Nat × List (List Nat)) (member : row ∈ newRows)\n    (predecessor : List Nat) :\n    LongCompatible row.1 predecessor ↔ predecessor ∈ row.2";
  add("public.ordinary_complete_membership_type",ordinary.header===ordinaryHeader);
  add("public.ordinary_transfer",ordinary.proof==="rw [←fastPrefixPredecessors_mem_iff,new_rows_fast_exact row member]");
  add("public.compatible_complete_type",compatible.header===compatibleHeader);
  add("public.compatible_transfer",compatible.proof==="rw [←mem_prefixPredecessors_iff,new_rows_ordinary_exact row member]");
  const apiFast=decl(text("SourceFast"),"fastPrefixPredecessors_mem_iff"),apiOrdinary=decl(text("SourceInverse"),"mem_prefixPredecessors_iff");
  add("api.fast_public_full_type",compact(apiFast.header)==="{p s : List Nat} : s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p");
  add("api.ordinary_public_full_type",compact(apiOrdinary.header)==="{p s : List Nat} : s ∈ prefixPredecessors p ↔ LongCompatible p s");
  add("api.transfer_namespace",text("SourceFast").includes("namespace SevenColumn")&&text("SourceInverse").includes("namespace SevenColumn")&&source.includes("open SevenColumn"));
  add("api.long_compatible_original",text("SourceInverse").includes("inductive LongCompatible : List Nat → List Nat → Prop")&&text("SourceInverse").includes("unconstrained innermost carry")&&text("SourceInverse").includes("No assertion of full-word realizability"));
  add("api.neutral_nine_retained",text("SourceInverse").includes("def overflowFirst (v : Nat) : Nat := if v ≤ 9 then v + 9 else 9")&&text("SourceFast").includes("if 0 < v ∧ v ≤ 10 then"));
  add("api.terminal_carry_retained",text("SourceFast").includes("| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []")&&text("SourceInverse").includes("(terminal : ∃ z, z < 2 ∧ carry a z = y)"));
  const headers=[": List (List Nat × List (List Nat))",firstHeader,ordinaryHeader,compatibleHeader];
  const argumentsByIndex=["","row member","row member predecessor","row member predecessor"];
  for(let i=0;i<4;i++){
    const c=contracts.contracts[i];
    add("contract."+names[i],c.name===ns+"."+names[i]&&c.header===headers[i]&&c.arguments===argumentsByIndex[i]&&c.kind===(i===0?"definition":"theorem"));
  }
  const expectedFull="import "+moduleName+"\nopen SevenColumn\nopen "+ns+"\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\nexample : "+ns+".newRows = ("+src.body.trim()+") := rfl\n\n"+
    [1,2,3].map(i=>"example "+headers[i]+" := "+ns+"."+names[i]+" "+argumentsByIndex[i]).join("\n\n")+"\n\n"+
    names.map(n=>"#print axioms "+ns+"."+n).join("\n")+"\n";
  add("audit.whole_full_body",full===expectedFull);
  const expectedImported="import "+moduleName+"\n"+names.map(n=>"#check "+ns+"."+n+"\n#print axioms "+ns+"."+n).join("\n")+"\n";
  add("audit.whole_imported_body",imported===expectedImported);
  const sourceQueries=Array.from(source.matchAll(/^#print axioms (\S+)$/gm),m=>ns+"."+m[1]);
  add("audit.source_queries",same(sourceQueries,names.map(n=>ns+"."+n)));
  add("audit.event_counts",same([sourceQueries.length,0,(imported.match(/^#(?:check|print axioms) /gm)||[]).length,(full.match(/^#print axioms /gm)||[]).length],[4,0,8,4]));
  add("plan.target_count",plan.targets.length===1&&plan.target_count===1&&plan.pending_provider_count===0&&Object.keys(plan.pending_providers).length===0);
  const target=plan.targets[0];
  for(const [field,n] of [["source","source"],["audit","full"],["imported_audit","imported"]]) add("plan.target."+field,same(target[field],shapePin(input.files[n].pin)));
  add("plan.target_contracts",same(target.contracts,contracts.contracts)&&target.module===moduleName&&same(target.imports,imports(source)));
  add("plan.query_contract",same(target.query_names,names.map(n=>ns+"."+n))&&same(target.source_stage_query_contract,[4,0,8,4]));
  add("plan.source_only",plan.status==="SOURCE_ONLY_UNCOMPILED"&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
  add("plan.definition_counts",target.full_theorem_count===3&&target.predicate_bodies===0&&target.data_definition_bodies===1&&target.private_new_row_checks===270);
  const providerSources={"P196.Agent104P620Witness.PrefixInverse":"SourceInverse","P196.Agent104P620Witness.FastInverse":"SourceFast"};
  add("plan.original_provider_names",same(Object.keys(plan.providers),Object.keys(providerSources)));
  for(const [module,n] of Object.entries(providerSources)){
    const r=plan.providers[module];
    add("provider."+module+".literal_basis",same(r,basis.providers[module]));
    add("provider."+module+".source_identity",same(shapePin(r.source),shapePin(input.files[n].pin)));
    add("provider."+module+".original_imports",same(r.imports,imports(text(n))));
    add("provider."+module+".original_authority",r.authority.kind==="literal_base140"&&r.authority.key===module&&r.authority.pin.git_blob==="fc84d0afd73ebcc4eeb968f53b0d395433916e0f");
  }
  const graph=Object.fromEntries(Object.entries(providerSources).map(([m,n])=>[m,imports(text(n))]));graph[moduleName]=imports(source);
  add("plan.graph_source_headers",same(plan.graph,graph));
  const seen=new Set(),visiting=new Set(),order=[];let edgesCount=0,acyclic=true;
  function walk(m){if(seen.has(m))return;if(visiting.has(m)){acyclic=false;return;}visiting.add(m);for(const dep of graph[m]||[]){if(dep==="Std")continue;edgesCount++;walk(dep);}visiting.delete(m);seen.add(m);order.push(m);}
  walk(moduleName);
  add("plan.minimal_closure",acyclic&&seen.size===3&&edgesCount===2&&same(order,plan.topological_order)&&plan.node_count===3&&plan.reachable_node_count===3&&plan.project_import_edges===2&&plan.provider_count===2);
  add("plan.standard_root",same(plan.standard_roots,["Std"]));
  add("plan.basis_pin",same(plan.provider_authority_basis,shapePin(input.files.ProviderBasis.pin)));
  add("plan.data_pin",same(plan.new_rows_data,shapePin(input.files.delta.pin)));
  add("plan.generator_pin",same(plan.generator,shapePin(input.files.generator.pin)));
  add("provenance.kernel_literal_original",text("OriginalAdapter").includes(text("originalKernel"))&&text("generator").includes(text("originalKernel")));
  add("provenance.recorded_new_only",delta.scope.selected_words===270&&delta.scope.authorized_depth===7&&delta.scope.existing_inverse_calls===0&&delta.scope.fast_calls===270&&delta.scope.slow_calls===270&&delta.scope.cached_rows_skipped_before_evaluation===true);
  add("provenance.previous_and_current_counts",prior.cache_nodes===18353&&delta.parent_node_count===18353&&delta.node_count===18623);
  add("scope.saved_open_frontier",replay.open_frontier.length===856&&same(delta.frontier,replay.open_frontier)&&delta.root_status[0].kind==="open");
  const depthCounts=replay.open_frontier.reduce((o,r)=>(o[r.depth]=(o[r.depth]||0)+1,o),{});
  add("scope.saved_depth_counts",same(depthCounts,{"8":591,"9":202,"10":63}));
  add("scope.no_actual_claim",!/\b(?:Canonical|orbit|actual_|Admissible|False)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
  add("scope.no_filtered_row_proof",!/\b(?:filter|filteredPred|wordCode|lookupC|fset)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
  return {schema:"P196_DEPTH7_270_INDEPENDENT_SOURCE_SPEC_RESULT_V1",status:checks.every(x=>x.ok)?"PASS_SOURCE_SPEC_ONLY_UNCOMPILED":"REVIEW_CHECK_FAILURE",checks:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,failures:checks.filter(x=>!x.ok),comparisons:checks,row_inventory:reportRows,counts:{rows:rows.length,unfiltered_entries:total,ordinary_recorded_entries:ordinaryTotal,filtered_recorded_entries:edges,blocked_recorded_entries:blocked,unfiltered_empty:empty,filtered_empty:filteredEmpty,open_frontier:replay.open_frontier.length},boundaries:{new_inverse_evaluations:0,old_inverse_evaluations:0,graph_traversals:0,provider_replays:0,native_actions:0,object_acquisitions:0,ref_actions:0},qualification:"This checker parses and compares already recorded finite arrays and source/API/metadata only. It does not run either inverse function or any Lean certificate. Original fast/ordinary order is not part of the public equivalence."};
};
