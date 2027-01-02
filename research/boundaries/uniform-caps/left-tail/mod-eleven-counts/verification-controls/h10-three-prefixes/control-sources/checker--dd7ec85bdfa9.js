function auditPrefixThree(I,H){
 const out=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(test,label,topic){if(!test)throw Error("Check failed: "+label);out.push({topic,label,passed:true});}
 const d=I.selected;
 check(d.catalogue.sources.length===3&&d.specs.length===3,"exact selected three","selection");
 const ids=d.specs.map(s=>s.source.git_blob);
 check(eq(ids,["039d278a466d6a2187e24bd19e49291d6eb5d022","e146b9fe70396d1fa025f2bd88cabdded71c3ed6","3273045eba04b7ea1e7e235ce3a6557a102c3d0b"]),"frozen source IDs","selection");
 const funcs=s=>{const a={};for(const m of s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)){const ls=s.slice(m.index).split("\n");let n=ls[0].length+1;for(let j=1;j<ls.length;j++){if(ls[j]&&!/^[ \t#]/.test(ls[j]))break;n+=ls[j].length+1;}a[m[1]]=s.slice(m.index,m.index+n);}return a;};
 const oldF=funcs(I.basis.controller),newF=funcs(d.controller);
 check(eq(Object.keys(oldF),Object.keys(newF))&&Object.keys(newF).length===64,"same64 function names/order","controller");
 const changed=["build_imported_audit","preflight","check_target","root_file_creation_authority"];
 for(const n of Object.keys(oldF))check(changed.includes(n)?oldF[n]!==newF[n]:oldF[n]===newF[n],"function "+n+(changed.includes(n)?" exact scoped change":" literal"),"controller");
 let v=I.basis.controller,cursor=0,current="";
 for(const [i,e]of d.delta.spans.entries()){
  check(v.slice(e.start,e.end)===e.before,"delta old span "+i,"delta");
  check(e.start>=cursor,"delta ordering "+i,"delta");
  current+=v.slice(cursor,e.start)+e.after;cursor=e.end;
 }
 current+=v.slice(cursor);check(current===d.controller,"complete forward controller","delta");
 let back=current;for(let i=d.delta.spans.length-1;i>=0;i--){const e=d.delta.spans[i],p=e.start+d.delta.spans.slice(0,i).reduce((n,x)=>n+x.after.length-x.before.length,0);check(back.slice(p,p+e.after.length)===e.after,"delta new span "+i,"delta");back=back.slice(0,p)+e.before+back.slice(p+e.after.length);}
 check(back===I.basis.controller,"complete inverse controller","delta");
 const constants=s=>s.slice(s.indexOf("PROVIDER_SPECS ="),s.indexOf("def ident("));
 check(constants(I.basis.controller)===constants(d.controller),"all copied-provider constants byte literal","copy qualification");
 for(const n of ["validate_mod11_original_pass","validate_history_original_pass","validate_d434_original_pass","validate_legacy_copy_catalog","hydrate_providers","install_provider","assert_provider_integrity","run_process","limit_child","configure_deadline","network_allowed","api","resolve_direct_dependencies","reserve_original"])check(oldF[n]===newF[n],"critical original helper "+n,"copy qualification");
 const sourceCatalog=JSON.parse(I.source_catalog),types=JSON.parse(I.types);
 for(let i=0;i<3;i++){
  const t=d.catalogue.sources[i],s=d.specs[i],sealed=sourceCatalog.sources[i],driver=types.drivers[i];
  check(eq(H.ident(t.full_source_utf8),sealed.source),"source bytes "+i,"sources");
  check(eq(t.source_identity,sealed.source)&&t.module===sealed.module&&eq(t.imports,sealed.imports),"source owner/import "+i,"sources");
  check(t.imported_audit_source_utf8===driver.text&&eq(t.imported_audit_source_identity,driver.identity),"complete sealed driver "+i,"types");
  check(s.driver_prefix+s.imported_type_bindings.map(x=>x.command).join("\n\n")+"\n\n"+s.driver_suffix===driver.text,"driver exact construction "+i,"types");
  check(eq(t.exact_ordered_audit_names,[])&&eq(t.exact_ordered_imported_audit_names,[])&&t.expected_audit_count===0&&t.expected_imported_audit_count===0,"zero axiom audit scope "+i,"audits");
  for(const [j,b]of s.imported_type_bindings.entries()){
   check(b.qualified_name===driver.examples[j].name,"type qualified name "+i+":"+j,"types");
   check(b.complete_type===driver.examples[j].type,"complete literal type "+i+":"+j,"types");
   check(b.command==="example : "+b.complete_type+" := @"+b.qualified_name,"complete example "+i+":"+j,"types");
  }
  const lines=[...t.full_source_utf8.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm)].map(x=>x[1]);
  check(lines.length===60,"diagnostic count "+i,"diagnostics");
  for(let j=0;j<60;j++)check(lines[j]===sealed.ordered_diagnostics[j].directive&&s.diagnostic_names[j]===sealed.ordered_diagnostics[j].name,"exact diagnostic "+i+":"+j,"diagnostics");
  check(!/^\s*#(?:eval|reduce)\b/m.test(t.full_source_utf8),"no evaluation "+i,"diagnostics");
 }
 check(d.catalogue.reserved_aggregate_audits.names.length===22&&!d.catalogue.reserved_aggregate_audits.selected&&!d.catalogue.reserved_aggregate_audits.executed,"all22 reserved aggregate audits","audits");
 check(d.catalogue.unselected_structural_sources.length===14,"later14 unselected","selection");
 for(const s of d.catalogue.unselected_structural_sources)check(!ids.includes(s.source.git_blob)&&d.excluded.includes(s.source.git_blob)&&s.native_entry_authority===false&&s.source_claim_authority===false,"unselected "+s.module,"selection");
 check(d.excluded.includes("7a6c51b38ea907c087e0b225400186ec61bffb79"),"consumed7a6 excluded","selection");
 check(d.graph.copied_nodes.length===13&&d.graph.selected_nodes.length===3&&d.graph.total_nodes===16&&d.graph.unused_copies.length===0,"exact transitive union16","graph");
 const providers=JSON.parse(I.providers),all=[...providers.accepted_pairs,...providers.compiled_proof_providers];
 for(const [i,p]of all.entries()){const n=d.graph.copied_nodes[i];check(n.module===p.module&&eq(n.source,p.source)&&eq(n.object,p.object)&&eq(n.imports,p.imports)&&eq(n.transport,p.transport)&&eq(n.qualification,p.qualification??null),"literal copy row "+i,"graph");}
 check(eq(d.edges.map(e=>[e.consumer_index,e.provider_index]),[[2,1],[3,2]]),"exact selected edges","graph");
 const m=d.manifest,id=v=>H.ident(typeof v==="string"?v:JSON.stringify(v,null,2)+"\n");
 for(const [key,value]of [["controller_identity",d.controller],["source_catalog",d.catalogue],["provider_catalog",I.providers],["launcher_identity",d.launcher],["action_identity",d.action],["workflow_identity",d.workflow]])check(eq(m[key],id(value)),"manifest join "+key,"joins");
 check(eq(m.execution_budget.model,id(d.budget))&&eq(m.review_evidence.exact_delta,id(d.delta))&&eq(m.review_evidence.dependency_graph,id(d.graph)),"budget/delta/graph joins","joins");
 check(m.owner_anchor===8297535583&&m.root_binding_details.source_binding_count===3&&m.root_binding_details.source_binding_exact_field_count===31&&m.root_binding_details.current_admission_schema===d.admission&&eq(m.root_binding_details.admission_delimiters,["<!-- "+d.admission+" -->","<!-- /"+d.admission+" -->"]),"owner/typed admission","bindings");
 check(eq(m.limits,JSON.parse(I.basis.manifest).limits)&&m.cohort_budget_seconds===19800&&m.job_timeout_seconds===21600,"native/resource caps unchanged","budget");
 check(d.budget.normal_all_PASS_GETs===66+4+7+9+9&&d.budget.conservative_all_entered_GETs===66+4+83+9+27,"exact GET bounds95/189","budget");
 check(d.budget.artifacts.controller_maximum===9&&d.budget.artifacts.total_maximum===10&&d.budget.maximum_project_processes===9,"artifact/process maxima","budget");
 for(const p of d.budget.stage_patterns){
  let allowed=true,native=0,n=0;
  for(const st of p.stages){if(allowed){n++;native+=Math.min(st+1,3);allowed=st===3;}}
  check(p.entries===n&&p.project_processes===native&&p.normal_GETs===80+5*n&&p.conservative_GETs===162+9*n&&native<=9,"stage pattern "+p.pattern,"budget");
 }
 for(const p of d.budget.outcome_masks){let n=1;while(n<3&&p.pass_choices[n-1])n++;check(p.entries===n&&p.project_native_processes_maximum===3*n,"outcome mask "+p.mask,"budget");}
 for(const p of d.budget.cutoff_prefixes)check(p.entries>=0&&p.entries<=3&&p.project_native_processes_maximum===3*p.entries&&p.controller_artifacts_maximum===3+2*p.entries,"cutoff "+p.entries,"budget");
 check(d.budget.maximum_target_reserve_seconds===5260&&d.budget.final_preservation_reserve_seconds===1010&&d.budget.entry_cutoff_seconds_after_actual_job_start===13530,"unchanged finite deadline arithmetic","budget");
 check(I.rendered.files.length===3&&I.rendered.files.every(f=>Object.keys(f.binding).length===31)&&Object.keys(I.rendered.admission).length===7&&I.rendered.admission.entries.length===3,"JS actual cardinality fixtures","fixtures");
 check(I.rendered.files[0].binding.direct_project_dependency_plan[0].kind==="COPIED_EXACT_PROVIDER"&&I.rendered.files.slice(1).every(f=>f.binding.direct_project_dependency_plan[0].kind==="PLANNED_EARLIER_FRESH_TARGET"),"JS dependency binding plans","fixtures");
 check(I.negatives.count===80&&I.negatives.rejected===80&&I.negatives.records.every(x=>x.rejected),"80 JS negatives rejected","fixtures");
 check(I.python_status==="UNEXECUTED_NO_LOCAL_EXECUTION_ENVIRONMENT","Python execution not claimed","qualification");
 check(m.status==="PREPARED_FOR_DISTINCT_ROOT_REVIEW_NOT_AUTHORIZED"&&m.preparation.native_processes===0&&m.preparation.source_entry_claims===0&&m.preparation.ref_mutations===0,"inert preparation only","qualification");
 check(m.review_evidence.source_review.status==="PENDING_DISTINCT_ROOT_STRUCTURAL_SOURCE_REVIEW"&&m.review_evidence.source_review.peer===null,"source gate pending honest","qualification");
 return{schema:"B581_H10_PREFIX_THREE_STATIC_CHECKS_V1",count:out.length,passed:out.length,failures:0,topics:[...new Set(out.map(x=>x.topic))],checks:out,python_fixture_executed:false,native_processes:0,source_claims:0,refs_changed:0};
}
