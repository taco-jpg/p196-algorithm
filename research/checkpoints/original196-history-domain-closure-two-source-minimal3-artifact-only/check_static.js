function checkHistoryContinuationCore(x,id){
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),rows=[];
 const test=(topic,label,a,b)=>{const pass=eq(a,b);rows.push({topic,label,pass,actual:a,expected:b});if(!pass)throw Error(topic+": "+label);};
 const parse=s=>{const p=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)(?:\(|:)/gm)],r={};for(let i=0;i<p.length;i++)r[p[i][1]]=s.slice(p[i].index,i+1<p.length?p[i+1].index:s.length);return r;};
 const b=parse(x.base),d=parse(x.controller),w=parse(x.mixedBasis);
 test("identity","base",id(x.base),x.delta.original);test("identity","current",id(x.controller),x.delta.selected);
 test("delta","21 exact spans",x.delta.spans.length,21);let f=x.base;
 for(const s of x.delta.spans){test("delta",s.label+" unique before",f.split(s.before).length,2);test("delta",s.label+" before hash",id(s.before),s.before_identity);test("delta",s.label+" after hash",id(s.after),s.after_identity);f=f.replace(s.before,s.after);}
 test("delta","full forward",id(f),x.delta.selected);
 for(const s of [...x.delta.spans].reverse()){test("delta",s.label+" unique inverse",f.split(s.after).length,2);f=f.replace(s.after,s.before);}
 test("delta","full inverse",id(f),x.delta.original);
 const adapted=["validate_legacy_copy_catalog","hydrate_providers","preflight","preserve_initial_context","await_root_bindings","upload_package","check_target","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original","api"];
 const added=["validate_mod11_original_pass","validate_zero_entry_evidence","current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"];
 test("declarations","counts",[Object.keys(b).length,Object.keys(d).length],[64,70]);
 test("declarations","only six added",Object.keys(d).filter(n=>!b[n]).sort(),added.slice().sort());
 for(const n of Object.keys(b))test("declarations",n,adapted.includes(n)?d[n]!==b[n]:id(d[n]),adapted.includes(n)?true:id(b[n]));
 for(const n of ["check_target","root_binding_expected","root_file_creation_authority","read_root_binding","reserve_original",...added.slice(2)])test("continuation",n+" literal mixed basis",id(d[n]),id(w[n]));
 test("continuation","helper whole bytes",id(d.validate_zero_entry_evidence.trimEnd()+"\n"),id(x.helper.trimEnd()+"\n"));
 test("copy","validator whole bytes",id(d.validate_mod11_original_pass.trimEnd()+"\n"),id(x.copyValidator.trimEnd()+"\n"));
 test("copy","original legacy pairs literal",x.providers.accepted_pairs,x.originalProviders.accepted_pairs);
 test("copy","original authority pins literal",x.providers.authorities,x.originalProviders.authorities);
 test("copy","original runtime literal",x.providers.runtime,x.originalProviders.runtime);
 test("copy","three exact provider classes",[x.providers.count,x.providers.accepted_pairs.length,x.providers.compiled_proof_providers.length,x.providers.native_inline_providers.length,x.providers.donors.length],[3,2,1,0,0]);
 const pp=x.providers.compiled_proof_providers[0];
 test("copy","original FULL PASS policy",x.providers.original_FULL_PASS_authority,id(x.copyPolicyText));
 test("copy","new source/object/import",Object.fromEntries(["module","source","object","imports","transport"].map(k=>[k,pp[k]])),x.copyPolicy.expected_provider);
 test("copy","raw transport",pp.transport,{kind:"RAW_GIT",payload:pp.object});
 test("copy","validation flag default false",x.controller.includes("MOD11_COPY_VALIDATED = False"),true);
 test("copy","validation flag set after last original predicate",d.validate_mod11_original_pass.indexOf("    MOD11_COPY_VALIDATED = True")>d.validate_mod11_original_pass.indexOf("exact physical Git object readback differs"),true);
 test("copy","preflight validation order",d.preflight.indexOf("available = validate_legacy_copy_catalog()")<d.preflight.indexOf("validate_zero_entry_evidence()"),true);
 test("copy","legacy gate calls original PASS validator",d.validate_legacy_copy_catalog.includes("    validate_mod11_original_pass()\n"),true);
 test("copy","hydration requires gate",d.hydrate_providers.includes("if not MOD11_COPY_VALIDATED:"),true);
 const old=x.baseManifest.excluded_prior_source_ids,current=old.filter(s=>s!=="9a24550d2de2a7721d012966a395d3d244a88d6b");
 for(const s of["1da8e621ef4539a14761c2170cda665835745d38","eda26e97646a6d1f77c2c2c3af0a0022a7d1461b"])if(!current.includes(s))current.push(s);
 test("exclusions","exact held projection and accepted additions",x.manifest.excluded_prior_source_ids,current);
 test("exclusions","only9a removed",old.filter(s=>!current.includes(s)),["9a24550d2de2a7721d012966a395d3d244a88d6b"]);
 for(const k of["never_enter_source_ids","legacy_unknown_source_ids"])test("exclusions",k,x.manifest[k],x.baseManifest[k]);
 const ps=[...x.providers.accepted_pairs,...x.providers.compiled_proof_providers],seen=new Set(ps.map(p=>p.module)),map=new Map(ps.map(p=>[p.module,p])),targetNames=x.catalog.sources.map(t=>t.module),required=new Set();
 for(const t of x.catalog.sources)map.set(t.module,{source:t.source_identity,imports:t.imports});
 function visit(n,path=[]){if(path.includes(n))throw Error("cycle");const p=map.get(n);if(!p)throw Error("missing "+n);for(const q of p.imports.filter(a=>a.startsWith("P196.")))visit(q,[...path,n]);if(!targetNames.includes(n))required.add(n);}
 test("source","source order",x.catalog.sources.map(t=>t.source_identity.git_blob),["9a24550d2de2a7721d012966a395d3d244a88d6b","52ceed2ef7176544137f200dccd9fd65c4dbc6e2"]);
 x.catalog.sources.forEach((t,i)=>{
  const label="target"+(i+1),ns=[...t.full_source_utf8.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(m=>m[1]),names=[...t.full_source_utf8.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  test("source",label+" source bytes",id(t.full_source_utf8),t.source_identity);
  test("source",label+" imports",[...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports);
  test("source",label+" namespace",ns.length,1);
  test("source",label+" literal audit directives",names.map(n=>"#print axioms "+n),t.literal_audit_directives);
  test("source",label+" exact resolved audits",names.map(n=>ns[0]+"."+n),t.exact_ordered_audit_names);
  test("source",label+" audit vectors",t.exact_ordered_imported_audit_names,t.exact_ordered_audit_names);
  test("source",label+" public bindings",t.audit_bindings.map(b=>b.declaration_visibility),names.map(()=>"public"));
  test("source",label+" path",t.relative_source,t.module.replaceAll(".","/")+".lean");
  test("source",label+" current order",[t.full_topological_sequence,t.original_catalog_sequence],[i+1,null]);
  test("source",label+" no unqualified dependencies",t.imports.filter(n=>n.startsWith("P196.")).every(n=>seen.has(n)),true);
  const lines=["import "+t.module,""];for(const n of t.exact_ordered_audit_names)lines.push("#print axioms "+n,"");
  test("source",label+" complete imported audit",t.imported_audit_source_utf8,lines.join("\n"));
  test("source",label+" imported identity",id(t.imported_audit_source_utf8),t.imported_audit_source_identity);
  test("source",label+" forbidden constructs",/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8),false);
  seen.add(t.module);visit(t.module);
 });
 test("graph","exact required copied closure",[...required].sort(),ps.map(p=>p.module).sort());
 test("graph","counts",[map.size,required.size,x.providers.required_union,x.providers.unused_providers],[5,3,3,0]);
 test("graph","sole selected edge",x.catalog.selected_target_dependencies,[{consumer_index:2,provider_index:1,module:x.catalog.sources[0].module,source:x.catalog.sources[0].source_identity,required_status:"REQUIRE_FULL_PASS"}]);
 test("graph","audit vector",x.catalog.audit_vector,[4,3]);
 const pol=x.policy,h=pol.source_contracts[0];
 test("policy","full embedded policy",x.manifest.zero_entry_continuation_policy,pol);
 test("policy","full admissions",x.manifest.unentered_original_admissions,pol.source_contracts);
 test("policy","exact catalog/provider pins",[pol.current_source_catalog,pol.current_copy_base],[id(x.catalogText),id(x.providerText)]);
 test("policy","continued and fresh",[pol.continued_target_indices,pol.fresh_target_indices],[[1],[2]]);
 test("policy","old3 current1",[h.original_target_index,h.current_target_index],[3,1]);
 test("policy","full original held binding",id(h.original_binding_full_utf8),h.original_binding_identity);
 test("policy","zero-entry invariant",[h.original_native_entries,h.maximum_total_source_native_entries,h.recursive_continuation],[0,1,false]);
 test("policy","current copied plan",h.current_dependency_plan,[{kind:"COPIED_EXACT_PROVIDER",module:pp.module,source:pp.source,object:pp.object}]);
 for(const k of["source_identity","full_source_utf8","exact_ordered_audit_names"])test("policy","old source literal "+k,x.originalCatalog.sources[2][k],x.catalog.sources[0][k]);
 test("policy","original binding audit statement",JSON.parse(h.original_binding_full_utf8).ordered_audits,h.ordered_audits);
 for(const k of["runtime","checker","limits","allowed_axioms","audit_probe","publication_transport","repository_api_mutations","maximum_artifacts","root_binding_policy","root_binding_wait_seconds","root_binding_max_polls","global_source_entry_prefix","fresh_dependency_policy","current_snapshots","preservation","cohort_budget_seconds","job_timeout_seconds","artifact_accounting"])test("limits",k,x.manifest[k],x.baseManifest[k]);
 for(const[k,s]of Object.entries({controller_identity:x.controller,source_catalog:x.catalogText,provider_catalog:x.providerText}))test("manifest",k,x.manifest[k],id(s));
 test("manifest","copy policy pin",x.manifest.original_full_pass_copy_authority,id(x.copyPolicyText));
 test("manifest","typed counts",x.manifest.root_binding_details.source_binding_exact_field_counts,[36,31]);
 test("manifest","admission fields",x.manifest.root_binding_details.admission_exact_keys,["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"]);
 test("manifest","inert status",x.manifest.status,"PREPARED_INERT_REQUIRES_DISTINCT_ROOT_CONTROL");
 const route='        or path == "/contents/'+h.proposed_once_only_continuation_path+'?ref=main"\n';
 test("route","sole exact allowance addition",d.api.replace(route,""),b.api);
 const sourceIds=x.catalog.sources.map(t=>t.source_identity.git_blob),g="/contents/"+x.manifest.global_source_entry_prefix+"/",q="/contents/"+h.proposed_once_only_continuation_path+"?ref=main";
 const allowed=p=>/^\/git\/blobs\/[0-9a-f]{40}$/.test(p)||/^\/commits\/[0-9a-f]{40}$/.test(p)||sourceIds.some(s=>p===g+s+".json?ref=main")||p===q||p==="/issues/comments/8211901373"||p==="/actions/runs/900000000001"||p==="/actions/runs/900000000001/attempts/1/jobs?per_page=100"||/^\/actions\/artifacts\/[0-9]+$/.test(p);
 for(const[p,v]of[[q,true],[g+sourceIds[0]+".json?ref=main",true],[g+sourceIds[1]+".json?ref=main",true],["/git/blobs/"+"a".repeat(40),true],["/commits/"+"a".repeat(40),true],["/issues/comments/8211901373",true],["/actions/runs/900000000001",true],["/actions/runs/900000000001/attempts/1/jobs?per_page=100",true],["/actions/artifacts/18408326917",true],[q.replace("?ref=main","?ref=other"),false],[q.replace(sourceIds[0],sourceIds[1]),false],[q.replace("?ref=main",""),false],[g+"a".repeat(40)+".json?ref=main",false],["/commits?path="+h.original_global_path,false],["/actions/jobs/164583796173/logs",false],["/actions/artifacts/18408326917/zip",false],["/issues/comments/1",false],["/actions/runs/900000000001/attempts/2/jobs?per_page=100",false]])test("route",p,allowed(p),v);
 test("guard","binding live copies3",d.await_root_bindings.includes("len(INITIAL_PROVIDER_MODULES) != 3"),true);
 test("guard","hydration live copies3",d.hydrate_providers.includes("len(PROVIDER_PINS) != 3 or len(INITIAL_PROVIDER_MODULES) != 3"),true);
 test("guard","three native guards",(d.check_target.match(/revalidate_continuation_before_process\(target, record,/g)||[]).length,3);
 for(const[label,stage]of[["compile","compile"],["official-checker","official_checker"],["imported-audit","imported_audit"]]){const a='revalidate_continuation_before_process(target, record, name + "-'+label+'", "'+stage+'")',p='run_process(name + "-'+label+'"';test("guard",label+" immediate stage order",d.check_target.indexOf(a)>=0&&d.check_target.indexOf(a)<d.check_target.indexOf(p),true);}
 test("guard","same-run parent resolver literal",id(d.resolve_direct_dependencies),id(b.resolve_direct_dependencies));
 test("budget","26 original metadata inputs",new Set([...Object.values(pol.pins),...Object.values(x.copyPolicy.pins)].map(p=>p.git_blob)).size,26);
 test("budget","41 immutable requests",x.budget.immutable_GETs.total,41);
 test("budget","79 normal requests",x.budget.normal_all_PASS_GETs,41+4+3+5+19+7);
 test("budget","150 conservative requests",x.budget.conservative_all_entered_GETs,41+4+3+62+19+21);
 for(const k of["limits","artifacts","maximum_target_reserve_seconds","final_preservation_reserve_seconds","entry_cutoff_seconds_after_actual_job_start"])test("budget",k+" literal",x.budget[k],x.baseBudget[k]);
 test("budget","finite tables",[x.budget.outcome_masks.length,x.budget.stage_patterns.length,x.budget.cutoff_prefixes.length],[4,16,3]);
 for(let mask=0;mask<4;mask++){const r=x.budget.outcome_masks[mask],entered=[true,!!(mask&1)],n=entered.filter(Boolean).length,gets=16+(entered[1]?3:0),art=3+2*n;test("budget","outcome"+mask,{entered:r.entered,effective:r.effective_passes,normal:r.normal_GETs,max:r.conservative_GETs,art:r.controller_artifacts_maximum},{entered,effective:[!!(mask&1),!!(mask&1)&&!!(mask&2)],normal:41+4+3+5+gets+art,max:41+4+3+62+gets+3*art,art});}
 for(let k=0;k<16;k++){const r=x.budget.stage_patterns[k],a=k%4,b=Math.floor(k/4),entered=[true,a===3],gs=Math.min(a+1,3),n=entered.filter(Boolean).length,gets=4+4*gs+(entered[1]?3:0),art=3+2*n;test("budget","stages"+k,{entered:r.entered,processes:r.project_processes,guards:r.continuation_guard_stages,normal:r.normal_GETs,max:r.conservative_GETs},{entered,processes:gs+(entered[1]?Math.min(b+1,3):0),guards:gs,normal:41+4+3+5+gets+art,max:41+4+3+62+gets+3*art});}
 for(let n=0;n<3;n++){const r=x.budget.cutoff_prefixes[n],gets=n===0?0:n===1?16:19,art=3+2*n;test("budget","cutoff"+n,[r.entered,r.project_processes_maximum,r.controller_artifacts_maximum,r.normal_GETs,r.conservative_GETs],[n,3*n,art,41+4+3+5+gets+art,41+4+3+62+gets+3*art]);}
 for(const[k,f]of[["total_payload_bytes",p=>p.transport.payload.bytes],["total_source_bytes",p=>p.source.bytes],["total_exact_decoded_object_bytes",p=>p.object.bytes]])test("budget",k,x.budget.transport_payloads[k],ps.reduce((n,p)=>n+f(p),0));
 test("budget","guard reserve",x.budget.continuation_guard_budget.maximum_total_seconds<=240,true);
 test("budget","hard GET cap",x.budget.conservative_all_entered_GETs+150<750,true);
 test("typed","36/31 fields",x.typed.positive_binding_field_counts,[36,31]);
 test("typed","81 negatives",x.typed.negative.length,81);test("typed","all rejected",x.typed.negative.every(r=>r.rejected===true),true);
 return{schema:"ORIGINAL196_HELD_HISTORY_CLOSURE_COMPLETE_STATIC_CHECKS_V1",status:"ALL_COMPARISONS_PASS",checks:rows.length,failures:0,topics:[...new Set(rows.map(r=>r.topic))],rows,qualification:"Pure-JS exact identities, declarations, custody/schema data, typed fixtures and finite tables only. No Python, Lean, checker, repository authority, native process or binary payload action was performed."};
}