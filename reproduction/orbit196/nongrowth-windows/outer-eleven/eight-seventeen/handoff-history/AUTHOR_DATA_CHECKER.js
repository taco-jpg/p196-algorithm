function verifyCanonicalTwelveFourteenHandoff(files,H){
 const rows=[];function c(id,v){rows.push({check:id,passed:!!v});}
 const j=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b);
 const targets=j("TARGETS.json").targets,ds=j("IMPORT_ROUTE_DELTA.json"),p=j("ENDPOINT_PROVIDERS.json"),dep=j("DEPENDENCY_BINDINGS.json"),contract=j("HANDOFF_CONTRACT.json");
 c("two_targets",targets.length===2);c("four_import_deltas",ds.groups.length===4);
 c("source_only_status",j("TARGETS.json").status==="CANONICAL_SOURCE_HANDOFF_PENDING_FRESH_NATIVE");
 for(const [i,d] of ds.groups.entries()){
  const old=files[d.original_file],now=files[d.current_file],op=H.pins(old),np=H.pins(now);
  c("delta_"+i+"_original_pin",eq(op,d.original));c("delta_"+i+"_new_pin",eq(np,d.current));
  c("delta_"+i+"_first_line",old.startsWith(d.before)&&now.startsWith(d.after)&&d.byte_offset===0);
  c("delta_"+i+"_whole_forward",d.after+old.slice(d.before.length)===now);
  c("delta_"+i+"_whole_inverse",d.before+now.slice(d.after.length)===old&&d.inverse_recovers_original);
  c("delta_"+i+"_only_import",/^import [A-Za-z0-9_.]+\n$/.test(d.before)&&/^import [A-Za-z0-9_.]+\n$/.test(d.after));
  c("delta_"+i+"_proof_suffix_exact",old.slice(old.indexOf("\n"))===now.slice(now.indexOf("\n")));
  c("delta_"+i+"_single_import",(now.match(/^import /gm)||[]).length===1);
 }
 const oldFamily=j("reference/SupportRefinements.json"),family=oldFamily[Object.keys(oldFamily)[0]],oldNames=new Set(family.endpoints);
 c("existing_family43",family.modules.length===43);c("existing_family140",family.endpoints.length===140&&new Set(family.endpoints).size===140);
 c("family_unchanged_pin",H.pins(files["reference/SupportRefinements.json"]).sha256==="e9e01fd2400f4cae0f488e292c5b51d401f5c37687852def80fd33ff80b404f0");
 for(const [i,t] of targets.entries()){
  const s=files[t.source.file],a=files[t.audit.file],os=files["original/"+t.label+"/Source.lean.txt"],oa=files["original/"+t.label+"/ImportedAudit.lean.txt"];
  const acc=j("original/"+t.label+"/ROOT_NATIVE_ACCEPTANCE.json"),old=acc.targets[0],e=t.endpoints[0],short=e.split(".").pop();
  c("target_"+i+"_one_endpoint",t.endpoints.length===1&&old.endpoints.length===1&&old.endpoints[0]===e);
  c("target_"+i+"_original_source_pin",H.pins(os).sha256===old.source_sha256&&H.pins(os).bytes===old.source_bytes);
  c("target_"+i+"_original_audit_pin",H.pins(oa).sha256===old.audit_sha256&&H.pins(oa).bytes===old.audit_bytes);
  c("target_"+i+"_canonical_source_pin",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(s)[k]===t.source[k]));
  c("target_"+i+"_canonical_audit_pin",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(a)[k]===t.audit[k]));
  c("target_"+i+"_full_source_type_exact",t.full_public_type===old.full_public_type&&s.includes("theorem "+short+t.full_public_type+" := by"));
  c("target_"+i+"_expanded_audit_type_exact",t.full_audit_type===old.full_audit_type&&a.includes("example"+t.full_audit_type+" :="));
  c("target_"+i+"_type_initial_LF",t.full_public_type.startsWith("\n")&&t.full_audit_type.startsWith("\n"));
  const tel=t.full_public_type.slice(0,t.full_public_type.indexOf(" :\n")+2);
  c("target_"+i+"_17_binders",(tel.match(/\([A-Za-z_]\w* :/g)||[]).length===17&&t.original_binders===17);
  c("target_"+i+"_14_premises",t.original_premises===14);
  c("target_"+i+"_five_implications",t.conclusion_implications===5&&t.full_public_type.includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →")&&t.full_public_type.includes("columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"));
  c("target_"+i+"_namespace_exact",s.includes("namespace "+t.original_module+"\n")&&s.includes("end "+t.original_module+"\n")&&t.source_namespace===t.original_module);
  c("target_"+i+"_no_namespace_route_rename",!s.includes("namespace "+t.canonical_module));
  c("target_"+i+"_source_import",s.startsWith("import "+t.direct_imports[0]+"\n"));
  c("target_"+i+"_audit_import",a.startsWith("import "+t.canonical_module+"\n"));
  c("target_"+i+"_all_old_after_import",s.slice(s.indexOf("\n"))===os.slice(os.indexOf("\n"))&&a.slice(a.indexOf("\n"))===oa.slice(oa.indexOf("\n")));
  c("target_"+i+"_new_source_hash",t.source.sha256!==old.source_sha256);
  c("target_"+i+"_new_audit_hash",t.audit.sha256!==old.audit_sha256);
  c("target_"+i+"_only_one_public_theorem",([...s.matchAll(/^theorem /gm)]).length===1);
  c("target_"+i+"_exact_complete_audit_apply",a.includes(e+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  c("target_"+i+"_only_one_print",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+e));
  const rg=j(t.registry.file),rk=Object.keys(rg),v=rg[rk[0]];
  c("target_"+i+"_registry_pin",["bytes","sha256","git_blob_sha1"].every(k=>H.pins(files[t.registry.file])[k]===t.registry[k]));
  c("target_"+i+"_one_registry_fragment",rk.length===1&&rk[0]===t.registry.key&&!Object.hasOwn(oldFamily,rk[0]));
  c("target_"+i+"_registry_new_module_only",eq(v.modules,[t.canonical_module])&&eq(v.roots,[t.canonical_module]));
  c("target_"+i+"_registry_provider",eq(v.endpoints,[e])&&eq(v.endpoint_modules,{[e]:t.canonical_module}));
  c("target_"+i+"_draft_registry",v.draft===true&&eq(v.claims,[]));
  c("target_"+i+"_new_endpoint_not_existing",!oldNames.has(e));
  c("target_"+i+"_no_native_object_relabel",t.new_canonical_native_acceptance===null&&t.new_canonical_object===null&&eq(t.original_object_provenance_only,old.object));
  c("target_"+i+"_exact_endpoint_map",p.providers.some(x=>x.endpoint===e&&x.provider_module===t.canonical_module&&x.full_public_type===t.full_public_type&&x.full_audit_type===t.full_audit_type&&x.canonical_object===null&&x.canonical_native_acceptance===null));
 }
 c("complete_two_endpoint_provider_list",p.providers.length===2&&p.additional_endpoint_count===2);
 c("Twelve_acceptance_original",H.pins(files["original/twelve/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="3c1870bae0b97d1065e13b2f16b43ab055c94184b563a8440775d3081a64e4e1");
 c("Fourteen_acceptance_original",H.pins(files["original/fourteen/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="cbdcb2b4bb07699474a8ae60b9ae64e86058fd124f7ca8c40aa7d0ac6c13f2ed");
 c("Twelve_initial_Fourteen_failure_preserved",j("original/twelve/ROOT_NATIVE_ACCEPTANCE.json").status==="ACCEPTED_TWELVE_ORIGINAL_THREE_STAGE_PREFIX_FOURTEEN_FAILED_EXCLUDED");
 const qp=H.pins(files["reference/CanonicalQOneTwoSupport.lean.txt"]);
 c("QOne_exact20452",qp.bytes===20452&&qp.sha256==="950631b5881eefb5db52d9c3e0b2fcc62369a922f9df362b7a0380f08237ebe7"&&qp.git_blob_sha1==="a73d915c638037adeca2b1e4842d3ba9a2934133");
 c("QOne_namespace_preserved",files["reference/CanonicalQOneTwoSupport.lean.txt"].includes("namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport\n"));
 c("two_new_dependency_edges",dep.new_edges.length===2&&dep.new_edges[0].from===targets[0].canonical_module&&dep.new_edges[0].to===dep.canonical_dependency.module&&dep.new_edges[1].from===targets[1].canonical_module&&dep.new_edges[1].to===targets[0].canonical_module);
 c("QOne_provider_in_existing_registry",Object.values(family.endpoint_modules).includes(dep.canonical_dependency.module));
 const absent=j("DESTINATION_ABSENCE.json");
 c("assembly_exact",absent.base==="ff71bcc358f7fbc2b5c3f919087772fdf06b2534"&&j("reference/ASSEMBLY_RAW_COMMIT.json").sha===absent.base);
 c("source_destinations_absent",["TwelveSupport.lean","FourteenSupport.lean"].every(n=>!absent.source_parent_entries.some(x=>x.name===n)));
 c("registry_destinations_absent",["TwelveSupport.json","FourteenSupport.json"].every(n=>!absent.registry_parent_entries.some(x=>x.name===n)));
 c("raw_root_matches_assembly",absent.raw_git_root.sha===j("reference/ASSEMBLY_RAW_COMMIT.json").tree.sha);
 c("raw_reproduction_chain",absent.raw_git_root.tree.find(x=>x.path==="reproduction").sha===absent.raw_git_reproduction.sha&&absent.raw_git_reproduction.tree.find(x=>x.path==="orbit196").sha===absent.raw_git_reproduction_orbit.sha);
 c("both_audit_destinations_absent_raw_ancestor",absent.audit_ancestor_absent_raw_git&&!absent.raw_git_reproduction_orbit.tree.some(x=>x.path==="nongrowth-windows"));
 c("six_destinations",contract.destinations.length===6&&new Set(contract.destinations).size===6);
 c("destinations_only_staged",contract.canonical_source_writes===0&&contract.ref_actions===0);
 c("no_native_model_original",contract.proof_execution===0&&contract.model_execution===0&&contract.original_endpoint_calls===0&&contract.canonical_native_acceptance===null);
 c("fresh_native_owner301",contract.fresh_native_required.owner===301&&contract.fresh_native_required.already_performed===false);
 c("exact_fresh_target_pair",eq(contract.fresh_native_required.modules,targets.map(t=>t.canonical_module))&&eq(contract.fresh_native_required.endpoints,p.providers.map(x=>x.endpoint)));
 return {schema:1,status:rows.every(x=>x.passed)?"PASS_CANONICAL_SOURCE_HANDOFF_DATA_ONLY":"FAIL_CANONICAL_SOURCE_HANDOFF_DATA_ONLY",checks:rows.length,failed:rows.filter(x=>!x.passed),records:rows,source_execution:0,model_execution:0,canonical_native_acceptance:null};
}
