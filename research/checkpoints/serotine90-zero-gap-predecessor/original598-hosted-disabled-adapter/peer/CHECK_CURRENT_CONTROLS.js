function reviewOriginal598(x) {
  const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  const eq=(a,b)=>same(canon(a),canon(b));
  const cp=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.git_blob_sha1||p.blob});
  const check=(id,pass,details)=>rows.push({id,pass:!!pass,details});
  const {runner,workflow,baselineRunner,baselineWorkflow,template,baselineTemplate,delta,custody,baselineCustody,manifest,baselineManifest,targets,source,audit,axioms,sourcePeer,author,tokenize}=x;
  function patched(raw,patches,reverse){let text=raw,observations=[];for(const p of reverse?[...patches].reverse():patches){const before=reverse?p.after:p.before,after=reverse?p.before:p.after,n=text.split(before).length-1;observations.push({id:p.id,observed:n,expected:p.occurrences});if(n!==p.occurrences)throw Error("patch occurrence "+p.id);text=text.split(before).join(after);}return{text,observations};}
  const rf=patched(baselineRunner,delta.runner_exact_patches,false),ri=patched(runner,delta.runner_exact_patches,true);
  const wf=patched(baselineWorkflow,delta.workflow_exact_patches,false),wi=patched(workflow,delta.workflow_exact_patches,true);
  check("runner_whole_forward20",rf.text===runner,{groups:rf.observations});
  check("runner_whole_inverse20",ri.text===baselineRunner,{groups:ri.observations});
  check("workflow_whole_forward10",wf.text===workflow,{groups:wf.observations});
  check("workflow_whole_inverse10",wi.text===baselineWorkflow,{groups:wi.observations});
  check("targets_json_loads_safe_form",/^TARGETS = json.loads\(".+"\)$/m.test(runner)&&targets.length===1);
  check("no_bare_json_names",!tokenize(runner).some(t=>["true","false","null"].includes(t.token)));
  const t=targets[0];
  const roots=custody.standard_runtime_roots;
  check("single_correct_target",t.module==="P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"&&custody.target.module===t.module&&manifest.module===t.module);
  for(const [name,p,data] of [["source",t.source_pin,source],["full_audit",t.audit_pin,audit],["imported_axioms",t.imported_axiom_pin,axioms]])check("exact_current_pin."+name,same(p,[data.pin.bytes,data.pin.sha256])&&t[name==="source"?"source_git_sha1":name==="full_audit"?"audit_git_sha1":"imported_axiom_git_sha1"]===data.pin.git_blob_sha1);
  check("source_peer_exact_join",t.source_review_blob===sourcePeer.pin.git_blob_sha1&&cp(sourcePeer.json.selected.source).git_blob===source.pin.git_blob_sha1&&cp(sourcePeer.json.selected.audit).git_blob===audit.pin.git_blob_sha1);
  const commandLines=s=>s.split("\n").filter(l=>/^#(?:print axioms|check) /.test(l));
  check("source_ordered3_queries",same(commandLines(source.text),t.source_commands)&&t.source_queries.length===3);
  check("full_audit_ordered3_queries",same(commandLines(audit.text),t.audit_commands)&&t.audit_queries.length===3);
  check("imported_audit_ordered3_queries",same(commandLines(axioms.text),t.imported_axiom_commands)&&t.imported_axiom_queries.length===3);
  check("all_three_endpoint_inventories_equal",same(t.source_queries,t.audit_queries)&&same(t.audit_queries,t.imported_axiom_queries));
  check("full13_literal_examples",(audit.text.match(/^example\b/gm)||[]).length===13&&t.literal_declarations===13&&t.public_theorem_declarations===3);
  check("four_gates",same(t.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&t.required_leaf_stage_count===4&&same(template.required_leaf_actions,t.required_leaf_stage_order));
  check("source_imports_exact",same(source.text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),t.source_imports)&&same(t.source_imports,custody.graph[t.module]));
  const selected=Object.keys(custody.providers),old=Object.keys(baselineCustody.providers),common=selected.filter(n=>old.includes(n)),added=selected.filter(n=>!old.includes(n)),removed=old.filter(n=>!selected.includes(n));
  check("selection119_plus6",selected.length===125&&old.length===129&&common.length===119&&added.length===6&&removed.length===10,{added,removed});
  check("retained119_literal",common.every(n=>same(custody.providers[n],baselineCustody.providers[n])));
  const oldRows=new Map(baselineManifest.rows.map(r=>[r.module,r])),newRows=new Map(manifest.rows.map(r=>[r.module,r]));
  check("retained119_transport_rows_literal",common.every(n=>same(oldRows.get(n),newRows.get(n))));
  check("selected125_rows",manifest.rows.length===125&&newRows.size===125&&selected.every(n=>newRows.has(n)));
  for(const name of added){
    const r=newRows.get(name),p=custody.providers[name],original=custody.added6_original_records.find(z=>z.module===name).complete_original_row;
    check("new_record."+name,eq(r.selected_record,p)&&eq(cp(r.raw_source),cp(original.raw_source))&&eq(cp(r.raw_object),cp(original.raw_object))&&eq(r.imports,original.imports)&&eq(r.original_authority,original.original_authority));
    check("new_transport_origin."+name,eq(p.authority,original.original_authority)&&eq(cp(r.source_transport.physical),cp(original.source_transport.physical))&&r.object_transport.physical.length===original.object_transport.physical.length&&r.object_transport.physical.every((z,i)=>eq(cp(z),cp(original.object_transport.physical[i].pin||original.object_transport.physical[i]))));
  }
  const allowedExternal=new Set(["Std","Lean.PrivateName"]),visited=new Set(),visiting=new Set();let graphPass=true;
  function visit(n){if(allowedExternal.has(n))return;if(visiting.has(n)){graphPass=false;return;}if(visited.has(n))return;if(!custody.graph[n]){graphPass=false;return;}visiting.add(n);custody.graph[n].forEach(visit);visiting.delete(n);visited.add(n);}
  visit(t.module);
  check("exact_target_reachable_graph",graphPass&&visited.size===126&&selected.every(n=>visited.has(n))&&Object.keys(custody.graph).length===126);
  const order=custody.topological_order,pos=new Map(order.map((n,i)=>[n,i]));
  check("topological_order",order.length===126&&new Set(order).size===126&&Object.entries(custody.graph).every(([n,deps])=>deps.every(d=>allowedExternal.has(d)||pos.get(d)<pos.get(n))));
  check("standard_roots",same(roots,["Lean.PrivateName","Std"])&&same(t.provider_scope.standard_runtime_roots,roots));
  check("source_object_totals",manifest.rows.reduce((s,r)=>s+r.raw_source.bytes,0)===1558299&&manifest.rows.reduce((s,r)=>s+r.raw_object.bytes,0)===102281952&&manifest.raw_totals.provider_sources===1558299&&manifest.raw_totals.provider_objects===102281952);
  check("86_physical_aliases",manifest.physical_git_inputs.length===86&&new Set(manifest.physical_git_inputs.map(p=>p.pin.git_blob)).size===86);
  check("unchanged_original334_archive",same(manifest.archives.original334_actions,baselineManifest.archives.original334_actions)&&same(Object.keys(manifest.archives),["original334_actions"]));
  check("categories83_plus42",same(manifest.categories,{original334_actions:83,historical_physical_carriers:42,individual_accepted_archives:0,m203_ordinary_git_files:0}));
  const rawRoutes=manifest.rows.filter(r=>r.object_transport.codec==="concat-base64");
  const codec=delta.runner_exact_patches.find(p=>p.id==="two_original_uncompressed_base64_routes").after;
  const expectedRaw=["P196.Actual196TwoFourteenOuterOneZeroCorrelation","P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext"];
  check("only_two_uncompressed_routes",same(rawRoutes.map(r=>r.module),expectedRaw)&&rawRoutes.reduce((s,r)=>s+r.object_transport.physical.length,0)===7);
  for(const r of rawRoutes){const p=r.object_transport;check("uncompressed_full_pins."+r.module,p.encoded&&p.encoded.bytes===p.physical.reduce((s,v)=>s+v.bytes,0)&&p.encoded.bytes<=16*1024*1024&&/^[0-9a-f]{40}$/.test(p.encoded.git_blob)&&/^[0-9a-f]{64}$/.test(p.encoded.sha256)&&eq(cp(p.raw_pin),cp(r.raw_object))&&!p.compressed&&!r.observed_member_receipt.object?.observed_compressed);}
  check("strict_base64_and_raw_bind",codec.includes("base64.b64decode(encoded, validate=True)")&&codec.includes('bind_identity(encoded, encoded_pin, "retained encoded object")')&&codec.includes('return bind_identity(compressed, row["raw_object"],')&&expectedRaw.every(n=>codec.includes('"'+n+'"')));
  check("compressed_branch_unchanged",codec.slice(codec.indexOf("        compressed_pin = route.get"))===delta.runner_exact_patches.find(p=>p.id==="two_original_uncompressed_base64_routes").before.slice(delta.runner_exact_patches.find(p=>p.id==="two_original_uncompressed_base64_routes").before.indexOf("        compressed_pin = route.get")));
  check("runtime_pins_preserved",same(template.standard_pins_sha256,baselineTemplate.standard_pins_sha256)&&runner.match(/^STANDARD_PINS = .+$/m)[0]===baselineRunner.match(/^STANDARD_PINS = .+$/m)[0]);
  check("resource_limits_preserved",same(template.limits,baselineTemplate.limits)&&template.runner_budget_seconds===750&&/timeout-minutes: 14/.test(workflow)&&/timeout-minutes: 13/.test(workflow));
  check("target_disabled",t.enabled===false&&t.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&t.provider_scope.provider_execution_permitted===false);
  check("fresh_activation_null",template.enabled===false&&["activation_id","approved_preparation_commit","approved_task_id","task","current_control_review_pin","current_genuine_control_review","current_root_ledger"].every(k=>template[k]===null));
  check("current_runner_workflow_hashes",template.approved_runner_sha256===x.runnerPin.sha256&&template.approved_workflow_sha256===x.workflowPin.sha256&&workflow.split(x.runnerPin.sha256).length===3);
  check("current_manifest_source_review_hashes",same(template.closed_manifest_pin,[x.manifestPin.bytes,x.manifestPin.sha256])&&same(template.current_source_review_pin,[sourcePeer.pin.bytes,sourcePeer.pin.sha256]));
  check("fresh_owner_journal_required",runner.includes('dedup["original598_owner797_journal_checked"] is True')&&runner.includes('task["agentNumber"] == 797')&&runner.includes('task["owner"] == "bowen"'));
  check("first_attempt_only",runner.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&workflow.includes('os.environ["GITHUB_RUN_ATTEMPT"]=="1"'));
  check("separate_unentered_target_cost",template.prior_accounting.selected_known_lower_bound_seconds==="0"&&template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_research_seconds===null&&template.prior_accounting.historical_engine_target==="P196.Direct196Overflow.BThreeFourTenSaturated"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
  check("historical_failed_unknown_retained",template.prior_accounting.original6697_status==="FAILED_PRESERVED_EMPTYLOG_TIMEOUT"&&template.prior_accounting.original30107_status==="UNKNOWN_NOT_REPEATED");
  check("no_provider_native",same(template.provider_restoration,{mode:"EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY",accepted_modules:125,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
  check("review_alias_required",workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&workflow.includes('assert [len(body),hashlib.sha256(body).hexdigest()]==expected'));
  check("main_activation_path_only",workflow.includes("branches:\n      - main")&&workflow.includes("original598-hosted-disabled-adapter/ACTIVATION.json")&&!workflow.includes("workflow_dispatch:"));
  check("read_only_token_permission",workflow.includes("permissions:\n  actions: read")&&!workflow.includes("contents: write"));
  check("always_upload_full_evidence",workflow.includes("if: always()")&&workflow.includes("compression-level: 0")&&workflow.includes("if-no-files-found: error"));
  check("prepared_roster_no_activation",author.prepared_paths.metadata_paths.every(p=>!p.path.endsWith("/ACTIVATION.json")&&!p.path.endsWith("/CURRENT_CONTROL_REVIEW.json")));
  return {rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),selection:{common:common.length,added,removed},qualification:"Current source/configuration and metadata-delta review only. No old346 suite, source proof review, provider/raw decode, Python/Lean/native or ref action."};
}