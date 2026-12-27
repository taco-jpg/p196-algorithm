
eq("resolution/source/no_pending_imports_array",plan.mathematical_pending_imports,[]);
store("rootPersistentMetadataResolutions",[{failed_check:"source/no_pending_imports",resolved_by:"resolution/source/no_pending_imports_array",reason:"The plan encodes pending imports as an empty list, not a count. No source or prior passed comparison changes."}]);
const parent=g("history/parent_source_inventory.json"),workflow=load("rootPersistentProgram:workflow.yml.draftRaw"),coordinator=load("rootPersistentProgram:run_first_compile.pyRaw");
eq("parent/source_commit",parent.commit,"7e22cc845a83b10c65ab4aad453d5f265b8e0753");eq("parent/count",parent.files.length,5);eq("parent/unique",new Set(parent.files.map(x=>x.path)).size,5);eq("parent/prefix",parent.prefix,plan.parent_source_prefix);
const sparse=workflow.split("sparse-checkout: |\n")[1]?.split("      - name:")[0].split("\n").map(x=>x.trim()).filter(Boolean);
eq("workflow/sparse_exact",sparse,[plan.package,parent.prefix,".github/workflows"]);eq("workflow/artifact_parent",workflow.includes("            "+parent.prefix+"\n"),true);
eq("workflow/bootstrap_downloader_alias",pin("download_bootstrap_artifacts.py"),pin("helpers/download_bootstrap_artifacts.py"));eq("workflow/bootstrap_runtime_alias",pin("restore_runtime_portable.py"),pin("helpers/restore_runtime_portable.py"));
eq("workflow/branch",workflow.includes("branches: ["+plan.branch+"]"),true);eq("workflow/read_permissions",workflow.includes("permissions:\n  contents: read\n  actions: read\n"),true);eq("workflow/no_credentials",workflow.includes("persist-credentials: false"),true);
const named=g("metadata/named_dispatch_fields.json"),dispatch=g("activation_dispatch_contract.json"),planPin=H.describe(load("rootPersistentFile:plan.jsonRaw")),manifestPin=H.describe(load("rootPersistentOpsManifestRaw"));
eq("dispatch/fields",named.bindings,dispatch.bindings);eq("dispatch/count",named.bindings.length,27);
for(const x of named.bindings){const want=x.path==="source_manifest.json"?manifestPin:pin(x.path);if(x.identity!==null)eq("dispatch/pin/"+x.field,x.identity,want);eq("dispatch/request/"+x.field,request.required_review_fields[x.field],want.sha256);if(x.field in plan)eq("dispatch/plan/"+x.field,plan[x.field],want.sha256);eq("dispatch/coordinator_expression/"+x.field,coordinator.includes("'"+x.field+"': "+x.expression),true);}
eq("coordinator/plan_literal",coordinator.includes(planPin.sha256),true);
const rb=load("rootPersistentOpsReadback");
eq("readback/commit",rb.commit,"d77ca44097234dfe5f0c63f4502eccec1fdccac4");eq("readback/root_tree",rb.root_tree,"f0d6c5c2c40e8270ed28e7d694e5ea8a4c4c5169");
eq("readback/paths",rb.package_path_count,159);eq("readback/new_raws",rb.newly_created_blob_count,63);eq("readback/raw_exact",rb.newly_created_raw_bodies_exact,63);eq("readback/parent_subtree",rb.original_source_directory_exact,true);eq("readback/package_exact",rb.all_package_paths_exact,true);
const projection=g("owned_decoder/role_projection.json"),dc=g("owned_decoder/binding_contract.json"),intake=g("original_intake_contract.json"),decoder=load("rootPersistentProgram:owned_decoder/decode_owned_original.jsRaw"),producer=load("rootPersistentProgram:print_retained_diagnostics.pyRaw"),donorDecoder=load("rootPersistentProgramDonor:owned_decoder/decode_owned_original.jsRaw");
eq("decoder/roles",projection.roles.length,37);eq("decoder/unique_roles",new Set(projection.roles.map(x=>x.role)).size,37);eq("decoder/contract_roles",dc.roles.map(x=>x.role),projection.roles.map(x=>x.role));
for(const r of projection.roles){eq("decoder/JS_role/"+r.role,decoder.includes("['"+r.role+"',"+r.javascript_expression+"]"),true);eq("decoder/Python_role/"+r.role,producer.includes("('"+r.role+"', "+r.python_expression+", "),true);}
eq("decoder/protocol",projection.protocol,dc.protocol);eq("decoder/intake_protocol",intake.protocol,dc.protocol);eq("decoder/budgets",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
eq("decoder/limits",[dc.maximum_file_bytes,dc.maximum_total_bytes,dc.chunk_bytes,dc.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
eq("decoder/helpers_unchanged",decoder.slice(0,decoder.indexOf("function decodePersistentPrefixRegister0001")),donorDecoder.slice(0,donorDecoder.indexOf("function decodeDepthThreeAliasSeparation0001")));
const gate=s=>s.slice(s.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES="),s.indexOf("  const alphabet=",s.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES=")));
eq("decoder/whole_utf8_gate",gate(decoder),gate(donorDecoder));eq("decoder/whole_utf8_gate_length",H.describe(gate(decoder)).bytes,566);
eq("decoder/future_binding",dc.actual_provider_workspace,null);eq("decoder/uninvoked",dc.decoder_or_fixture_evaluated,false);eq("decoder/metadata_gate",intake.bounded_predecoder_metadata_gate.maximum_headers,2);
