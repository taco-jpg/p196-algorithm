
const h=new Function(load("metadataHashHelperLoaderRaw"))(),d=load("factored6Official_donor_files"),fs=load("factored6Official_files"),cfg=load("factored6Official_cfg"),scope=load("factored6Official_scope"),s=load("factored6ArtifactStrict_files"),o=load("factored6Official_original_files");
const derivations={},py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):Array.isArray(v)?"["+v.map(py).join(", ")+"]":typeof v==="object"?"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}":JSON.stringify(v);
function put(p,raw){fs[p]={raw,pin:h.pinText(raw)};}
function transform(p){let raw=d[p].raw;const edits=[];return {get raw(){return raw},rep(a,b,n){const count=raw.split(a).length-1;if(!count||n!==undefined&&count!==n)throw Error(p+" missing/count "+a+" "+count+"/"+n);const positions=[];let pos=-1;while((pos=raw.indexOf(a,pos+1))!==-1)positions.push(pos);edits.push({before:a,after:b,count,positions,before_sha256:h.pinText(raw).sha256});raw=raw.split(a).join(b);edits.at(-1).after_sha256=h.pinText(raw).sha256;return this;},num(a,b){return this.rep(String(a),String(b));},segment(start,end,replacement){const a=raw.indexOf(start),b=raw.indexOf(end,a);if(a<0||b<0)throw Error(p+" segment");return this.rep(raw.slice(a,b),replacement,1);},done(){put(p,raw);derivations[p]={schema:"p196-exact-text-source-derivative-v1",parent_commit:"0b7b907e2969fc99a9f8f7af9c064c0f4cea2ed1",parent_path:p,parent:d[p].pin,current:fs[p].pin,operations:edits.length,substitutions:edits.reduce((n,x)=>n+x.count,0),edits,source_evaluations:0};}};}
const rename=[
 ["reproduction/actual196_native_seeded_edge_trace_41ada/hosted_closed_namespace_repair1_same_object_official1",scope.prefix],
 ["reproduction/actual196_native_seeded_edge_trace_41ada/source_closed_namespace_repair_0001","reproduction/actual196_profile_factored_numeric_correspondence_41ada/source_abstract_selector_repair6"],
 ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace",cfg.MODULE],
 ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace",cfg.NAMESPACE],
 ["NativeEncodingCompleteness/NativeSeededEdgeTrace","AnchoredReachableOrder/ProfileFactoredNumericCorrespondence"],
 ["native_seeded_edge_trace/closed_namespace_repair1_same_object_official1","profile_factored_numeric_correspondence/repair6_same_object_official1"],
 ["native_seeded_edge_trace/closed_namespace_repair1_compile","profile_factored_numeric_correspondence/lookup_key_meaning_repair6_compile"],
 ["p196_native_seeded_edge_trace_closed_namespace_repair1_compile_staging","p196_profile_factored_numeric_correspondence_lookup_key_meaning_repair6_compile_staging"],
 ["native-seeded-edge-trace-closed-namespace-repair1-same-object-official1","profile-factored-numeric-correspondence-repair6-same-object-official1"],
 ["native-seeded-edge-trace-closed-namespace-repair1-same-object-official-only","factored-numeric-correspondence-repair6-same-object-official-only"],
 ["native-seeded-edge-trace","factored-numeric-correspondence-repair6"],
 ["NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1","FACTORED_NUMERIC_CORRESPONDENCE_REPAIR6"],
 ["NativeSeededEdgeTrace","ProfileFactoredNumericCorrespondence"]
];
function common(t){for(const [a,b]of rename)if(t.raw.includes(a))t.rep(a,b);return t;}
function digits(t,pairs){for(const [a,b]of pairs){const re=new RegExp("\\b"+a+"\\b","g");const words=[...t.raw.matchAll(re)];if(words.length){const lines=[...new Set(t.raw.split("\n").filter(line=>new RegExp("\\b"+a+"\\b").test(line)))];for(const line of lines)t.rep(line,line.replace(re,String(b)));}}return t;}
const source=d["plan.json"]?JSON.parse(d["plan.json"].raw):null;
const root=JSON.parse(o["root_strict_acceptance.json"].raw),peer=load("factored6ArtifactStrict_review");
let t=common(transform("official/run_same_object.py"));
t.rep(source.source_sha256,cfg.source.sha256).rep("SOURCE_BYTES = 7569","SOURCE_BYTES = 23918",1);
t.rep("endpoint['endpoint_count'] == 2","endpoint['endpoint_count'] == 4",1);
t.rep("[row['qualified_name'] for row in endpoint['endpoints']] == plan['endpoints'] and\n         [row['name'] for row in endpoint['endpoints']] ==\n         ['checked_constructor_labels', 'checked_seeded_edge_trace']","endpoint['endpoints'] == endpoint['qualified_endpoints'] == plan['endpoints'] and\n         [name.rsplit('.', 1)[1] for name in endpoint['endpoints']] ==\n         "+py(cfg.endpoint_names),1);
t.rep("inventory['required_dependency_modules'] == 40 and inventory['pending_full_dependency_modules'] == 0 and\n         ","inventory['missing_original_object_carriers'] == [] and\n         ",1);
t.rep("helper.NS = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'","helper.NS = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'",1);
t.rep("('NativeCNF.ProfileFactoredNumericCorrespondence',\n                            ['checked_constructor_labels', 'checked_seeded_edge_trace'],","("+py(cfg.NAMESPACE.slice("Agent104.DFASafety.".length))+",\n                            "+py(cfg.endpoint_names)+",",1);
t.rep("'seeded_edge_trace_same_object_official_only_helper'","'factored_repair6_same_object_official_only_helper'",1);
t.rep("review['endpoint_count'] == 2","review['endpoint_count'] == 4",1);
t.rep("fresh_endpoint_audits=2","fresh_endpoint_audits=4",1).rep("'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 4",1);
t.rep("two endpoints","four endpoints").rep("two endpoint statements","four endpoint statements");
digits(t,[[40,87],[41,88],[123,2471],[124,2472],[158,cfg.official_protection_count]]);
t.done();
put("official/replay_owned_module.py",d["official/replay_owned_module.py"].raw);
t=common(transform("print_retained_diagnostics.py"));t.done();
t=common(transform("owned_decoder/decode_owned_original.js"));
t.rep("decodeProfileFactoredNumericCorrespondenceClosedNamespaceRepair1SameObjectOfficialOnlyDiagnostics",cfg.decoder_function,1);t.done();
t=common(transform("workflow.yml.draft"));
t.rep("ProfileFactoredNumericCorrespondence closed namespace repair1 same-object official verification","ProfileFactoredNumericCorrespondence repair6 same-object official verification",1);
t.rep("reproduction/actual196_native_seeded_edge_trace_41ada","reproduction/actual196_profile_factored_numeric_correspondence_41ada");t.done();
t=common(transform("restore_inputs.py"));
t.rep(source.requirements_sha256,fs["official_restoration_requirements.json"].pin.sha256,2)
 .rep(source.checkout_payload_index_sha256,fs["official_checkout_payload_index.json"].pin.sha256,1)
 .rep("CHECKOUT_INDEX_BYTES = 19338","CHECKOUT_INDEX_BYTES = "+fs["official_checkout_payload_index.json"].pin.bytes,1)
 .rep(source.checkout_payload_tree,cfg.checkout.git_tree,1)
 .rep("'checkout_path': 'checkout_payloads/'","'checkout_path': 'official_checkout_payloads/'",1)
 .rep("'TWO_DECLARED_ARTIFACTS_MATCH'","'THREE_DECLARED_ARTIFACTS_MATCH'",1);
digits(t,[[102,cfg.checkout.entry_count],[11529655,cfg.checkout.total_payload_bytes],[3154488,cfg.checkout.maximum_payload_bytes],[142,cfg.restored_paths],[132,cfg.distinct_payloads],[123,2471],[124,2472],[40,87],[41,88]]);t.done();
t=common(transform("run_first_official.py"));
t.rep(source.source_sha256,cfg.source.sha256).rep(source.object_sha256,cfg.object.sha256);
t.rep("len(rows) == len(by_name) == inventory['required_dependency_modules'] == 40 and\n         inventory['accepted_dependency_modules'] == 40 and inventory['pending_full_dependency_modules'] == 0 and","len(rows) == len(by_name) == inventory['accepted_dependency_modules'] == 87 and\n         inventory['missing_original_object_carriers'] == [] and",1);
t.rep('["P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"]',JSON.stringify(cfg.direct_imports),1);
t.rep("Actual 40-pair inventory with genuine Constructor and FiniteTrace FULL records","Actual 87-pair inventory accepted by the genuine recovered strict review",1);
t.rep("'constructor_full_acceptance_sha256': plan['constructor_full_acceptance_sha256']","'original_custody_manifest_sha256': plan['original_custody_manifest_sha256']",1);
t.rep("'finite_trace_full_acceptance_sha256': plan['finite_trace_full_acceptance_sha256']","'original_compact_parser_receipt_sha256': plan['original_compact_parser_receipt_sha256']",1);
t.rep("len(parent_inventory['files']) == 8","len(parent_inventory['files']) == 5",1).rep("All eight exact Root namespace-repair source and reference paths","All five exact accepted abstract-selector repair source and reference paths",1);
const rootKeys=["status","strict_compile_accepted","module","source_preparation_commit","actual","source","object","accepted_dependencies","complete_closure","protected_inputs","protected_inputs_unchanged","endpoint_count","endpoints","compile_axiom_reports","old_import_compiles","old_proof_replays","new_target_compilations","official_replays","fresh_imported_axiom_audits","all_original_scopes_permanently_closed","original_archive_scope_closed","compact_parser_scope_closed","source_recompilation_forbidden","full_kernel_acceptance","P196"];
const peerKeys=["status","actual_source_commit","source_commit","source_tree","operations_parent","run_id","job_id","run_attempt","event","branch","workflow_path","module","module_count","source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob","compiler_status","returncode","new_target_compilations","compile_helper_invocations","accepted_dependencies","complete_closure","restored_inputs","protected_inputs","protected_inputs_unchanged","endpoint_count","endpoints","ordered_axioms","only_allowed_axioms","axioms_observed_in_original_compile","fresh_imported_axiom_audits","old_import_compiles","old_proof_replays","official_replays","full_kernel_acceptance","acceptance_scope","timeout_seconds","address_space_limit_bytes","lean_threads","stack_kib","warning_as_error","compile_contract","compile_receipt","compiled_only_report","old_compile_log_scope","recovery_original_log_requests","compact_parser_invocations","archive_endpoint_requests","archive_body_requests","old_stdout_decoder_invocations","all_original_scopes_permanently_closed","runtime_catalogue_failure_preserved"];
const er=Object.fromEntries(rootKeys.map(k=>[k,root[k]])),ep=Object.fromEntries(peerKeys.map(k=>[k,peer[k]]));if(Object.values(er).includes(undefined)||Object.values(ep).includes(undefined))throw Error("Undefined strict consumer");
t.segment("    expected_root = ","    for label, record, fields", "    expected_root = "+py(er)+"\n    expected_peer = "+py(ep)+"\n");
t.rep("root['independent_review']['sha256']","root['independent']['record']['sha256']",1)
 .rep("peer['compile_receipt_sha256']","peer['compile_receipt']['sha256']",1)
 .rep("root['compiled_only_report']['sha256'] == peer['compile_report_sha256']","binding['compiled_only_report']['sha256'] == peer['compiled_only_report']['sha256']",1)
 .rep("root['compiled_only_report']['bytes']","peer['compiled_only_report']['bytes']",1)
 .rep("'original_wrapper_invocations': 1","'original_wrapper_invocations': 0",1);
t.rep("review['endpoint_count'] == 2","review['endpoint_count'] == 4",1).rep("plan['endpoint_count'] == 2","plan['endpoint_count'] == 4",1);
t.rep(JSON.stringify(["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels","Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"]).split("Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace").join(cfg.NAMESPACE).replaceAll('","','", "'),JSON.stringify(cfg.endpoints),1);
t.rep("official['fresh_endpoint_audits'] == 2","official['fresh_endpoint_audits'] == 4",1).rep("'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 4",1);
t.rep("fresh two-endpoint audit","fresh four-endpoint audit",1);
digits(t,[[40,87],[41,88],[123,2471],[124,2472],[142,cfg.restored_paths],[158,cfg.official_protection_count],[7569,23918],[132912,1157392]]);
t.rep(d["plan.json"].pin.sha256,"__FACTORED6_OFFICIAL_PLAN_SHA__",1);t.done();
store("factored6Official_files",fs);store("factored6Official_derivations",derivations);store("factored6Official_expected_strict_selectors",{root:er,peer:ep});
return Object.fromEntries(Object.entries(derivations).map(([p,v])=>[p,{pin:v.current,operations:v.operations,substitutions:v.substitutions}]));
