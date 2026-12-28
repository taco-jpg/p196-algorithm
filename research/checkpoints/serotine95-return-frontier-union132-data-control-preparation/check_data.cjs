function checkData(T,E,V,H){
const checks=[],q=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const S=JSON.parse(T.scope_json),C=JSON.parse(T.selected_source_closure_json),I=JSON.parse(T.full_type_inventory_json),P=JSON.parse(T.project_closure_json),U=JSON.parse(T.provider_union132_json),B=JSON.parse(T.baseline_union),D=JSON.parse(T.received_descriptor),M=JSON.parse(T.cache_manifest),BM=JSON.parse(T.baseline_cache),RD=JSON.parse(T.restoration_delta_json);
q("exact_ordinary_input_scope",E.length===43&&new Set(E.map(x=>x.id)).size===43&&Object.keys(T).length===43);
for(const r of E){const h=H(T[r.id]);q("whole_input_"+r.id,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);}
q("unarmed_data_preparation",V.current_executable_control_approval===false&&V.read_only_preparation===true&&S.source_commit===null&&S.root_control_review===null&&S.independent_control_review===null);
q("eight_twentyone_twentyfour_scope",S.new_module_count===8&&S.new_endpoint_count===21&&S.new_native_stages===24&&S.old_module_count===132&&S.provider_union_count===132&&S.targets.length===8);
q("zero_old_execution_and_canonical_keys",S.old_builds===0&&S.old_replays===0&&S.new_tool_builds===0&&S.canonical_verifier_invoked===false&&S.receiver_original_requests_in_this_gate===0);
q("source_closure_and_inventory_counts",C.new_module_count===8&&C.new_endpoint_count===21&&C.new_native_stages===24&&I.new_module_count===8&&I.new_endpoint_count===21&&C.modules.length===8&&I.modules.length===8);
q("same_selected_target_order",eq(S.targets.map(x=>x.module),C.modules.map(x=>x.module))&&eq(C.modules.map(x=>x.module),I.modules.map(x=>x.module))&&eq(V.new_target_order,C.modules.map(x=>x.module)));
q("exact132_provider_metadata",U.provider_count===132&&U.ready_provider_count===132&&U.source_object_files===264&&U.providers.length===132&&U.order.length===132);
q("all129_rows_and_order_literal",eq(U.providers.slice(0,129),B.providers)&&eq(U.order.slice(0,129),B.order));
q("no_old_or_new_provider_alias",new Set(U.order).size===132&&eq(U.order,U.providers.map(x=>x.module)));
q("root_actual_admission_retained",U.root_custody_admission_confirmed===true&&U.custody_admission_origin.commit===V.root_custody_admission&&U.base_provider_count===129);
const added=U.providers.slice(129);q("exact_received_three_order",eq(added.map(x=>x.module),D.module_order)&&D.module_order.length===3);
for(const row of added){const actual=D.providers[row.module];q("admitted_pair_"+row.module,!!actual&&eq(row.imports,actual.imports)&&["source","object"].every(k=>row[k].bytes===actual[k].bytes&&row[k].sha256===actual[k].sha256));q("received_authority_"+row.module,row.restoration==="received_upper_fourth_three"&&row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.accepted_proof_replay_allowed===false);}
q("previous_receiving_latches_closed",D.status==="VERIFIED"&&D.received_original_requests===1&&D.native_processes===0&&D.accepted_proof_processes===0&&D.original_stage_receipts===9&&D.selected_member_count===24);
const mapkeys=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
let endpointCount=0;for(let i=0;i<8;i++){const m=C.modules[i],s=S.targets[i],inv=I.modules[i],src=T["target"+(i+1)+"_source"],aud=T["target"+(i+1)+"_audit"],g=JSON.parse(T["target"+(i+1)+"_genuine"]);endpointCount+=m.endpoints.length;
q("target_"+i+"_same_authorities",m.source.commit===s.source_origin_commit&&m.audit.commit===s.audit_origin_commit&&m.source.path===s.source_origin_path&&m.audit.path===s.audit_origin_path&&m.genuine.commit===s.original_source_review.commit&&m.genuine.git_blob===s.original_source_review.git_blob);
q("target_"+i+"_source_pin",H(src).git_blob===m.source.git_blob&&H(src).bytes===m.source.bytes&&s.source_git_blob===m.source.git_blob&&s.source_sha256===m.source.sha256&&s.source_bytes===m.source.bytes);
q("target_"+i+"_audit_pin",H(aud).git_blob===m.audit.git_blob&&H(aud).bytes===m.audit.bytes&&s.audit_git_blob===m.audit.git_blob&&s.audit_sha256===m.audit.sha256&&s.audit_bytes===m.audit.bytes);
q("target_"+i+"_current_genuine",g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0&&g.source_origin===m.source.commit&&g.audit_origin===m.audit.commit);
q("target_"+i+"_review_source_pair",g.source.git_blob===m.source.git_blob&&g.audit.git_blob===m.audit.git_blob&&g.source.bytes===m.source.bytes&&g.audit.bytes===m.audit.bytes);
q("target_"+i+"_endpoint_count",eq(m.endpoints,s.endpoints)&&eq(m.endpoints,g.endpoints)&&eq(m.endpoints,inv.endpoints)&&m.explicit_imported_types===m.endpoints.length&&g.explicit_imported_types===m.endpoints.length);
for(const key of mapkeys)q("target_"+i+"_complete_map_"+key,eq(m[key],g[key])&&eq(m[key],inv[key]));
q("target_"+i+"_literal_imports",eq((src.match(/^import .*$/gm)||[]).map(x=>x.slice(7)),m.imports)&&eq(m.imports,s.imports));
q("target_"+i+"_no_untrusted_proof_holes",!/\b(sorry|admit|native_decide|run_tac|unsafe)\b|^\s*(axiom|opaque|constant)\s/m.test(src+"\n"+aud));
const ar=aud.split("\nexample").slice(1);
q("target_"+i+"_full_expanded_examples",ar.length===m.endpoints.length&&ar.every((x,j)=>x.split(":=")[0]===m.raw_expanded_types[m.endpoints[j]]));
for(const e of m.endpoints){const sn=e.split(".").at(-1),raw=src.split("theorem "+sn)[1]?.split(":=")[0];q("literal_public_header_"+e,raw===m.raw_public_types[e]&&raw===m.raw_expanded_types[e]&&raw.trim()===m.full_public_types[e]);q("explicit_imported_caller_"+e,(()=>{const body=ar[m.endpoints.indexOf(e)].split(":=")[1].split(/\n(?:#print|end )/)[0].trim().replace(/\s+/g," "),call=e+" "+m.argument_order[e].join(" ");return (body===call||body==="by exact "+call)&&m.argument_order[e].length===m.explicit_argument_counts[e];})());}
for(const role of ["source","audit","genuine"]){const r=V.staged_target_leaves.find(x=>x.id==="target"+(i+1)+"_"+role);q("staged_target_"+i+"_"+role,!!r&&r.leaf.sha===m[role].git_blob&&r.leaf.size===m[role].bytes&&r.leaf.mode==="100644");}
}
q("all21_distinct_endpoints",endpointCount===21&&new Set(C.modules.flatMap(x=>x.endpoints)).size===21);
q("project_exact140_nodes",P.old_module_count===132&&P.new_module_count===8&&P.new_endpoint_count===21&&P.new_native_stages===24&&P.project_order.length===140&&new Set(P.project_order).size===140);
const projectModules=[...U.providers,...C.modules],by=new Map(projectModules.map(x=>[x.module,x])),order=new Map(P.project_order.map((x,i)=>[x,i]));let edges=0,topological=true,edgeMaps=true;
for(const [name,row]of by){const deps=row.imports.filter(x=>x.startsWith("P196."));edges+=deps.length;if(!eq(P.project_edges[name],deps))edgeMaps=false;for(const d of deps)if(!by.has(d)||order.get(d)>=order.get(name))topological=false;}
q("exact274_dependency_edges",edges===274&&Object.keys(P.project_edges).length===140&&edgeMaps);
q("all_dependencies_resolve_topologically",topological&&by.size===140&&P.project_order.every(x=>by.has(x)));
q("eighth_bound_to_current_seventeen_supplier",C.modules[7].source.commit==="a3244313477ae5c1d2e09c22031979ffada11348"&&C.modules[5].source.commit==="52a09bd1c6bc23566b93159792a5f65e72098457"&&C.modules[7].genuine.commit==="714fba11d6fb7b4ad57551b7dd97e692f8f0ab25");
q("legacy_key_counts_unchanged",P.native_reexecution_of_old===0&&C.native_acceptance===false);
const cacheKey=x=>x.original_commit+":"+x.original_path,baseline=new Map(BM.entries.map(x=>[cacheKey(x),x])),current=new Map(M.entries.map(x=>[cacheKey(x),x]));q("exact627_cache_addresses",M.entries.length===627&&current.size===627&&baseline.size===577);
let preserved=true,paths=true;for(const[id,b]of baseline){const c=current.get(id);if(!c){preserved=false;continue;}const bb={...b},cc={...c};delete bb.cache_path;delete cc.cache_path;if(!eq(bb,cc))preserved=false;if(c.cache_path!==b.cache_path.replace(BM.cache_prefix,M.cache_prefix))paths=false;}
q("577_inherited_address_identities_literal",preserved&&paths);
q("142_inherited_commit_records_literal",Object.keys(BM.original_api_commits).length===142&&Object.entries(BM.original_api_commits).every(([k,v])=>eq(M.original_api_commits[k],v))&&Object.keys(M.original_api_commits).length===160);
const addedCache=M.entries.filter(x=>!baseline.has(cacheKey(x)));q("exact50_added_cache_roles",addedCache.length===50&&addedCache.filter(x=>x.content_kind==="opaque_binary").length===3&&addedCache.filter(x=>x.content_kind==="utf8").length===47);
q("opaque_payload_read_boundary",M.scope.opaque_binary_entries===54&&M.entries.filter(x=>x.content_kind==="opaque_binary").every(x=>x.snapshot_author_payload_reads===0));
for(const entry of addedCache){const record=M.original_api_commits[entry.original_commit],chain=entry.original_path_chain,last=chain.at(-1);q("new_cache_address_"+cacheKey(entry),record?.tree.sha===entry.original_root_tree&&chain[0].parent_tree_sha===entry.original_root_tree&&chain.every((x,i)=>i===0||x.parent_tree_sha===chain[i-1].sha)&&last.sha===entry.expected.git_blob_sha1&&last.size===entry.expected.bytes&&entry.cache_path===M.cache_prefix+"/"+entry.original_commit+"/"+entry.original_path);}
const before=T.baseline_restorer,after=T.restore_received_upper_fourth_three_py;let forward=before;for(const f of [...RD.frames].sort((a,b)=>b.start-a.start)){q("restorer_frame_"+f.id,forward.slice(f.start,f.start+f.before.length)===f.before);forward=forward.slice(0,f.start)+f.after+forward.slice(f.start+f.before.length);}
q("exact42_frame_forward_restorer",RD.frames.length===42&&forward===after);
let shift=0,frames=RD.frames.map(f=>{const g={...f,newStart:f.start+shift};shift+=f.after.length-f.before.length;return g;}),inverse=after;
for(const f of frames.sort((a,b)=>b.newStart-a.newStart)){if(inverse.slice(f.newStart,f.newStart+f.after.length)!==f.after)throw Error("inverse restorer frame "+f.id);inverse=inverse.slice(0,f.newStart)+f.before+inverse.slice(f.newStart+f.after.length);}
q("exact42_frame_inverse_restorer",inverse===before);
const defs=s=>Object.fromEntries([...s.matchAll(/^def (\w+)\(/gm)].map((m,i,a)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length).trimEnd()])),bf=defs(before),af=defs(after),names=Object.keys(bf).filter(x=>x!=="restore");
q("all9_restorer_utilities_literal",names.length===9&&names.every(n=>bf[n]===af[n]));
q("restorer_original_and_process_boundary",!/^\s*(?:import\s+(?:subprocess|requests|urllib)|from\s+(?:subprocess|requests|urllib))\b|\b(?:subprocess|requests|urllib|os)\.\w+\s*\(/m.test(after)&&after.includes('base_result["accepted_proof_processes"] == base_result["native_processes"]')&&after.includes('"original_artifact_requests": 0'));
q("restorer_no_provider_substitution",after.includes('"No base129 row substitution"')&&after.includes('"Original/current direct dependency identity"')&&after.includes('"Whole immutable member identity"')&&after.includes('"Installed source/object readback"'));
return{checks,data_only:true,native_acceptance:false,control_approval:false,opaque_payload_reads:0};
}
module.exports={checkData};
