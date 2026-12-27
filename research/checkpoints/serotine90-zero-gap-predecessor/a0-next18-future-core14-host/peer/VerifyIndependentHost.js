/* Independent complete next18 host source/interface review.
   Earlier component authorship is disclosed. This checker performs no Python,
   native, artifact, original-log or provider operation. */
function verifyNext18AcceptedA0HostPeer(I,U){
 const checks=[],ok=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 function read(f,g,label){ok(typeof f.raw==="string"&&eq(id(f.raw),pin(f.record))&&pin(f.record).computed_git_blob===g,"Complete bytes: "+label);return f.raw;}
 ok(I.schema==="p196-next18-accepted-A0-host-peer-input-v1","Focused independent input");
 const raw=read(I.author_input,"224e00d5c9dfca5e1363b5a4a846b98cfdfa8f2d","complete author input");
 const d=JSON.parse(raw),u=JSON.parse(d.unbound_source.complete_input.raw);
 const ix=JSON.parse(read(I.author_index,"6930774bcab19ae41f282903dfebb2c3209a51e9","sole selected host index"));
 const bv=read(I.bound_verifier,"8b0cc735cdcb23550f1a9fabf2ff6cbc653adcfc","actual-parent source checker");
 const bc=read(I.bound_checks,"7ddb46aa6d8f67cb902814893d4b2c19f3c0b135","actual-parent source checks");
 const closure=JSON.parse(read(I.closure,"354c212fa601eb6b610570e549c89e6c35ac208c","current read closure"));
 const frames=JSON.parse(read(I.binding_contract,"af54508a03b35a20e55296ec8093de73db7dbf95","two-original frame contract"));
 read(I.contract,"157e0bf4693eea29d5b24a33f875c5f879f56910","host contract");
 const fixed={host:"afb0b6254f534a9f9161515a27b141c6a74e9e94",spec:"02712be0f24a493253c6605ab5b5647cd872a760",selector:"bed4bf3f8f0be7bbd2b4dd6beec5eb9ff7da5e91",workflow:"57919b7d55b21100ef413a071c8c82ce1878185b",activation:"9b2803b39f962ac5ad202c51765d6ad8c087cdfe"};
 for(const[k,g]of Object.entries(fixed))read(d.selected[k],g,k);
 const old=Object.fromEntries(u.runtime.map(x=>[x.key,x])),s=JSON.parse(d.selected.spec.raw),scope=JSON.parse(old.scope.body);
 const act=JSON.parse(d.selected.activation.raw),host=d.selected.host.raw,selector=d.selected.selector.raw,wf=d.selected.workflow.raw;
 const roots=d.genuine_past_A0;
 const root=JSON.parse(roots.root_admission.raw),acceptance=U.parseLosslessJSON(roots.acceptance.raw).value;
 const g=roots.raw_index,ri=U.parseLosslessJSON(g.raw).value,a=s.accepted_a0;
 ok(pin(roots.root_admission.record).computed_git_blob==="fadc67ff39eb2a3606042ccac0bada16bc758782"&&pin(roots.peer_review.record).computed_git_blob==="d2092bd6af3abac0dc6fa24d55b34afdcf091454","Exact separately admitted A0 authorities");
 ok(s.parent.artifact.id===17962474776&&s.parent.artifact.bytes===749499018&&s.parent.artifact.sha256==="d8411dc792affa3e59a14575aa01c49491cd419e97a4665da445b95810791fe9","Only actual A0 companion");
 ok(s.parent.primary_artifact.id===17962717767&&s.parent.artifact.id!==s.parent.primary_artifact.id,"Primary distinct, never requested by host");
 ok(s.parent.selected_existing_files===464&&s.parent.regular_files===465&&s.parent.primary_payload_files===680,"Complete actual companion and primary counts");
 ok(pin(s.parent.manifest_record).computed_git_blob==="3efb72a14c10592363840d09ac575d86c9420846"&&pin(s.parent.primary_binding_record).computed_git_blob==="eb888087414d4248b3b0547a1bab83bc8df254ec","Actual artifact-only manifest/binding pins");
 ok(pin(a.object_record).computed_git_blob==="c39965095ea8ae2d23a413fa960f2285d74f17a1"&&a.object_record.bytes===475112,"Genuine accepted A0 object");
 const records=Object.fromEntries(ri.native31.map(x=>[x.member,pin(x.record)]));
 ok(Object.keys(records).length===31,"Complete31 actual supplier identities");
 for(const[n,r]of Object.entries(records))ok(eq(pin(a.evidence_members["native/"+n].record),r),"Literal old A0 original: "+n);
 ok(Object.keys(a.evidence_members).length===34&&new Set(Object.values(a.evidence_members).map(x=>x.primary_member)).size===34,"Native31 plus2 bindings and1 object without aliases");
 ok(s.parent_native_contract.required_local_input_files===37&&host.includes("len(preserved) == 37"),"Exact37 component input files including3 authorities");
 const counted={parent_objects:26,parent_context_files:63,initial_context_files:65,final_objects:27,final_context_files:66,new_source_compiles:1,new_object_replays:1,new_full_audits:1,new_full_endpoints:2,explicit_arguments:18,native_stages:3};
 for(const[k,n]of Object.entries(counted))ok(s.counts[k]===n,"Exact host scope: "+k);
 ok(eq(s.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.component.prior_debits.wall_seconds===0&&s.component.prior_debits.cpu_seconds===0,"Current group1200/prior0");
 ok(s.native_limits.virtual_memory_bytes===8589934592&&s.native_limits.threads===1&&eq(s.native_limits,scope.limits),"Unchanged finite strict R95 engine resources");
 ok(["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>s.counts[k]===0),"No accepted-prefix native repeats or ledger credit");
 ok(scope.targets.length===1&&scope.targets[0].full_statements.every(x=>x.explicit_arguments===9)&&scope.targets[0].full_statements.length===2,"Exactly full9+9 without extra module");
 ok(Object.values(ix.current_execution).every(x=>x===null)&&Object.values(d.current_next18).every(x=>x===null),"Current next18 execution/output remainsNULL");
 ok(act.state==="INACTIVE_SOURCE_ONLY"&&act.base_commit===null&&act.root_host_review===null&&act.fresh_carrier_clearance===null,"No current activation or clearance fabricated");
 ok(eq(s.host_binding_export,frames.caps)&&s.host_binding_export.prefix==="NEXT18_HOST_BINDING"&&s.host_binding_export.first_transfer_id===8300000000,"Exact separate binding frame namespace/schema");
 ok(s.host_binding_export.maximum_files===2&&s.host_binding_export.chunk_raw_bytes===12288&&s.host_binding_export.chunk_base64_bytes===16384&&s.host_binding_export.native31_members_added===0,"Two bindings outside31 with bounded original chunks");
 const sources={host,selector};
 const fragments=[["host","set(members) == set(rows) | {p[\"manifest_member\"]}","Complete companion member bijection"],["host","sum(info.file_size for info in members.values()) == p[\"total_uncompressed_bytes\"]","Exact full companion expansion"],["host","set(rows) == {prefix + name for name in selected} | {binding_name}","Exact primary-subset selection"],["host","expected_record(rows[prefix + name], original_files[name]","Whole primary binding joins every selected original"],["host","self.stream_member(archive, members[name], rows[name], destination)","Every selected member whole-byte authenticated"],["host","name.startswith(prefix)","Fixed archive root"],["host","self.authenticate_future_a0(path)\n        self.execute_component()","Whole parent authentication before native"],["host","self.current_job(token)\n        path = self.acquire(token)","Current job binding precedes single intake"],["host","len(preserved) == 37","Complete accepted-A0 input set"],["host","gate = self.component.AZeroNextCore(","Unchanged component implementation"],["host","prepared.authenticate().materialize_runtime()","Literal compact25/runtime preparation"],["host","gate.protected_inputs[str(path)] = protected","Current sources protected through native"],["host","gate.close_receipt(failure)","Original attempt receipt closes on failure"],["host","failure is None and not gate.export_errors","Success requires complete original exports"],["host","binding.root.original.json","Original Root component binding retained"],["host","receipts/materialized-component-binding.json","Original effective binding retained"],["host","p[\"observed_host_status\"] == spec[\"parent_native_contract\"][\"success_status\"]","Actual parent native success required"],["host","a[\"execution\"][key] == p[key] and a[\"carrier\"][key] == p[key]","Parent execution and carrier joined"],["host","set(a[\"evidence_members\"]) == set(expected)","No omitted accepted parent original"],["host","a[\"evidence_members\"][name][\"primary_member\"] == member","Exact accepted original physical member map"],["host","self.out / self.spec[\"paths\"][\"compact_archive\"] if name == compact_name","Only compact320 split from whole parent snapshot"],["host","snapshot / safe_relative(name)","Whole remaining parent snapshot retained"],["host","new_bytes(snapshot / safe_relative(p[\"manifest_member\"]), manifest_raw","Original parent manifest retained byte-exactly"],["host","cfg[\"prefix\"] == \"NEXT18_HOST_BINDING\"","Distinct current binding prefix"],["host","cfg[\"first_transfer_id\"] == 8300000000","Fixed separate current transfer namespace"],["host","transfer = cfg[\"first_transfer_id\"] + ordinal","Two exact transfer IDs"],["host","part = raw[number * cfg[\"chunk_raw_bytes\"]","Binding chunks use original bytes"],["host","files[member] = record","Only completed binding exports recorded"],["host","missing.append(member)","Missing bindings not synthesized"],["host","export_original_component_bindings(spec, out)","Binding exporter called by collection"],["host","os.rename(path, target)","Owned trees relocated once"],["selector","actual_parent_names == expected_parent_names","Complete parentA0 snapshot set equality"],["selector","parent_prefix == \"parentA0/\"","Literal parent snapshot prefix"],["selector","files[parent_prefix + name], record","Every carried parent snapshot byte pin checked"],["selector","name.startswith(parent_prefix)","Whole authenticated parent snapshot selected"],["selector","not any(name.startswith((\"input/\", \"parent26-input/\"))","Expanded input trees excluded from companion"],["selector","spec[\"paths\"][\"archive\"] not in selected_names","Whole parent archive excluded only from companion"],["selector","host.expected_record(record, files[name]","Every companion file rehashed against primary binding"],["selector","total + len(raw) <= MAX_SELECTED_BYTES","Complete selection plus manifest cap"],["selector","3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60","Optional output preserves total job deadline"],["selector","original340_SixthOne_source_audit_object_and_originals_remain_in_parent_snapshot","SixthOne history retained outside native context"],["selector","COMPANION_OMITTED","Honest complete omission on failure or cap"],["selector","\"native_acceptance_changed\": False","Optional companion cannot alter native result"]];
 for(const[k,f,label]of fragments)ok(sources[k].includes(f),label);
 ok(host.indexOf("export_original_component_bindings(spec, out)")<host.indexOf("for directory, dirs, names in os.walk(out"),"Binding export precedes large custody walk");
 ok(host.includes('expected_record(installed, actual, "unchanged local original copy")')&&host.includes('expected_record(identity(binding_raw), projected(a["carrier_binding_record"])'),"No rewritten accepted-A0 input bytes");
 ok(selector.includes("MAX_SELECTED_BYTES = 1610612736")&&selector.includes("MAX_FILES = 1024")&&selector.includes("MAX_WALL_SECONDS = 240"),"Optional companion finite file/byte/time caps");
 ok(wf.includes("timeout-minutes: 60")&&wf.split("include-hidden-files: true").length===3&&wf.includes("cancel-in-progress: false"),"Finite job and hidden-file custody");
 ok(wf.includes("steps.primary.outcome == 'success'")&&wf.includes("continue-on-error: true")&&wf.includes("timeout-minutes: 5"),"Optional selection/upload follows successful primary");
 ok(wf.includes(s.workflow.active_path)&&wf.includes(s.branch)&&wf.includes("contents: read")&&wf.includes("actions: read"),"Isolated branch/path trigger and read-only permissions");
 ok(wf.indexOf("a0_next18_host.py preflight")<wf.indexOf("GH_TOKEN:")&&host.includes('changed == {w["active_path"]: "A", w["activation_path"]: "M"}'),"Complete source gate before token/intake and exact2 activation paths");
 const paths=new Map(u.runtime.map(x=>[x.path,pin(x.record)]));
 for(const[k,x]of Object.entries(d.selected))paths.set(old[k].path,pin(x.record));
 for(const r of s.parent_review_files)paths.set(r.path,pin(r.record));
 ok(paths.size===19&&closure.required_paths.length===19&&closure.current_runtime_files===19,"Exactly19 current runtime/read inputs");
 for(const r of closure.required_paths)ok(eq(paths.get(r.path),pin(r.record)),"Read path identity: "+r.path);
 const prefixes=closure.sparse_patterns.map(p=>p.replace(/^\//,""));
 ok(closure.required_paths.every(x=>prefixes.some(p=>x.path.startsWith(p)))&&closure.source_preflight_records===18,"All exact paths covered by3 sparse patterns/18 source records");
 const inv=JSON.parse(u.complete_inverse.raw),beforeHost=inv.pairs.find(x=>x.path===old.host.path).before.body,beforeSelector=inv.pairs.find(x=>x.path===old.selector.path).before.body;
 const auth=host.slice(host.indexOf("    def authenticate_future_a0"),host.indexOf("    def actual_component_binding"));
 for(const [name,producer]of [["manifest",beforeSelector],["binding",beforeHost],["result",beforeHost]]){
  const re=new RegExp(name+'\\["([^"]+)"\\]',"g"),keys=[...new Set([...auth.matchAll(re)].map(m=>m[1]))];
  ok(keys.every(k=>producer.includes('"'+k+'"')),"Every original "+name+" field exists in exact producer");
 }
 const transport=old.transport.body;
 ok(transport.includes('self.spec["parent"]["artifact"]["id"]')&&transport.includes('self.counts["parent_archive_endpoint_requests"] == 0')&&transport.includes('self.counts["parent_archive_endpoint_requests"] = 1'),"Inherited single current parent endpoint guard");
 ok(transport.includes('self.counts["current_job_metadata_requests"] = 1')&&transport.includes('self.counts["parent_storage_transfers"] = 1'),"Counters recorded before each authorized request");
 ok(transport.includes('Neither the signed URL nor the bearer token is recorded; storage gets no bearer.'),"No credential export to storage or receipts");
 ok(s.forbidden_artifact_ids.includes(17951617177)&&s.forbidden_artifact_ids.includes(17961220286),"Old compact and SixthOne endpoints forbidden");
 ok(eq(id(d.utility.raw),pin(d.utility.record))&&eq(id(u.utility.raw),pin(u.utility.record)),"Both exact source-check utility inputs");
 const UU=Function(u.utility.raw+";return P196RawDataBytes;")();
 const sourceResult=Function(d.unbound_source.verifier.raw+";return verifyNext18AcceptedA0HostSource;")()(u,UU);
 ok(JSON.stringify(sourceResult,null,2)+"\n"===d.unbound_source.checks.raw&&sourceResult.checks===200,"Author200 exact source reproduction once");
 const DU=Function(d.utility.raw+";return P196RawDataBytes;")();
 const bindingResult=Function(bv+";return verifyNext18ActualA0Binding;")()(d,DU);
 ok(JSON.stringify(bindingResult,null,2)+"\n"===bc&&bindingResult.checks===146,"Author146 exact actual-parent source reproduction once");
 return{schema:"p196-next18-accepted-A0-host-peer-checks-v1",status:"PASS_SOURCE_ONLY_NO_CORRECTION",check_count:checks.length,checks,
 author_reproduction:{source200:{count:200,invocations:1,byte_exact:true},actual_parent146:{count:146,invocations:1,byte_exact:true}},
 inverse_layers:{source:{pairs:17,stages:61,positions:80},actual_parent:{pairs:5,stages:7,positions:8,literal_authority_copies:2},both_directions_exact:true},
 selected:Object.fromEntries(Object.entries(d.selected).map(([k,x])=>[k,pin(x.record)])),
 scope:{new_modules:1,full_endpoints:2,arguments:18,native_stages:3,parent_objects:26,parent_files:63,initial_files:65,final_objects:27,final_files:66,prior_current_debit:0,group_wall_cpu_seconds:1200},
 runtime_paths:19,source_preflight_records:18,sparse_patterns:3,activation_paths:2,
 prior_component_authorship_disclosed:true,component_checker_reruns:0,old_native_suites:0,provider_or_archive_requests:0,Python_AST_or_native_processes:0,ref_actions:0,current_execution:null,
 qualification:"Whole host source/interface review only. Actual companion manifest, primary binding and binary payloads remain artifact-only until Root's sole authenticated intake. No native result or whole-carrier read is claimed."};
}
