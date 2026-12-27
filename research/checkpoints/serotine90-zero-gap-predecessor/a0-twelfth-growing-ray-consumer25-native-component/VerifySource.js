function verifyA0Consumer25ComponentSource(input,U){
"use strict";
const checks=[];
function ck(name,ok,detail=null){const row={name,pass:!!ok};if(detail!==null)row.detail=detail;checks.push(row);if(!ok){const e=new Error("Source check "+checks.length+" failed: "+name);e.source_checks=checks;throw e;}}
function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function eq(a,b){return canon(a)===canon(b);}
function norm(r){if(!r||typeof r!=="object")throw Error("Missing identity");const git=r.git_blob||r.computed_git_blob;if(r.git_blob&&r.computed_git_blob&&r.git_blob!==r.computed_git_blob)throw Error("Conflicting identity aliases");return {bytes:r.bytes,sha256:r.sha256,computed_git_blob:git};}
function hash(b){return U.rawIdentity(U.utf8Encode(b));}
function imports(b){return [...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]);}
function queries(b){return [...b.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);}
function count(b,t){return b.split(t).length-1;}
function binderNames(header){const out=[];let depth=0,start=-1;for(let i=0;i<header.length;i++){const c=header[i];if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){depth--;if(depth===0){const group=header.slice(start,i);const p=group.indexOf(":");if(p<0)throw Error("Untyped explicit binder");out.push(...group.slice(0,p).trim().split(/\s+/));}}else if(c===":"&&depth===0)break;}return out;}
function balancedPythonText(src){const stack=[];let q=null,triple=false,comment=false;for(let i=0;i<src.length;i++){const c=src[i];if(comment){if(c==="\n")comment=false;continue;}if(q){if(c==="\\"){i++;continue;}if(triple){if(src.slice(i,i+3)===q.repeat(3)){q=null;triple=false;i+=2;}}else if(c===q)q=null;continue;}if(c==="#"){comment=true;continue;}if(c==="'"||c==='"'){q=c;triple=src.slice(i,i+3)===c.repeat(3);if(triple)i+=2;continue;}if("([{".includes(c))stack.push(c);if(")]}".includes(c)){if(stack.pop()!=="([{"[")]}".indexOf(c)])return false;}}return q===null&&stack.length===0;}
ck("complete source input schema",input.schema==="p196-a0-consumer25-complete-source-check-input-v1");
ck("source-only unbound input state",input.status==="SOURCE_ONLY_CURRENT_RUNTIME_TRANSPORT_AND_EXECUTION_UNBOUND");
const inv=input.inverse,pool=inv.pool,refs=inv.refs;
ck("complete inverse authenticated",eq(hash(JSON.stringify(inv,null,2)+"\n"),norm(input.inverse_record)));
ck("inverse new component qualification",inv.status==="SOURCE_ONLY_NEW_COMPONENT_NO_NATIVE_OR_ACTUAL_INVOCATION");
for(const [git,w] of Object.entries(pool)){const actual=hash(w.body);ck("whole pool Git "+git,actual.computed_git_blob===git);ck("whole pool identity "+git,eq(actual,norm(w.record)));ck("whole pool body retained "+git,typeof w.body==="string"&&Array.isArray(w.roles)&&w.roles.length>0);}
function body(ref){if(!pool[ref])throw Error("Missing whole source "+ref);return pool[ref].body;}
function json(ref){return JSON.parse(body(ref));}
function fixed(ref,git,label){ck(label,ref===git&&hash(body(ref)).computed_git_blob===git);}
let stages=0,positions=0;
for(const p of inv.pairs){let cur=body(p.before_ref);if(p.before_absent)ck(p.name+" new-file absence represented honestly",cur===""&&p.kind==="new_file_creation");for(const [i,s] of p.stages.entries()){stages++;ck(p.name+" stage "+i+" before",cur===body(s.before_ref));for(const sp of s.spans){positions++;ck(p.name+" "+sp.label+" exact offset",Number.isInteger(sp.position_code_units)&&sp.position_code_units>=0&&U.utf8Encode(cur.slice(0,sp.position_code_units)).length===sp.position_utf8_bytes);ck(p.name+" "+sp.label+" exact removed text",cur.slice(sp.position_code_units,sp.position_code_units+sp.old_text.length)===sp.old_text);cur=cur.slice(0,sp.position_code_units)+sp.new_text+cur.slice(sp.position_code_units+sp.old_text.length);}ck(p.name+" stage "+i+" after",cur===body(s.after_ref));}ck(p.name+" selected whole body",cur===body(p.after_ref));for(const s of [...p.stages].reverse()){for(const sp of [...s.spans].reverse()){ck(p.name+" inverse inserted bytes",cur.slice(sp.position_code_units,sp.position_code_units+sp.new_text.length)===sp.new_text);cur=cur.slice(0,sp.position_code_units)+sp.old_text+cur.slice(sp.position_code_units+sp.new_text.length);}ck(p.name+" inverse stage whole body",cur===body(s.before_ref));}ck(p.name+" original whole body restored",cur===body(p.before_ref));}
ck("seven exact inverse pairs",inv.pair_count===7&&inv.pairs.length===7);
ck("all23 inverse stages and positions",stages===23&&positions===23&&inv.stage_count===stages&&inv.position_count===positions);
const fixedSelection=input.immutable_selection;
for(const role of ["source","audit","plan","accepted38_manifest","accepted38_admission","accepted38_publication_index","adoption399"])fixed(refs[role],fixedSelection[role],"literal fixed "+role);
fixed(refs["engine-baseline"],fixedSelection.engine,"literal shared strict engine");
fixed(refs["exporter-baseline"],fixedSelection.exporter,"literal original raw exporter");
ck("utility authenticated and selected",refs.utility===input.utility_ref&&hash(body(refs.utility)).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
const C=body(refs.controller),S=json(refs.scope),B=json(refs.binding),I=json(input.source_interface_ref),A=json(input.api_ref),O=json(input.output_contract_ref),P=json(refs.plan),M=json(refs.accepted38_manifest),D=json(refs.accepted38_admission),Pub=json(refs.accepted38_publication_index),G=json(refs.adoption399),E=body(refs["engine-baseline"]),X=body(refs["exporter-baseline"]),Src=body(refs.source),Aud=body(refs.audit);
for(const [k,v] of Object.entries(input.operations))ck("source operation boundary "+k,v===0);
ck("authorship disclosure present",input.source_authorship.includes("zero_gap_review")&&input.source_authorship.includes("No independent source verdict"));
const runtime=new Map(input.runtime.map(r=>[r.path,r]));
ck("twelve unique runtime files",input.runtime.length===12&&runtime.size===12);
for(const r of input.runtime){ck("runtime full body "+r.path,pool[r.body_ref]!==undefined&&eq(norm(r.record),hash(body(r.body_ref))));ck("runtime bounded relative path "+r.path,!r.path.startsWith("/")&&!r.path.split("/").some(p=>p===".."||p==="."||p===""));}
for(const r of S.fixed_input_files)ck("fixed source path closure "+r.path,runtime.has(r.path)&&runtime.get(r.path).body_ref===norm(r).computed_git_blob);
for(const h of Object.values(S.helpers))ck("literal helper path closure "+h.path,runtime.has(h.path)&&runtime.get(h.path).body_ref===norm(h).computed_git_blob);
ck("controller path closure",runtime.get(S.paths.controller).body_ref===refs.controller);
ck("scope path closure",runtime.get(S.paths.scope).body_ref===refs.scope);
ck("inactive binding path closure",runtime.get(S.paths.binding).body_ref===refs.binding);
ck("selected scope pin inside controller",C.includes("SPEC = "+JSON.stringify({bytes:pool[refs.scope].record.bytes,sha256:pool[refs.scope].record.sha256,git_blob:refs.scope})+"\n"));
for(const [label,ref,key] of [["engine",refs["engine-baseline"],"ENGINE"],["exporter",refs["exporter-baseline"],"EXPORTER"]])ck("selected "+label+" pin inside controller",C.includes(key+" = "+JSON.stringify({bytes:pool[ref].record.bytes,sha256:pool[ref].record.sha256,git_blob:ref})+"\n"));
ck("scope exact source state",S.schema==="p196-a0-twelfth-growing-ray-consumer25-native-scope-v1"&&S.status==="INACTIVE_SOURCE_ONLY_ACCEPTED39_IDENTITIES_CURRENT_INPUT_UNBOUND");
ck("controller fixed scope entry matches source",C.includes('s["status"] == "'+S.status+'"'));
const expectedCounts={accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,accepted_sidecar_files:38,new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,final_context_objects:40,final_context_files:81,new_modules:1,new_endpoints:2,explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0};
ck("exact mathematical/native counts",eq(S.counts,expectedCounts));
ck("all published count joins",eq(I.counts,S.counts)&&eq(O.counts,S.counts));
ck("one selected target no infrastructure",S.targets.length===1&&S.infrastructure.length===0);
const T=S.targets[0],gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay";
ck("exact selected source and audit",norm(T.source).computed_git_blob===fixedSelection.source&&norm(T.audit).computed_git_blob===fixedSelection.audit);
ck("module and declaration namespace intentionally distinct",T.module==="P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion"&&T.namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion");
ck("literal namespace present",Src.includes("namespace "+T.namespace+"\n")&&Aud.includes("open "+T.namespace+"\n"));
ck("two complete types two imported callers",T.full_statements.length===2&&T.audit_examples===2&&T.supplemental_statements.length===0);
ck("full13 plus full12 only",eq(T.audit_example_arities,[13,12])&&T.primary_explicit_arguments===25&&T.supplemental_explicit_arguments===0);
for(const [n,st] of T.full_statements.entries()){ck("public header literal "+n,count(Src,st.public_header+" := by")===1);ck("full imported audit literal "+n,count(Aud,st.full_block)===1);ck("full explicit caller "+n,count(st.full_block,st.full_call)===1&&st.full_call==="exact "+st.endpoint.split(".").at(-1)+" "+st.argument_names.join(" "));ck("source binder names "+n,eq(binderNames(st.public_header),st.argument_names));ck("audit binder names "+n,eq(binderNames(st.full_header),st.argument_names));ck("explicit arity "+n,st.argument_names.length===[13,12][n]&&st.explicit_arguments===[13,12][n]);ck("fully qualified axiom endpoint "+n,st.endpoint===T.namespace+"."+st.endpoint.split(".").at(-1)&&T.endpoints[n]===st.endpoint);}
ck("source imports literal",eq(imports(Src),T.imports));
ck("full audit imports selected module",eq(imports(Aud),[T.module]));
ck("source short query tokens exact",eq(queries(Src),T.source_query_tokens));
ck("audit short query tokens exact",eq(queries(Aud),T.audit_query_tokens));
ck("source and audit observed names namespace-qualified",eq(T.source_axiom_endpoints,T.endpoints)&&eq(T.audit_axiom_endpoints,T.endpoints));
ck("observed endpoint names have no P196 namespace",T.endpoints.every(n=>!n.startsWith("P196.")));
for(const [label,b] of [["source",Src],["audit",Aud]])ck(label+" no placeholder or unsafe axiom",!/\bsorry\b|^\s*(?:axiom|unsafe)\b/m.test(b));
ck("new selected source is uncompiled",T.source_native_acceptance===null&&T.selected_source_native_attempts===0);
ck("approved standard axioms only",eq([...S.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"])&&eq([...P.allowed_axioms].sort(),[...S.allowed_axioms].sort()));
ck("old38 complete original metadata",M.source_count===38&&M.object_file_count===76&&M.records.length===38);
ck("old38 prior scoped admission literal",D.schema==="ROOT365_A0_LATE_ELEVENTH_TWELFTH_ACTUAL_ADMISSION"&&D.global_resolution===false);
const accepted={},sidecars={},modules=[];
for(const row of M.records){const base=row.module.replaceAll(".","/");modules.push(row.module);accepted[base+".lean"]=norm(row.source);ck("old38 two product identities "+row.module,row.objects.length===2);for(const obj of row.objects){const ext=obj.path.endsWith(".olean")?"olean":obj.path.endsWith(".ilean")?"ilean":null;ck("old38 known exact product "+row.module+"/"+ext,ext!==null);if(ext==="olean")accepted[base+".olean"]=norm(obj);else sidecars[base+".ilean"]=norm(obj);}ck("old38 source whole body held "+row.module,I.source_bodies[row.module]&&eq(hash(I.source_bodies[row.module].body),norm(row.source)));}
ck("old38 native pairs and sidecars separated",Object.keys(accepted).length===76&&Object.keys(sidecars).length===38);
ck("old38 publication data-only boundary",Pub.schema==="p196-exact38-data-recovery-publication-v1"&&Pub.selection.manifest===refs.accepted38_manifest&&Pub.selection.modules===38&&Pub.selection.files===114&&Pub.selection.records.length===114&&Pub.selection.matched_each_size_sha256_and_git_blob===true&&Pub.verification.native_calls===0&&Pub.verification.new_lean_acceptance===false);
const pubSeen=new Set();for(const r of Pub.selection.records){const path=r.module.replaceAll(".","/")+"."+r.extension;ck("publication duplicate-free "+path,!pubSeen.has(path));pubSeen.add(path);const expected=r.extension==="ilean"?sidecars[path]:accepted[path];ck("publication complete byte pin "+path,eq(expected,{bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.git_blob_identity}));}
ck("generic399 is genuinely admitted",G.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"&&G.accepted_modules.includes(gm));
for(const ext of ["lean","olean"]){const p=gm.replaceAll(".","/")+"."+ext;accepted[p]=norm(G.accepted_context[p]);ck("generic399 fixed "+ext,accepted[p].computed_git_blob===fixedSelection[ext==="lean"?"generic_source":"generic_object"]);}
function projected(map){return Object.fromEntries(Object.entries(map).map(([k,v])=>[k,norm(v)]));}
ck("exact39 source/object map",eq(projected(S.accepted_context),accepted)&&Object.keys(accepted).length===78);
ck("exact38 separate ilean map",eq(projected(S.accepted_sidecar_custody),sidecars));
ck("no generic ilean invented",!Object.keys(sidecars).some(p=>p.startsWith(gm.replaceAll(".","/"))));
ck("all39 pair identity rows",S.accepted_pairs.length===39&&I.accepted_pairs.length===39);
for(const p of S.accepted_pairs){const base=p.module.replaceAll(".","/");ck("pair source "+p.module,eq(norm(p.source),accepted[base+".lean"]));ck("pair object "+p.module,eq(norm(p.object),accepted[base+".olean"]));if(p.sidecar!==null)ck("pair separate sidecar "+p.module,eq(norm(p.sidecar),sidecars[base+".ilean"]));}
const direct=[...Object.keys(accepted).map(p=>"context/"+p),...Object.keys(sidecars).map(p=>"sidecars/"+p),"authority/host-input-validation.json"];
ck("exact117 direct inputs",S.direct_input_count===117&&S.direct_input_paths.length===117&&new Set(S.direct_input_paths).size===117&&eq([...direct].sort(),[...S.direct_input_paths].sort()));
ck("no sidecar native context entries",Object.keys(S.accepted_context).every(p=>p.endsWith(".lean")||p.endsWith(".olean")));
ck("whole source graph has40 nodes",Object.keys(I.source_bodies).length===40&&I.closure.rows.length===40&&I.closure.project_nodes===40);
const graph={};let edges=0,std=0;
for(const row of I.closure.rows){const w=I.source_bodies[row.module];ck("graph full original body "+row.module,w&&eq(hash(w.body),norm(w.record))&&eq(norm(w.record),norm(row.record)));const im=imports(w.body);ck("graph literal imports "+row.module,eq(im,row.imports));graph[row.module]=im;for(const dep of im){if(dep==="Std")std++;else{edges++;ck("project import supplied "+row.module+" -> "+dep,!!I.source_bodies[dep]);}}}
const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of graph[m])if(d!=="Std")visit(d);}visit(T.module);
ck("exact61 project edges and3 Std edges",edges===61&&std===3&&I.closure.project_edges===61&&I.closure.standard_edges===3);
ck("all40 nodes reachable from one consumer",seen.size===40&&I.closure.reachable_project_nodes===40);
ck("only39 existing pairs precede consumer",seen.has(T.module)&&!S.accepted_pairs.some(p=>p.module===T.module));
ck("original three-job plan preserved",P.jobs.length===3&&eq(P.jobs.map(j=>j.id),S.stage_order.map(j=>j.name))&&eq(S.stage_order.map(j=>j.kind),["compile","audit","replay"]));
ck("original native call counts preserved",P.source_calls===1&&P.audit_calls===1&&P.official_replays===1&&P.support_calls===0&&P.history_calls===0&&P.actual_calls===0);
ck("zero extra compiler observations",S.extra_native_processes===0&&S.compiler_version_processes===0&&S.support_calls===0&&S.history_calls===0);
ck("zero prior consumer attempts",eq(S.prior_native_costs,{attempts:0,active_seconds:0}));
const limitPairs=[["aggregate_active_seconds","aggregate_active_seconds",180],["active_stop_headroom_seconds","active_stop_headroom_seconds",0.2],["sampled_rss_bytes","sampled_rss_bytes",3*1024**3],["virtual_memory_bytes","address_space_bytes",8*1024**3],["cleanup_wall_seconds","cleanup_seconds_per_call",5],["sample_interval_seconds","sample_interval_seconds",0.05]];
for(const [now,old,value] of limitPairs)ck("original finite limit "+now,S.limits[now]===value&&P.limits[old]===value);
ck("conservative oneCPU/oneThread envelope",S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.overall_cpu_seconds===180&&S.limits.default_stack_unchanged===true);
ck("bounded streams output inputs custody sampler",S.limits.per_stream_bytes===16*1024**2&&S.limits.per_output_file_bytes===512*1024**2&&S.limits.small_input_bytes===8*1024**2&&S.limits.carrier_max_bytes===16*1024**3&&S.limits.process_scan_max_entries===65536);
ck("same original official checker commit",S.runtime.checker_commit===P.checker_source_commit&&S.runtime.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
for(const [i,key] of ["runtime","runtime_shared","checker"].entries())ck("exact original core "+key,eq(norm(S.runtime.required_original_core[i]),norm(P[key])));
ck("complete fixed R95 runtime manifest",S.runtime.regular_file_count===4672&&S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
ck("runtime qualification no broad compatibility inference",S.runtime.compatibility_qualification.includes("no broad cross-runtime compatibility")&&A.runtime_input.full_runtime_compatibility_not_inferred===true);
ck("runtime inventory tuple matches literal helper",E.includes("return records, raw, manifest_record")&&C.includes("self.runtime_records, runtime_raw, runtime_id = g.runtime_inventory(s, self.runtime, full=True)"));
ck("literal engine initialization contains no native process",!E.slice(E.indexOf("class StandaloneGate:"),E.indexOf("    def remaining(self):",E.indexOf("class StandaloneGate:"))).includes("subprocess."));
const requiredTokens=[
['exact binding key closure','set(binding) == set(BINDING_KEYS)'],
['active binding applicability','binding["state"] == "ROOT_BOUND_EXACT39_AND_RUNTIME_FOR_A0_CONSUMER25"'],
['fixed scope/controller hash','pin(binding["scope_record"]) == SPEC'],
['current controller whole hash','pin(g.file_record(Path(__file__), 2 * 1024 ** 2))'],
['Root source hash mandatory','("source_commit", "base_commit", "root_source_review", "current_host_source_review")'],
['current repository/source/run/attempt','os.environ.get("GITHUB_SHA") == binding["source_commit"]'],
['current run ID exact','os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])'],
['current workflow and job','("workflow_name", "GITHUB_WORKFLOW"), ("job_name", "GITHUB_JOB")'],
['direct exact117 set','exact_files(self.inputs) == set(s["direct_input_paths"])'],
['current validation exact keys','set(validation) == set(VALIDATION_KEYS)'],
['current validation exact execution','validation["current_execution"] == execution'],
['current validation source authority','validation["root_host_source_review"] == self.binding["current_host_source_review"]'],
['host accepted context map','project(validation["accepted_context_identity"]) == approved'],
['host separate sidecar map','project(validation["accepted_sidecar_identity"]) == sidecars'],
['current transport identity match','pin(validation["physical_transport_record"]) == pin(self.binding["physical_transport_record"])'],
['current protected custody list match','validation["protected_custody_files"] == self.binding["custody_files"]'],
['bounded custody list','len(binding["custody_files"]) <= 8'],
['canonical custody regular file','path = g.regular_path(g.root_directory(str(proposed.parent)), proposed.name)'],
['whole current custody rehash','g.require_identity(observed, pin(item["record"]), "whole externally authorized custody")'],
['only source/object installed','for path, expected in approved.items():'],
['sidecars copied outside context','copied = self.evidence / "accepted-sidecars" / g.safe_relative(path)'],
['initial39/78','len(self.parent_snapshot) == 78 and len(self.objects) == 39'],
['initial39/80','len(initial) == 80 and len(self.objects) == 39'],
['literal full headers and audit blocks','source_text.count(statement["public_header"] + " := by") == 1'],
['full imported caller block','audit_text.count(statement["full_block"]) == 1'],
['no accepted compile','require(module not in self.objects, "Refusing to compile any existing object")'],
['full audit only after compile','module in self.objects and len(self.stage_records) == 1'],
['official replay only after compile and audit','kind == "replay" and module in self.objects'],
['audit must precede replay','len(self.stage_records) == 2'],
['default official checker argv','command = [str(self.checker), "--verbose", module]'],
['exact two source axiom names','g.observed_axioms(stdout + b"\\n" + stderr, row["source_axiom_endpoints"]'],
['exact two audit axiom names','g.observed_axioms(stdout + b"\\n" + stderr, row["audit_axiom_endpoints"]'],
['same source/audit maps','observed["compile"] == observed["audit"]'],
['audit unchanged context','require(after == before, "Imported audit changed the strict source/object context")'],
['same object official replay','require(after == before, "Official replay changed its object or dependencies")'],
['source/object parent epochs immutable','all(final[path] == old for path, old in self.parent_snapshot.items())'],
['source/object parent object epochs immutable','all(self.objects[module] == old for module, old in self.parent_objects.items())'],
['all three stages complete','len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records)'],
['exact final40/81','self.attempted_native_calls == 3 and len(self.objects) == 40 and len(final) == 81'],
['three-stage loop','for number, declared in enumerate(self.scope["stage_order"], 1):'],
['strict active headroom','timeout = min(wall - self.limits["active_stop_headroom_seconds"], stage_limit)'],
['charge attempted call','self.attempted_native_calls += 1'],
['charge active failures','self.active_seconds += active_elapsed'],
['RSS process-group join','if int(fields[2]) == pgid:'],
['actual RSS pages field','pages = int(fields[21])'],
['bounded sampled RSS','if sampled > self.limits["sampled_rss_bytes"]:'],
['actual50ms sampling','time.sleep(min(self.limits["sample_interval_seconds"], left))'],
['unconditional group cleanup','# Cleanup is unconditional even if the process leader has already exited.'],
['exact cleanup5 bound','deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]'],
['exact cumulative active closure','require(self.active_seconds <= 180, "Aggregate active consumer budget exceeded")'],
['conservative CPU closure','self.measured_costs()["aggregate_measured_child_cpu_seconds"] <= 180'],
['failed process no acceptance','require(passed, "Native process failed; exact raw/partial streams are retained: " + name)'],
['failed stage context stays NULL','after, axioms, failure, aux_records = None, None, None, {}'],
['failed stage remains original','"context_before": before, "context_after": after'],
['no failed object admission','"partial_objects_are_not_acceptance": True'],
['prefix admission separate','"completed_prefix_requires_separate_root_and_peer_admission": True'],
['preserve available failure objects','"present_fresh_objects": present'],
['raw export only existing originals','summary = self.raw_exporter.collect_existing()'],
['exact raw24 complete closure','len(self.raw_exporter.completed) == 24']
];
for(const [label,token] of requiredTokens)ck("controller boundary "+label,C.includes(token));
ck("only one native spawn site",count(C,"subprocess.Popen(")===1);
ck("only one current stage process dispatch site",count(C,"self.process(name, command,")===1);
ck("no compiler observation method invoked",!C.includes("compiler_observation(")&&!C.includes('"--version"'));
ck("no provider or archive opening in component",!/\b(?:urlopen|requests\.|urllib\.|ZipFile\(|tarfile\.|git clone|curl )/.test(C));
ck("no Lean theorem source changed",hash(Src).computed_git_blob===fixedSelection.source&&hash(Aud).computed_git_blob===fixedSelection.audit);
ck("Python source delimiter structure only",balancedPythonText(C));
ck("owned process method derives from literal engine",E.includes(body(inv.pairs[0].before_ref))&&C.includes(body(inv.pairs[0].after_ref)));
ck("scope prior accepted operations zero guards",C.includes('binding["accepted_dependency_native_calls"] == 0')&&C.includes('validation["accepted_dependency_native_calls"] == 0'));
for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_source_review","current_host_source_review","input_root","runtime_root","host_input_validation_record","physical_transport_record","custody_files"])ck("inactive NULL "+key,B[key]===null);
ck("inactive template exact keys",eq(Object.keys(B).sort(),[...S.binding_keys].sort())&&S.binding_keys.length===22);
ck("inactive template never executable",B.state==="INACTIVE_SOURCE_ONLY_CURRENT_INPUT_AND_EXECUTION_UNBOUND"&&B.state!==A.active_binding_state);
ck("inactive selected controller/scope pins",eq(norm(B.controller_record),pool[refs.controller].record)&&eq(norm(B.scope_record),pool[refs.scope].record));
ck("inactive zero provider/dependency/prior",B.provider_requests_by_component===0&&B.accepted_dependency_native_calls===0&&B.current_native_prior_attempts===0);
for(const key of ["future_current_execution","future_physical_transport","future_runtime_authority","future_native_result","future_native_acceptance"])ck("scope future NULL "+key,S[key]===null);
ck("host current validation exact22 fields",S.host_input_validation.required_fields.length===22&&new Set(S.host_input_validation.required_fields).size===22);
ck("host runtime validation is byte-only",C.includes('"compiler_version_processes": 0, "tool_builds": 0')&&C.includes('"compatibility_inferred": False'));
const raw=[];for(const st of S.stage_order){for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+st.name+"/"+t);for(const p of ["stage-inputs","stage-results"])raw.push(p+"/"+st.name+".json");}raw.push(...S.output_contract.summary_members,...S.output_contract.auxiliary_receipt_members);
ck("exact raw24 bijection",raw.length===24&&new Set(raw).size===24&&eq([...raw].sort(),O.success_originals.map(x=>x.member).sort()));
ck("raw exactly18 stage plus6 component records",S.output_contract.summary_members.length===4&&S.output_contract.auxiliary_receipt_members.length===2);
ck("exporter unchanged and raw32KiB",S.exporter_limits.raw_export_chunk_bytes===32768&&S.exporter_limits.raw_export_max_files===24&&O.framing.exporter_record.computed_git_blob===refs["exporter-baseline"]);
for(const name of ["ORIGINAL18_NATIVE_RAW_BEGIN","ORIGINAL18_NATIVE_RAW_CHUNK","ORIGINAL18_NATIVE_RAW_COMPLETE","ORIGINAL18_NATIVE_RAW_MISSING"])ck("literal raw framing "+name,X.includes(name));
ck("raw exporter deduplicates already emitted members",X.includes("if member in self.completed:")&&X.includes("Previously exported raw file changed"));
ck("raw exporter never claims native acceptance",X.includes('"native_acceptance_claimed_by_exporter": False'));
ck("auxiliary receipts outside strict context",O.auxiliary_products.binary_products_in_raw_export===false&&O.auxiliary_products.diagnostic_partial_products_not_admitted===true);
for(const p of [S.auxiliary_products.compile_ilean,S.auxiliary_products.audit_olean,S.auxiliary_products.audit_ilean])ck("auxiliary path outside context "+p,p.startsWith("auxiliary-products/")&&!p.startsWith("context/"));
ck("API selected source and exact constructor",A.class_name==="A0TwelfthGrowingConsumer25"&&A.constructor==="(scope, scope_raw, binding, binding_raw)"&&eq(norm(A.selected.controller),pool[refs.controller].record)&&eq(norm(A.selected.scope),pool[refs.scope].record)&&eq(norm(A.selected.inactive),pool[refs.binding].record));
ck("API direct117 and native1/2/25/3",A.direct_input_count===117&&eq(A.native_scope,{modules:1,endpoints:2,arguments:25,full_arities:[13,12],stages:3,accepted_dependency_native_calls:0,compiler_version_calls:0}));
ck("API and scope stage/budget agreement",eq(A.stage_order,S.stage_order)&&eq(A.limits,S.limits));
ck("API output contract byte join",eq(norm(A.output_contract),pool[input.output_contract_ref].record));
for(const key of ["current_transport","current_execution","current_root_source_review","current_host_source_review","current_native_admission"])ck("API future NULL "+key,A[key]===null);
for(const key of ["current_execution","current_original_log","current_raw_records","current_object","current_final_admission"])ck("output future NULL "+key,O[key]===null);
ck("all output success conditions scoped",O.full_success.global_resolution===false&&O.full_success.new_credit.includes("only two current full13/full12 endpoints"));
ck("source creation error disclosed without native attempt",inv.construction.source_publication_print_error.status==="SOURCE_CREATE_AND_READBACK_SUCCEEDED_TRAILING_METADATA_PRINT_FAILED"&&inv.construction.source_publication_print_error.native_invocations===0);
ck("source creation history not proof reexecution",inv.construction.whole_new_file_creation_is_not_historical_file_mutation===true&&inv.construction.methods_are_source_derivations_not_executed_tests===true);
return {schema:"p196-a0-consumer25-source-check-result-v1",status:"PASS_SOURCE_ONLY_CURRENT_TRANSPORT_EXECUTION_AND_NATIVE_UNBOUND",selected:{controller:pool[refs.controller].record,scope:pool[refs.scope].record,inactive:pool[refs.binding].record,source:pool[refs.source].record,audit:pool[refs.audit].record},counts:expectedCounts,direct_inputs:117,success_native_originals:24,full_inverse:{pairs:inv.pair_count,stages,positions,pool_bodies:Object.keys(pool).length},qualification:"This source check authenticates complete source/history and concrete control interfaces. It does not execute Python, Lean, an actual verifier or a synthetic native fixture; no current transport/object/runtime compatibility or proof admission is inferred.",native_invocations:0,accepted_dependency_native_calls:0,provider_requests:0,python_invocations:0,actual_or_fixture_invocations:0,checks,check_count:checks.length};
}
