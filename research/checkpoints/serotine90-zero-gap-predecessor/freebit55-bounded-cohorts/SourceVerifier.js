function verifyFreebit55FixedCohortSource(input,U) {
"use strict";
const passed=[], need=(v,n)=>{if(!v)throw Error(n);passed.push(n);};
const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
const equal=(a,b,n)=>need(canonical(a)===canonical(b),n);
const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const pin=r=>({bytes:r.bytes??r.size,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
const seen=new Map();
function whole(f,n){need(f&&typeof f.body==="string"&&f.record,n+" full body");const k=f.record.computed_git_blob??f.record.git_blob;if(seen.has(k)){need(seen.get(k)===f.body,n+" same pinned bytes");}else{U.assertIdentity(id(f.body),f.record,n);seen.set(k,f.body);need(true,n+" whole identity");}return f.body;}
function parsed(f,n){return JSON.parse(whole(f,n));}
function method(s,name){const mark="    def "+name+"(";const a=s.indexOf(mark);need(a>=0,"method present "+name);let b=s.indexOf("\n    def ",a+mark.length);if(b<0)b=s.indexOf("\n\ndef main(",a+mark.length);return s.slice(a,b<0?undefined:b);}
function contains(s,t,n){need(s.includes(t),n);}
function order(s,seq,n){let at=-1;for(const t of seq){at=s.indexOf(t,at+1);need(at>=0,n+": "+t);}}
need(input.schema==="p196-freebit55-fixed-cohorts-complete-source-input-v1","input schema");
need(input.runtime_executed===false&&input.actual_verifier_executed===false&&input.synthetic_observed_fixture_created===false,"source-only invocation boundary");
for(const k of ["provider_requests","archive_requests","log_requests","ref_changes"])need(input[k]===0,k+" zero");
for(const k of ["future_current_execution","future_current_carrier","future_full34_authority","future_full93_authority"])need(input[k]===null,k+" unbound");
const inverse=parsed(input.inverse,"complete inverse");
const contract=parsed(input.input_contract,"input contract"),out=parsed(input.output_contract,"output contract");
const manifest=parsed(input.prior.manifest,"Root711 selected manifest"),closure=parsed(input.prior.closure,"Root711 closure"),transfer=parsed(input.prior.transfer,"Root711 transfer plan");
const oldScope=parsed(input.prior.old_r95_scope,"literal inherited resource scope");
const oldAuditInverse=parsed(input.prior.selected_audit_inverse,"prior two-open audit inverse");
const root711=parsed(input.prior.root711_index,"Root711 index");
for(const k of ["author643_reexecuted","peer83_reexecuted","root711_reexecuted"])need(input.prior[k]===false,k+" false");
const constructor=whole(input.source_constructor,"source constructor");
need(typeof Function(constructor+";return buildFreebit55FixedCohorts;")()==="function","constructor JavaScript syntax only");
need(input.source_constructor.prior_logical_input==="c9af848c7ea24769ccecaab2fc521902708c92fa","constructor uses saved complete predecessor");
need(input.prior.source_packet==="0eff94719ea1b4fd85bdd51f3268e5d298aca0f1","fixed old source packet");
equal(inverse.counts,{pairs:33,created_files:10,unchanged_files:23,stages:10,positions:10},"inverse counts");
need(inverse.proof_source_edits===0&&inverse.current_native_runs===0,"inverse has no proof/native edit");
const pool=inverse.body_pool;
for(const [key,f]of Object.entries(pool)){whole(f,"pool "+key);need((f.record.computed_git_blob??f.record.git_blob)===key,"pool key "+key);}
need(Object.keys(pool).length===34,"complete33 plus empty body pool");
const selected=new Map(input.selected_files.map(x=>[x.path,x]));
need(selected.size===33&&selected.size===input.selected_files.length,"selected33 unique");
const files={};
for(const row of input.selected_files){const f=pool[row.body_pool_key];need(f!==undefined,"selected full body "+row.path);equal(pin(row.record),pin(f.record),"selected record "+row.path);files[row.path]=f.body;}
need(inverse.pairs.length===33&&inverse.stages.length===10,"complete pair/stage arrays");
for(const pair of inverse.pairs){
 const before=pool[pair.before_body_key],after=pool[pair.after_body_key];
 need(before&&after,"both inverse bodies "+pair.path);
 equal(pin(before.record),pin(pair.before),"inverse before pin "+pair.path);
 equal(pin(after.record),pin(pair.after),"inverse after pin "+pair.path);
 need(files[pair.path]===after.body,"selected inverse output "+pair.path);
 const stages=inverse.stages.filter(s=>s.path===pair.path);
 let forward=before.body;
 for(const s of stages){const del=pool[s.delete_body_key].body,add=pool[s.insert_body_key].body;need(s.position===0&&s.before_length===del.length&&s.insert_utf16_length===add.length,"creation exact position "+pair.path);need(forward.slice(s.position,s.position+del.length)===del,"forward selected old span "+pair.path);forward=forward.slice(0,s.position)+add+forward.slice(s.position+del.length);}
 need(forward===after.body,"full forward "+pair.path);
 let backward=after.body;for(const s of [...stages].reverse()){const del=pool[s.delete_body_key].body,add=pool[s.insert_body_key].body;need(backward.slice(s.position,s.position+add.length)===add,"inverse selected new span "+pair.path);backward=backward.slice(0,s.position)+del+backward.slice(s.position+add.length);}
 need(backward===before.body,"full inverse "+pair.path);
 if(pair.kind==="unchanged supplied source, audit, helper or authority"){need(stages.length===0&&before.body===after.body,"literal unchanged "+pair.path);}else{need(stages.length===1&&before.body==="","new file complete creation "+pair.path);}
}
const common=files["cohort_runtime.py"],engine=files["helpers/standalone_gate.py"],exporter=files["helpers/export_stage_bytes.py"];
need(id(engine).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","literal engine");
need(id(exporter).computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","literal exporter");
need(id(files["authority/Root711Review.original.json"]).computed_git_blob==="e35b67e4a5a0f11be150a213b04ade7a277074b5","literal Root711 source authority");
need(id(files["authority/actual362-root-admission.original.json"]).computed_git_blob==="ba64e5dc0c7196fb483fede1bbab1b03849e79e3","literal admitted362 authority");
const base=JSON.parse(files["authority/actual362-root-admission.original.json"]);
const baseMap=Object.fromEntries(Object.entries(base.accepted_context_records).map(([p,r])=>[p,pin(r)]));
equal(base.accepted_context,{objects:34,files:89},"genuine base34/89");
need(Object.keys(baseMap).length===89&&Object.keys(baseMap).filter(x=>x.endsWith(".olean")).length===34,"whole89 context records");
need(base.canonical_ledger_written===false&&base.canonical_replay_key===null,"base no synthetic ledger");
need(closure.nodes===41&&closure.project_edges===58,"existing closure41/58");
equal(closure.status_partition,{admitted362_exact:29,admitted362_selected_source_overlay:5,already_accepted_external_transfer_pending:2,upstream_native_pending:2,fixed55_native_pending:3},"exact admitted/pending partition");
const expected={
 suppliers:{modules:2,endpoints:4,arguments:35,stages:4,initial_objects:36,initial_files:97,final_objects:36,final_files:97,source_compiles:0,new_mathematical_credit:0,prior:[]},
 upstream31:{modules:2,endpoints:2,arguments:31,stages:6,initial_objects:36,initial_files:101,final_objects:38,final_files:103,source_compiles:2,new_mathematical_credit:2,prior:["suppliers"]},
 fixed55:{modules:3,endpoints:3,arguments:55,stages:9,initial_objects:38,initial_files:109,final_objects:41,final_files:112,source_compiles:3,new_mathematical_credit:3,prior:["suppliers","upstream31"]}};
const scopes={},rows=[],expectedSourcePins=["50864499c100ec0ca70d3ef40dcf54af139a8561","2670034f511240240802106ffd2a3dec26328f1d","8ade6612d268b071ba56e820982ca01d456c94ab","5517c6799bca8037f4b5fa1befd76761198a623a","326d61591477623776a28961356b11a95c041c88","06e14a58accf6654e54a5b02b28f4517b761e0b5","c3f1614498d3c8e4d15bf6011cdbdb8edd1fc8e1"];
const expectedAuditPins=["1e82405c5ee161d0047a2190393bd74a3ccd95f2","75f101bd3202742d00af583ed90e42ef84001c78","e2ba8a0a172536cc4162f76c21d0c87edfb57d29","b99e28939647ab0bc14f7327bd3d4b2d0995c9f0","db60508453b3c2e3836f4c1f59cb5b93ec85cc15","61b4ccfef94de380cac44128908ce821f45bf177","443f08c1e4ced18bd2dd7fa05768bfdf12b4c937"];
const futureFields=["source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","input_custody_record","future_full34_authority","future_full93_authority"];
for(const name of Object.keys(expected)){
 const scope=scopes[name]=JSON.parse(files[name+".scope.json"]),binding=JSON.parse(files[name+".binding.inactive.json"]),wrapper=files[name+".py"];
 equal(scope.counts,expected[name],name+" fixed cohort counts");equal(contract.cohorts[name].counts,expected[name],name+" input counts");equal(out.cohorts[name].counts,expected[name],name+" output counts");
 need(scope.cohort===name&&binding.cohort===name,"fixed mode "+name);
 equal(scope.base_context,baseMap,name+" exact base bytes");equal(scope.base_authority.execution,base.execution,name+" base execution");
 equal(scope.runtime,transfer.target_runtime,name+" exact R95 runtime");equal(scope.target_foundation,transfer.target_foundation,name+" exact Foundation target");
 need(scope.runtime.regular_file_count===4672&&scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9",name+" pinned4672 inventory");
 equal(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},name+" finite group1200");
 equal(scope.native_prior_debits,{wall_seconds:0,cpu_seconds:0},name+" no prior native attempt");
 equal(scope.limits,{...oldScope.limits,carrier_max_bytes:16*1024**3},name+" literal inherited limits plus bounded carrier");
 equal(scope.exporter_limits,{...oldScope.exporter_limits,raw_export_max_files:128},name+" exact exporter file extension");
 equal(scope.allowed_axioms,["propext","Classical.choice","Quot.sound"],name+" allowed axioms");
 need(scope.infrastructure.length===0&&scope.automatic_supplier_rebuild===false&&scope.provider_requests_by_component===0&&scope.canonical_ledger_written===false,name+" no supplier rebuild/provider/ledger");
 for(const k of ["future_full34_authority","future_full93_authority","future_current_execution","future_carrier_authority"])need(scope[k]===null,name+" "+k+" null");
 need(binding.state==="INACTIVE_NO_CURRENT_EXECUTION_OR_CARRIER",name+" inactive state");
 for(const k of futureFields)need(binding[k]===null,name+" future binding "+k);
 equal(binding.prior_cohorts,Object.fromEntries(expected[name].prior.map(k=>[k,null])),name+" prior admissions unbound");
 equal(pin(binding.controller_record),pin(id(wrapper)),name+" exact entry pin");equal(pin(binding.scope_record),pin(id(files[name+".scope.json"])),name+" exact scope pin");
 need(binding.accepted_dependency_native_runs===0&&binding.provider_requests_by_component===0,name+" no protected R95 reruns");
 contains(wrapper,'EXPECTED = '+JSON.stringify(pin(id(common))),name+" wrapper common whole pin");
 contains(wrapper,'module.main('+JSON.stringify(name)+','+JSON.stringify(name+".scope.json")+','+JSON.stringify(pin(id(files[name+".scope.json"])))+','+JSON.stringify(name+".py")+')',name+" fixed call");
 for(const helper of scope.helpers){need(files[helper.path]!==undefined,name+" helper closed "+helper.path);equal(pin(helper.record),pin(id(files[helper.path])),name+" helper bytes "+helper.path);}
 need(scope.targets.length===expected[name].modules&&scope.targets.reduce((a,r)=>a+r.endpoints.length,0)===expected[name].endpoints,name+" complete endpoint rows");
 need(scope.targets.flatMap(r=>r.full_statements).reduce((a,s)=>a+s.explicit_arguments,0)===expected[name].arguments,name+" full argument count");
 equal(Object.keys(scope.prior_cohorts).sort(),[...expected[name].prior].sort(),name+" exact prior cohorts");
 const rp=new Set(["cohort_runtime.py","helpers/standalone_gate.py","helpers/export_stage_bytes.py",name+".py",name+".scope.json"]);
 for(const r of [...scope.targets,...Object.values(scope.prior_cohorts).flatMap(p=>p.targets)]){rp.add(r.source.path);rp.add(r.audit.path);}
 if(name==="suppliers")for(const r of Object.values(scope.supplier_records)){rp.add(r.capsule_path);rp.add(r.authority_path);}
 equal(contract.cohorts[name].repository_read_closure.map(x=>x.path),[...rp].sort(),name+" runtime repository path closure");
 for(const r of contract.cohorts[name].repository_read_closure)equal(pin(r.record),pin(id(files[r.path])),name+" closure pin "+r.path);
 const members=[];for(const phase of ["before-native","after-native"]){members.push("compiler-"+phase+".json");for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/compiler-"+phase+"/"+leaf);}
 let n=0;for(const row of scope.targets)for(const kind of name==="suppliers"?["replay","audit"]:["compile","replay","audit"]){const key=String(++n).padStart(2,"0")+"-"+kind;for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+key+"/"+leaf);members.push("stage-inputs/"+key+".json","stage-results/"+key+".json");}
 members.push("freebit-parent-validation.json","freebit-cohort-acceptance.json","attempt-result.json");
 equal(out.cohorts[name].success_native_raw_members,members,name+" literal raw original set");
 need(new Set(members).size===members.length&&members.length==={suppliers:37,upstream31:49,fixed55:67}[name],name+" exact unique raw count");
 need(out.cohorts[name].stages.length===expected[name].stages,name+" output serial stage count");
 need(out.cohorts[name].actual_chunk_counts===null&&out.cohorts[name].actual_empty_counts===null&&out.cohorts[name].actual_object_sizes===null,name+" no invented raw counts");
 rows.push(...scope.targets);
}
need(rows.length===7,"exact seven selected source obligations");
for(let i=0;i<rows.length;i++){
 const row=rows[i],source=files[row.source.path],audit=files[row.audit.path];
 need(id(source).computed_git_blob===expectedSourcePins[i],"literal original source "+i);
 need(id(audit).computed_git_blob===expectedAuditPins[i],"literal selected audit "+i);
 equal(pin(row),pin(id(source)),"engine source_pin shape "+i);equal(pin(row.source),pin(id(source)),"source record "+i);equal(pin(row.audit),pin(id(audit)),"audit record "+i);
 const found=closure.rows.find(x=>x.module===row.module);need(found!==undefined,"existing closure module "+i);equal(pin(found.effective),pin(row.source),"closure selected source "+i);
 equal(row.imports,[...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),"whole source imports "+i);
 equal(row.endpoints,[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),"qualified imported observations "+i);
 equal(row.source_axiom_endpoints,row.endpoints,"compile observation subset "+i);
 equal([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),row.endpoints.map(x=>x.slice(row.module.length+1)),"literal scoped source prints "+i);
 need(row.context_source===row.module.replaceAll(".","/")+".lean"&&row.context_object===row.module.replaceAll(".","/")+".olean","module output paths "+i);
 const sourceNamespaces=[...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]);need(sourceNamespaces.join(".")===row.module,"namespace-qualified endpoint output "+i);
 for(const statement of row.full_statements){
  need(source.split(statement.public_header+" := by").length===2,"whole public header "+statement.endpoint);
  need(audit.split(statement.full_header+statement.header_delimiter).length===2&&audit.split(statement.full_call).length===2,"whole imported caller "+statement.endpoint);
  const toks=statement.full_call.trim().split(/\s+/),offset=toks[0]==="exact"?1:0;
  need(toks[offset].endsWith(statement.endpoint.split(".").pop()),"endpoint caller "+statement.endpoint);
  equal(toks.slice(offset+1),statement.argument_names,"literal binder order "+statement.endpoint);
  need(statement.argument_names.length===statement.explicit_arguments,"full binder arity "+statement.endpoint);
 }
}
need(rows[4].full_statements[0].header_delimiter===" :=","term-style full18 audit preserved");
need(rows[6].audit.git_blob==="443f08c1e4ced18bd2dd7fa05768bfdf12b4c937","previous two-open correction selected");
need(inverse.prior_corrected_audit_history==="dc6e626109a0f15b90977f40036b78d5d68e5e02","prior namespace inverse retained");
const have=new Set(Object.keys(baseMap).filter(x=>x.endsWith(".olean")).map(x=>x.slice(0,-6).replaceAll("/",".")));
for(const row of rows){for(const imp of row.imports)need(have.has(imp),"topological admitted or preceding import "+row.module+" <- "+imp);have.add(row.module);}
need(have.size===41,"fixed full closure installed object count41");
const suppliers=scopes.suppliers.supplier_records;
for(const row of scopes.suppliers.targets){
 const spec=suppliers[row.module],cap=JSON.parse(files[spec.capsule_path]),authority=JSON.parse(files[spec.authority_path]);
 equal(pin(spec.capsule_record),pin(id(files[spec.capsule_path])),"capsule full identity "+spec.name);
 equal(pin(spec.authority_record),pin(id(files[spec.authority_path])),"prior authority full identity "+spec.name);
 need(authority.status===spec.authority_status,"prior status "+spec.name);
 const members=spec.name==="historical239"?Object.entries(cap.files).map(([path,v])=>({path,raw:v.base64,record:v.record})):cap.files.map(v=>({path:v.path,raw:v.content,record:v.identity,encoding:v.encoding}));
 need(members.length===(spec.name==="historical239"?10:14)&&new Set(members.map(x=>x.path)).size===members.length,"entire capsule set "+spec.name);
 equal(members.map(x=>x.path).sort(),Object.keys(spec.capsule_members).sort(),"complete bound capsule membership "+spec.name);
 for(const member of members){const actual=U.rawIdentity(U.decodeCanonicalBase64(member.raw));equal(pin(actual),pin(spec.capsule_members[member.path]),"full decoded original "+spec.name+" "+member.path);need(actual.bytes===member.record.bytes&&actual.sha256===member.record.sha256,"literal old record "+member.path);const git=member.record.git_blob??member.record.computed_git_blob;if(git)need(actual.computed_git_blob===git,"optional old Git "+member.path);}
 equal(pin(spec.object),pin(spec.capsule_members[spec.object_member]),"complete original olean "+spec.name);
 equal(pin(spec.ilean),pin(spec.capsule_members[spec.ilean_member]),"complete original ilean "+spec.name);
 need(spec.source_compile===false&&spec.automatic_rebuild===false&&spec.current_transfer_acceptance===null,"no inferred transfer/recompile "+spec.name);
 if(spec.name==="historical239"){need(cap.accepted_key==="ad477591c45d3bb3e094606c42869bc642cac3eaa9895ada865d65e0f0483d61","genuine239 historical key retained");need(spec.foundation_object_equal===true,"239 same Foundation byte projection");equal(pin(spec.capsule_members[spec.source_member]),pin(row.source),"whole239 source copy");}
 else {equal(pin(authority.source_identity),pin(row.source),"N1 prior source");equal(pin(authority.audit_identity),pin(row.audit),"N1 prior full17");need(spec.foundation_object_equal===false&&spec.historical_foundation.bytes===13564176&&scopes.suppliers.target_foundation.object.bytes===13922984,"N1 distinct Foundation objects");need(spec.historical_foundation.sha256!==scopes.suppliers.target_foundation.object.sha256,"N1 hash mismatch not hidden");need(cap.run_id===spec.prior_run&&cap.stage_id==="01-compile","N1 original compile capsule provenance");}
}
const init=method(common,"__init__"),remaining=method(common,"remaining"),prepareBase=method(common,"prepare_base"),prior=method(common,"restore_prior"),supplier=method(common,"restore_supplier_payloads"),prepare=method(common,"prepare"),trans=method(common,"transfer_stage"),run=method(common,"run"),close=method(common,"close_receipt");
contains(init,"super().__init__(scope,scope_raw,binding,binding_raw)","literal engine initialization");
contains(remaining,"super().remaining()","inherited aggregate measurement");
contains(remaining,'self.scope["native_group_caps"]["wall_seconds"]',"finite wall group");
contains(remaining,'self.scope["native_group_caps"]["cpu_seconds"]',"finite CPU group");
need(!remaining.includes("self.started =")&&!remaining.includes("self.cpu_start ="),"no per-stage budget reset");
order(prepareBase,['custody = self.retained_json','base = self.retained_json','exact_files(base_root)','self.install_context_record','self.carrier_record =','g.runtime_inventory'],"prepare actual custody before native");
contains(prepareBase,'byte_map(base["accepted_context_records"]) == s["base_context"]',"complete base acceptance correspondence");
contains(prepareBase,'g.require_identity(self.carrier_record,self.binding["current_carrier_record"]',"whole carrier measured");
contains(prepareBase,'g.runtime_inventory(s,self.runtime)',"strict full runtime inventory");
contains(prior,'execution(receipt) == execution(bound)',"prior actual execution join");
contains(prior,'byte_map(previous) == byte_map(receipt["restored_parent_context"])',"prior across-epoch byte projection");
contains(prior,'byte_map(receipt["final_context_records"]) == expected_final',"prior full context extension");
contains(prior,'and byte_map(self.context_snapshot()) == expected_final',"restored current complete context join");
need(!/\bself\.(process|stage|compiler_observation|transfer_stage)\(/.test(prior),"prior accepted dependency restore no native");
contains(supplier,'set(members) == set(supplied["capsule_members"])',"whole capsule inventory check");
contains(supplier,'base64.b64encode(raw).decode("ascii") == encoded',"canonical original base64");
contains(supplier,'g.require_identity(actual,old_record',"preserve optional-Git old member checks");
contains(supplier,'"historical_ledger_installed_as_current":False',"no historical ledger substitution");
contains(supplier,'"automatic_rebuild":False',"supplier incompatibility no rebuild");
need(!/\bself\.(process|stage|compiler_observation|transfer_stage)\(/.test(supplier),"supplier byte restoration no native");
order(prepare,["self.prepare_base()","self.restore_prior(name)","self.parent_snapshot =","self.restore_supplier_payloads()","self.initial_snapshot =","self.protected_unchanged(full=True)","self.remaining()"],"pre-native restoration order");
contains(prepare,'row["module"] not in self.objects',"refuse accepted source compilation");
contains(prepare,'parent.is_dir() and not parent.is_symlink()',"safe object output parent before compile");
contains(trans,'kind in ("replay","audit")',"transfer two allowed kinds");
need(!trans.includes('kind == "compile"')&&!trans.includes('"-o"'),"transfer cannot compile source");
contains(trans,'[str(self.checker),"-v",module]',"official same-object transfer replay");
contains(trans,'[str(self.lean),*g.FLAGS,"--root="+str(self.context),row["context_audit"]]',"strict full imported transfer audit");
contains(trans,'self.direct_dependencies(row)',"actual direct import identities");
contains(trans,'after == before',"transfer complete same-epoch immutability");
contains(trans,'g.observed_axioms(stdout+b"\\n"+stderr,row["endpoints"],self.scope["allowed_axioms"])',"transfer complete qualified axiom set");
contains(trans,'"mathematical_endpoint_credit":0,"source_compilations":0',"zero new transfer credit");
order(trans,["self.process(name,command,cap)","after = self.context_snapshot()","after == before","self.protected_unchanged()"],"transfer native integrity order");
contains(run,'("replay","audit") if self.mode_name == "suppliers" else ("compile","replay","audit")',"fixed stage branches");
contains(run,'self.stage(number,kind,row,"NEW_SOURCE")',"new-source exact inherited stage runner");
contains(run,'observations["compile"] == observations["audit"]',"new public source/full audit axiom equality");
order(run,['self.prepare()','self.observed_compiler("before-native")','for row in self.scope["targets"]','self.observed_compiler("after-native")','self.protected_unchanged(full=True)','self.remaining()','self.status = STATUS[self.mode_name]'],'bounded successful cohort order');
contains(run,'all(self.objects[m] == old for m,old in self.parent_objects.items())',"all accepted parent objects protected");
contains(run,'all(final[p] == old for p,old in self.parent_snapshot.items())',"all parent files protected");
contains(run,'not self.export_errors and not self.raw_exporter.missing_members',"failed raw export blocks complete success");
contains(run,'"canonical_ledger_written":False,"trace_synthesized":False',"no synthetic acceptance ledger");
contains(close,'"object_presence_is_not_acceptance":True',"partial objects not acceptance");
contains(close,'"FAILED_NO_COMPLETE_COHORT_ACCEPTANCE"',"honest partial failure status");
contains(close,'self.raw_exporter.collect_existing()',"existing original failure evidence retained");
contains(common,'gate,failure = None,None',"pre-gate failure explicit");
contains(common,'if gate is not None:',"no invented pre-gate attempt");
contains(common,'and binding["state"] == "ROOT_BOUND_LOCAL_EXACT_CONTEXT_FOR_FIXED_COHORT"',"inactive binding refusal");
contains(common,'os.environ.get("GITHUB_SHA") == current["source_commit"]',"actual source binding");
contains(common,'os.environ.get("GITHUB_RUN_ID") == str(current["run_id"])',"actual run binding");
need(!/\b(requests|urllib|httpx)\b|urlopen|https?:\/\/|git fetch|git push/.test(common),"component no endpoint client");
need(!common.includes("g.StandaloneGate.prepare(")&&!common.includes("super().prepare("),"no old291 provider or infrastructure prepare branch");
equal(out.framing.raw_export_chunk_bytes,32768,"literal native chunk size");
need(out.future_host_binding_export.schema===null&&out.future_host_binding_export.prefix===null&&out.future_host_binding_export.transfer_ids===null,"future host framing honestly unresolved");
need(contract.external_materialization.current_execution===null&&contract.external_materialization.actual_input_root_custody_receipt===null,"no fabricated future custody");
need(out.partial_failure.outer_stage_process_may_be_null&&out.partial_failure.pre_gate_or_binding_failure_may_have_no_attempt_original,"partial failure exact producer boundary");
equal(out.mathematical_credit,{suppliers:0,upstream31:2,fixed55:3,credit_only_after_actual_admission:true},"separate mathematical credit");
return {schema:"p196-freebit55-fixed-cohorts-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_NATIVE_OR_TRANSFER_ACCEPTANCE",passed:passed.length,checks:passed,selected_file_count:33,inverse_pairs:33,inverse_stages:10,inverse_positions:10,cohorts:expected,raw_success_counts:{suppliers:37,upstream31:49,fixed55:67},theorem_source_edits:0,selected_audit_edits:0,old_source_suite_reruns:0,python_native_or_actual_invocations:0,synthetic_observed_fixtures:0,provider_archive_log_requests:0,future_execution:null,future_carrier:null,future_full34_authority:null,future_full93_authority:null};
}
