function checkActual196Last1Current399HostSource(input,U){
const checks=[],failed=[];
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const identity=body=>U.rawIdentity(U.utf8Encode(body,16777216));
const test=(name,condition,evidence)=>{const row={name,pass:!!condition};if(evidence!==undefined)row.evidence=evidence;checks.push(row);if(!condition)failed.push(name);};
const pool=input.pool,sel=input.selected,get=pin=>pool[pin],body=role=>get(sel[role].computed_git_blob).body;
const obj=pin=>JSON.parse(get(pin).body),lossless=pin=>U.parseLosslessJSON(get(pin).body).value;
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const context=c=>Object.fromEntries(Object.entries(c).map(([k,v])=>[k,norm(v)]));
const host=body("host"),spec=JSON.parse(body("spec")),workflow=body("workflow"),inactive=JSON.parse(body("inactive")),api=JSON.parse(body("api"));
const section=(a,b)=>{const x=host.indexOf(a),z=b?host.indexOf(b,x+1):host.length;return x>=0&&z>x?host.slice(x,z):"";};
function has(name,tokens,s=host){test(name,tokens.every(t=>s.includes(t)));}
function dictionaryKeys(text,anchor){
let i=text.indexOf(anchor);if(i<0)return [];i=text.indexOf("{",i+anchor.length);
let level=0,keys=[];
for(;i<text.length;i++){
const ch=text[i];
if(ch==="#"){while(i<text.length&&text[i]!=="\n")i++;continue;}
if(ch==="\""||ch==="'"){
const quote=ch;let word="";i++;
for(;i<text.length;i++){if(text[i]==="\\"){word+=text.slice(i,i+2);i++;continue;}if(text[i]===quote)break;word+=text[i];}
let k=i+1;while(k<text.length&&/\s/.test(text[k]))k++;
if(level===1&&text[k]===":")keys.push(word);continue;
}
if(ch==="{")level++;
if(ch==="}"){level--;if(level===0)break;}
}
return keys;
}
test("complete input schema",input.schema==="p196-actual196-last1-current399-complete-source-input-v1");
test("source-only operation boundary",Object.values(input.author_boundary).every(v=>v===0));
for(const [pin,item] of Object.entries(pool))test("authenticated whole pool "+pin,eq(identity(item.body),item.record)&&item.record.computed_git_blob===pin);
test("whole utility exact",eq(identity(input.utility.body),input.utility.record));
for(const role of ["host","spec","workflow","inactive","api"])test("selected "+role,eq(get(sel[role].computed_git_blob).record,sel[role]));
test("37 unique runtime rows",input.runtime_files.length===37&&new Set(input.runtime_files.map(f=>f.path)).size===37);
const rows=Object.fromEntries(input.runtime_files.map(f=>[f.path,f.record]));
for(const f of input.runtime_files)test("exact runtime "+f.path,eq(f.record,get(f.pool_key).record));
test("33 supplied and36 preflight",spec.source_files.length===33&&spec.source_file_count===33&&spec.source_preflight_count===36&&spec.source_runtime_file_count===37);
for(const f of spec.source_files)test("spec source "+f.path,eq(norm(f),rows[f.path]));
test("host selects exact spec",host.includes('SPEC_GIT = "'+sel.spec.computed_git_blob+'"'));
test("workflow selects exact host and spec",workflow.includes(sel.host.computed_git_blob)&&workflow.includes(sel.spec.computed_git_blob));
test("inactive pins parent399",inactive.controller_git_blob===sel.host.computed_git_blob&&inactive.spec_git_blob===sel.spec.computed_git_blob&&inactive.workflow_git_blob===sel.workflow.computed_git_blob&&inactive.parent_artifact_id===17995883372);
test("new execution remains unbound",inactive.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>inactive[k]===null)&&Object.values(spec.future).every(v=>v===null));
const inverse={};for(const k of input.inverse.reconstruct_order)inverse[k]=k==="pool"?pool:input.inverse.value_without_pool[k];
test("whole inverse bytes exact",eq(identity(JSON.stringify(inverse,null,2)+"\n"),input.inverse.record));
let stages=0,positions=0;
for(const pair of inverse.pairs){
test("inverse selected "+pair.path,eq(rows[pair.path],get(pair.after).record));
let current=get(pair.before).body;
if(pair.stages.length===0)test("literal existing copy "+pair.path,pair.before===pair.after);
for(const st of pair.stages){
stages++;positions+=st.spans.length;
const before=get(st.before).body,after=get(st.after).body;
test("chain "+pair.path+" "+st.ordinal,current===before);
let forward=before,reverse=after,valid=true,oldEnd=0,newEnd=0;
for(const x of st.spans){valid=valid&&x.before_start>=oldEnd&&x.after_start>=newEnd&&x.before_end>=x.before_start&&x.after_end>=x.after_start&&before.slice(x.before_start,x.before_end)===x.before&&after.slice(x.after_start,x.after_end)===x.after;oldEnd=x.before_end;newEnd=x.after_end;}
for(const x of [...st.spans].reverse()){forward=forward.slice(0,x.before_start)+x.after+forward.slice(x.before_end);reverse=reverse.slice(0,x.after_start)+x.before+reverse.slice(x.after_end);}
test("all positioned spans "+pair.path+" "+st.ordinal,valid,{positions:st.spans.length});
test("forward body "+pair.path+" "+st.ordinal,forward===after);
test("reverse body "+pair.path+" "+st.ordinal,reverse===before);current=after;
}
test("final whole body "+pair.path,current===get(pair.after).body);
}
test("37 pairs13 stages353 positions",inverse.pairs.length===37&&stages===13&&positions===353&&inverse.counts.literal_copies===33&&inverse.counts.mutations===4);
test("51 complete pooled bodies",Object.keys(pool).length===51);
test("previous last1 drafts preserved",["d6ee0a959ffc5b800a02ee4bb2dd8dbe94c45786","afeb1babf6fa537c3b565585dbc1cfc0ae34cf1e","b8ff60e64cc7952b62fdd98c0b92b3fba896d0b2","10beee4cb80a5a96020e86a0bd00f7604593b085"].every(p=>!!get(p)));


const c=spec.component,scope=obj(c.scope.computed_git_blob),napi=obj(c.api_record.computed_git_blob),author=obj(c.native_source_review_record.computed_git_blob);
test("native selected controller scope inactive helper unchanged",c.controller.computed_git_blob==="1abc9365ef175eaecf4037e65558a28f0d5900c7"&&c.scope.computed_git_blob==="63e313bab947d0d8f40047ca36205fc5c691e192"&&c.inactive_binding.computed_git_blob==="a491117bd2acd4dbc62238e81d1560a3e3038174"&&c.parent_helper.computed_git_blob==="aaa5b55c042b19f8e49ade8067be4a8bc29e91fd");
test("literal native author837",author.schema===c.native_source_review_schema&&author.status===c.native_source_review_status&&author.status==="AUTHOR837_SOURCE_DATA_INVERSE_PASS_NATIVE_UNRUN");
for(const [k,other]of [["controller","controller"],["scope","scope"],["inactive","inactive_binding"]]){
test("author selection "+k,eq(norm(author.selected[k]),c[other]));
test("API selection "+k,eq(norm(napi.selected[k]),c[other]));
}
test("exact native API counts",eq(c.native_counts,scope.counts)&&eq(c.native_counts,napi.counts));
test("direct13 API and scope literal",c.direct_input_paths.length===13&&eq(c.direct_input_paths,scope.direct_input_paths)&&eq(c.direct_input_paths,napi.direct_input_paths));
test("37-field native validation unchanged",spec.host_input_validation_contract.required_fields.length===37&&eq(spec.host_input_validation_contract,scope.host_input_validation_contract)&&eq(spec.host_input_validation_contract,napi.host_input_validation));
test("host actual37 constructor",eq(dictionaryKeys(section("    def prepare_direct_inputs(","    def prepare_component_binding("),"validation =").sort(),spec.host_input_validation_contract.required_fields.slice().sort()));
test("24-key native binding unchanged",c.binding_keys.length===24&&new Set(c.binding_keys).size===24&&eq(c.binding_keys,napi.binding.keys));
test("host actual24 constructor",eq(dictionaryKeys(section("    def prepare_component_binding(","    def execute_component("),"binding =").sort(),c.binding_keys.slice().sort()));
test("one full5 three stages",scope.targets.length===1&&scope.targets[0].full_statements.length===1&&scope.targets[0].full_statements[0].explicit_arguments===5&&scope.counts.native_stages===3);
test("accepted3/8 initial3/10 final4/11",scope.counts.retained_parent_objects===3&&scope.counts.retained_parent_context_files===8&&scope.counts.initial_context_objects===3&&scope.counts.initial_context_files===10&&scope.counts.final_context_objects===4&&scope.counts.final_context_files===11);
test("4dc4 and7bce literal",norm(scope.targets[0].source).computed_git_blob==="4dc4fec98b0b7776a426afaec55d3047883ed44a"&&norm(scope.targets[0].audit).computed_git_blob==="7bce6088a565365d6685945c2973455cf070bc16");
const hand=obj(spec.accepted395.handoff_record.computed_git_blob);
test("full5 statement and import match handoff",eq(scope.targets[0].full_statements,hand.targets[0].full_statements)&&eq(scope.targets[0].imports,["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"]));
test("native class and call unchanged",c.class_name==="Actual196LastOne"&&c.module_file==="actual196_last1.py"&&get(c.controller.computed_git_blob).body.includes("class Actual196LastOne"));
test("native prior4/231/157 cap1200",eq(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(spec.native_group_caps,scope.native_group_caps)&&eq(spec.native_prior_debits,{attempts:4,wall_seconds:231,cpu_seconds:157})&&eq(spec.native_prior_debits,scope.prior_native_costs));
test("native resource limits remain literal",eq(spec.native_limits,scope.limits));
test("single native run site",(host.match(/gate\.run\(\)/g)||[]).length===1);
test("no native or original mutation in inverse",inverse.native_component_mutations===0&&inverse.originals_rewritten===0);
const old395=obj(spec.accepted395.adoption_record.computed_git_blob),peer395=obj(spec.accepted395.peer_record.computed_git_blob),st395=lossless(spec.accepted395.stage03_record.computed_git_blob);
test("fixed accepted395 Root peer stage pins",spec.accepted395.adoption_record.computed_git_blob==="b6ef1562475604b15296a2a87ff3b8bedb1c5e94"&&spec.accepted395.peer_record.computed_git_blob==="af23922a20851fa47e3fa306f581cc97a9296c45"&&spec.accepted395.stage03_record.computed_git_blob==="12a0f751bd60210c800c74a6bd5bb51a3fc20384");
test("accepted3953/8 projection",Object.keys(spec.accepted395.context).length===8&&Object.keys(spec.accepted395.context).filter(k=>k.endsWith(".olean")).length===3&&eq(context(spec.accepted395.context),context(old395.accepted_context))&&eq(context(old395.accepted_context),context(peer395.accepted_context)));
test("whole original395 stage03 epoch10",Object.keys(st395.context_after).length===10&&eq(st395.context_after,st395.context_before)&&st395.status==="PASS");
test("only two uncompiled395 texts excluded",eq(spec.accepted395.excluded_uncompiled_paths.slice().sort(),["ImportedAudits/Ancestry03.lean","P196/Direct196Nongrowth/Actual196NineColumnImageExclusion.lean"].sort())&&Object.keys(st395.context_after).every(k=>spec.accepted395.context[k]||spec.accepted395.excluded_uncompiled_paths.includes(k))&&!Object.keys(st395.context_after).some(k=>k.endsWith("Actual196NineColumnImageExclusion.olean")));
const custody=spec.current399_context_custody,map=Object.fromEntries(custody.authority_files.map(f=>[f.role,f])),v=role=>obj(map[role].record.computed_git_blob);
test("ten complete399 authority roles",custody.authority_files.length===10&&Object.keys(map).length===10);
for(const f of custody.authority_files)test("399 source authority "+f.role,eq(rows[f.path],f.record));
const root=v("root"),peer=v("peer"),outer=v("host_boundary"),st399=lossless(custody.original_final_stage_record.computed_git_blob),acc=lossless(custody.original_acceptance_record.computed_git_blob),p=spec.parent;
test("direct genuine013d final adoption",root.schema==="p196-root179-actual399-final-adoption-v1"&&root.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"&&p.runtime_authority_record.computed_git_blob==="013d2e9b0ca67af8319e961f829375a7b59cd75c"&&eq(p.runtime_authority_record,custody.root_record)&&p.runtime_authority_file===map.root.path);
const expectedExecution={source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:p.attempt,terminal_outcome:"SUCCESS"};
test("genuine399 execution exact",p.source_commit==="d9929153c8755b7ebf2da85e91a6c3e264a50a89"&&p.base_commit==="6a4e5c3ad57001520ed104e6cddb06096da78a6a"&&p.run_id===52159488051&&p.job_id===161288815959&&p.attempt===1&&p.terminal_conclusion==="success"&&eq(root.execution,expectedExecution)&&eq(peer.execution,expectedExecution)&&eq(outer.execution,expectedExecution));
test("physical399 whole exact",p.artifact.id===17995883372&&p.artifact.bytes===3680759268&&p.artifact.sha256==="e3ae4dc844acf3591ba5db420e0de51b7f6d0d5c45778ae3fd41a840cf615a37"&&p.artifact.id!==spec.producer.old_parent_artifact.id);
test("Root399 current artifact/binding joins",eq(root.current_output_artifact,{...p.artifact,name:p.artifact_name})&&eq(root.current_complete_binding_record,p.primary_binding_record)&&eq(outer.current_primary_artifact,root.current_output_artifact)&&eq(outer.current_complete_binding_record,p.primary_binding_record));
test("399 archive and binding remain artifact-only",p.archive_body_held===false&&p.binding_body_held===false&&root.current_output_archive_requests===0&&root.current_output_archive_body_held===false);
test("genuine Root peer outer records",eq(root.independent_review,custody.peer_record)&&eq(root.root_review,custody.root_mathematical_record)&&eq(root.outer_review,custody.host_boundary_record)&&eq(peer.Root_review,custody.root_mathematical_record)&&peer.failed_count===0&&outer.complete_custody===true&&outer.native_verifier_ready===true);
test("current399 admitted3/8 exact bytes",custody.context_files===8&&custody.context_objects===3&&Object.keys(custody.context).length===8&&Object.keys(custody.context).filter(k=>k.endsWith(".olean")).length===3&&Object.values(custody.context).reduce((a,r)=>a+r.bytes,0)===15231996&&custody.context_bytes===15231996&&eq(context(custody.context),context(root.accepted_context))&&eq(context(root.accepted_context),context(peer.accepted_context)));
test("current399 original epoch lossless",eq(root.complete_original_final_epoch,st399.context_after)&&eq(st399.context_after,st399.context_before)&&eq(acc.final_context_records,st399.context_after)&&eq(peer.original_final_context_epoch,st399.context_after));
test("current399 original accepted full28",acc.status==="HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED"&&acc.fresh_module_count===2&&acc.fresh_full_endpoint_count===2&&acc.fresh_explicit_arguments===28&&st399.status==="PASS"&&st399.kind==="audit"&&st399.error===null);
test("399 native costs separate from ancestry",eq(root.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(root.ancestry395_costs_unchanged,spec.native_prior_debits)&&custody.full28_costs_charged_to_ancestry===false&&custody.native_objects_installed_into_last1===0&&scope.full28_native_costs_included===false);
const mark=JSON.parse(outer.custody_marker.raw);
test("original399 custody marker exact",eq(identity(outer.custody_marker.raw),outer.custody_marker.record)&&eq(mark,outer.custody_marker.value)&&mark.files===398&&p.payload_files===398&&p.regular_files===399&&mark.custody_errors===0&&mark.unverified_files===0&&eq(mark.binding_record,p.primary_binding_record));
const jobs=v("terminal_jobs"),run=v("terminal_run"),arts=v("artifact_metadata"),act=v("activation");
test("terminal jobs select399",jobs.total_count===1&&jobs.jobs.length===1&&jobs.jobs[0].id===p.job_id&&jobs.jobs[0].run_id===p.run_id&&jobs.jobs[0].head_sha===p.source_commit&&jobs.jobs[0].status==="completed"&&jobs.jobs[0].conclusion==="success");
test("terminal run selects399",run.id===p.run_id&&run.head_sha===p.source_commit&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success");
test("original399 artifact metadata",arts.total_count===1&&arts.artifacts.length===1&&arts.artifacts[0].id===p.artifact.id&&arts.artifacts[0].size_in_bytes===p.artifact.bytes&&arts.artifacts[0].digest==="sha256:"+p.artifact.sha256&&arts.artifacts[0].expired===false);
test("original399 activation provenance",eq(map.activation.record,p.activation_record)&&act.controller_git_blob===spec.producer.host.computed_git_blob&&act.spec_git_blob===spec.producer.spec.computed_git_blob&&act.workflow_git_blob===spec.producer.source_records[spec.producer.workflow.inactive_path].computed_git_blob&&act.base_commit===p.base_commit);
const donor=obj(spec.producer.spec.computed_git_blob);
const producerRows=Object.fromEntries(donor.source_files.map(r=>[r.path,norm(r)]));
Object.assign(producerRows,{[donor.workflow.controller_path]:spec.producer.host,[donor.workflow.spec_path]:spec.producer.spec,[donor.workflow.inactive_path]:spec.producer.source_records[donor.workflow.inactive_path]});
test("27 literal producer rows",Object.keys(producerRows).length===27&&eq(producerRows,spec.producer.source_records)&&eq(donor.workflow,spec.producer.workflow));


has("whole ZIP exact binding bijection",['set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}','len(files) == b["copied_files"] == p["payload_files"]']);
has("literal flattened producer snapshot",['"source/"+relative.replace("/","__")','len(source_names) == 27']);
has("artifact-only validation obtains its pin from whole binding",['projected(b["observed_current395_validation"])','Whole current399 binding selects its original runtime validation']);
test("no obsolete invented validation authority",!host.includes('self.authority["original_parent_validation_record"]')&&!host.includes('self.authority["root_host_custody_review_record"]'));
has("direct Root399 authority field joins",['a["current_output_artifact"]','a["current_complete_binding_record"]','self.authority["outer_review"]']);
has("bounded original unsafe integer projection",['item["$p196_json_number"] == "unsafe-integer"','re.fullmatch("[0-9]{1,32}",item["source"])','item = int(item["source"])']);
has("raw originals retained independently of epoch projection",['stage_raw == self.accepted_originals["stage03"]','expected_record(identity(stage_raw),cfg["original_final_stage_record"]','expected_record(identity(acceptance_raw),cfg["original_acceptance_record"]']);
has("current399 separately copied once",['destination = self.out/safe_relative(current399["output_prefix"]+current399_members[name])','self.current399_context_records[current399_members[name]] = native_pin(actual)','self.validate_current399_custody(files,b)']);
test("distinct custody and native input paths",custody.source_prefix==="child/context/"&&custody.output_prefix==="parent399/context-original/"&&!c.direct_input_paths.some(p=>p.includes("GrowingMatchedNine")||p.includes("GroupThreeHighOlder")));
has("direct13 selected only from accepted395",['for name,expected in self.spec["accepted395"]["context"].items()','len(seen) == self.spec["counts"]["direct_input_files"] == 13','os.rename(staging,self.inputs)']);
has("old whole395 streamed without a nested extraction",['old_whole = files[producer["historical_whole_parent_member"]]','destination = None','actual = self.stream_member(archive,members[prefix+name],projected(record),destination)']);
test("no ZIP extract or extractall in outer host",!/\.(?:extract|extractall)\s*\(/.test(host));
test("literal direct R95 materializer selected",spec.runtime_archive_record.bytes===563141676&&spec.runtime_archive_record.computed_git_blob==="8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"&&host.includes("extract_runtime"));
has("separate current399 custody protected",['self.out/"receipts/accepted399-context-custody.json":self.current399_custody_record','for name,record in self.current399_context_records.items()','gate.protected_inputs[str(path)] = actual']);
has("whole carrier protection remains separate",['literal native carrier_path branch separately protects the whole current full28 file','Whole current full28 after native close']);
const runBody=section("    def run(self):","    def close(");
test("single intake then authentication runtime native order",runBody.indexOf("self.current_job(token)")<runBody.indexOf("self.acquire(token)")&&runBody.indexOf("self.acquire(token)")<runBody.indexOf("self.authenticate_current_full28(path)")&&runBody.indexOf("self.authenticate_current_full28(path)")<runBody.indexOf("self.materialize_runtime()")&&runBody.indexOf("self.materialize_runtime()")<runBody.indexOf("self.execute_component()")&&(runBody.match(/self\.acquire\(token\)/g)||[]).length===1);
has("inactive source before provider work",['def source_preflight(spec, raw):\n    require_parent(spec)','activation["state"] == "ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"','all(type(p[k]) is str','Only two activation paths may change']);
test("native31 and separate2 unchanged",scope.output_contract.success_raw_members===31&&spec.output_raw_contract.native_members===31&&spec.output_raw_contract.separate_originals===2&&eq(spec.host_binding_export,napi.output.host_separate_export));
has("exact native31 membership",['for phase in ("before-native","after-native")','for number in range(1,4)','len(expected_raw) == 31','set(gate.raw_exporter.completed) == expected_raw']);
test("two exact separately exported host records",eq(spec.host_binding_export.members,["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"])&&spec.host_binding_export.prefix==="ACTUAL196_LAST1_HOST_BINDING"&&spec.host_binding_export.first_transfer_id===9600000000);
const ray=spec.ray_binary_export,rayBody=section("def export_admitted399_ray_original(","def collect(");
test("ray source function complete",rayBody.length>5000);
test("exact admitted602216 ray identity",eq(ray.record,custody.context["P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.olean"])&&ray.record.bytes===602216&&ray.record.computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f"&&ray.record.sha256==="cff119123094709c374f006a5255ea666c1781b357fd114863ea7478d89a8253");
test("ray stream distinct from native and two bindings",ray.prefix==="ACCEPTED399_RAY_OLEAN"&&ray.transfer_id===9700000000&&ray.native_raw_members_added===0&&ray.host_binding_members_added===0);
test("ray fixed finite caps",ray.raw_byte_cap===1048576&&ray.console_byte_cap===2097152&&ray.chunk_raw_bytes===12288&&ray.chunk_base64_bytes===16384&&ray.wall_seconds===20&&ray.maximum_files===1);
test("exact ray50 chunks fit console bound",Math.ceil(602216/12288)===50&&Math.ceil(602216/3)*4+50*1024+2*8192+32768<2097152);
test("ray no new provider/native/rewrite operation",ray.accepted_dependency_native_runs===0&&ray.provider_requests===0&&ray.original_bytes_rewritten===0&&ray.missing_originals_synthesized===0);
for(const token of ['file_record(path,cfg["raw_byte_cap"],keep=True,tick=remaining)','expected_record(record,cfg["record"]','identity(raw) == record','custody["all_eight_current_members_authenticated"] is True','current_execution["source_commit"] == source["source_commit"]','custody["parent_execution"] == parent_execution','emit("BEGIN",header)','emit("CHUNK"','emit("COMPLETE"','completed[cfg["member"]] = record','missing.append(member)','errors.append({"member":cfg["member"]','new_json(out/cfg["receipt"],report,out)'])test("ray guard "+token,rayBody.includes(token));
test("ray complete frame only after all chunks",rayBody.indexOf('emit("COMPLETE"')>rayBody.indexOf("for number in range(chunks)")&&rayBody.indexOf('completed[cfg["member"]] = record')>rayBody.indexOf('emit("COMPLETE"'));
test("ray has no remote or native invocation",!/\b(?:urlopen|requests\.|subprocess|Popen|gate\.run)\b/.test(rayBody));
has("retained ray report with honest errors",['ray_export = export_admitted399_ray_original(spec,out)','"observed_accepted399_ray_binary_export":files.get(spec["ray_binary_export"]["receipt"])','"phase":"accepted399-ray-binary-export"']);
has("collector preserves separate full399 context",['current399_context = {name[len(current399_prefix):]:native_pin(record)','"current399_context_records":current399_context','"accepted399_custody_context_files":len(current399_context)']);
has("prepared input requires completed399 custody",['if inputs_supplied and current399_custody is None','Last1 input was prepared without complete separate admitted399 custody']);
const b=spec.output_budget,sumSource=spec.source_files.reduce((n,f)=>n+f.bytes,0)+sel.host.bytes+sel.spec.bytes+sel.workflow.bytes;
const predicted=p.artifact.bytes+b.runtime_zip_bytes+b.original_context_custody_bytes+2*b.accepted_context_bytes+b.new_fixed_source_audit_bytes+b.selected_parent_metadata_reserve_bytes+b.native_current_evidence_reserve_bytes+b.current399_context_custody_bytes+sumSource;
test("source closure exact1111028",sumSource===1111028&&b.source_closure_bytes===sumSource);
test("original395 context and two native/input copies",b.original_context_custody_bytes===16559406&&b.accepted_context_bytes===16555108&&b.accepted_context_copy_count===2&&b.new_fixed_source_audit_bytes===4457);
test("one current399 extra custody copy",b.current399_context_custody_bytes===15231996&&b.current399_context_copy_count===1);
test("fresh5GiB output prediction",predicted===4712571231&&b.derived_minimum_output_bytes===predicted&&b.selected_collection_bound_bytes===5368709120&&spec.limits.collection_total_bytes===5368709120&&predicted<spec.limits.collection_total_bytes,{predicted,cap:spec.limits.collection_total_bytes,headroom:spec.limits.collection_total_bytes-predicted});
test("bounded archive inventory and collection",spec.limits.parent_max_archive_bytes===5368709120&&spec.limits.parent_expanded_bytes===5368709120&&spec.limits.collection_absolute_ceiling_bytes===6442450944&&spec.limits.collection_file_limit===4096&&spec.limits.collection_wall_seconds===300&&spec.limits.minimum_free_bytes_before_intake===17179869184);
test("native runtime8GiB unchanged",spec.limits.runtime_total_file_bytes===8589934592&&eq(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}));
has("collector enforces actual byte limits",['total <= spec["limits"]["collection_total_bytes"]','len(files)+len(unverified) < spec["limits"]["collection_file_limit"]','UNVERIFIED_DIAGNOSTIC_BYTES','require(not errors and not unverified']);
test("workflow finite and one native invocation",workflow.includes("timeout-minutes: 90")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("--kill-after=3s 3300s")&&(workflow.match(/last1_host\.py run/g)||[]).length===1&&(workflow.match(/last1_host\.py collect/g)||[]).length===1);
const runnerPrefix="$"+"{{ runner.temp }}/";
test("complete current/failure output roots",workflow.includes(runnerPrefix+spec.paths.output_directory)&&workflow.includes(runnerPrefix+spec.paths.child_work_directory)&&workflow.includes(runnerPrefix+spec.paths.inputs_directory)&&workflow.includes("if: always()")&&workflow.includes("compression-level: 0"));
test("API selected identities and native contract",eq(api.selected,Object.fromEntries(["host","spec","workflow","inactive"].map(k=>[k,sel[k]])))&&eq(api.component,spec.component)&&eq(api.counts,spec.counts)&&eq(api.separate_originals,spec.host_binding_export)&&eq(api.input_validation,spec.host_input_validation_contract));
test("API custody and exact budgets",eq(api.output_budget,spec.output_budget)&&eq(api.ray_binary_export,spec.ray_binary_export)&&api.current399.authority.computed_git_blob==="013d2e9b0ca67af8319e961f829375a7b59cd75c"&&api.accepted395.context_role==="ONLY_NATIVE_PARENT_THREE_OBJECTS_EIGHT_FILES");
return {schema:"p196-actual196-last1-current399-author-source-checks-v1",status:failed.length?"FAIL_SOURCE_DATA_BOUNDARY":"PASS_SOURCE_DATA_INVERSE_CURRENT_EXECUTION_INACTIVE",check_count:checks.length,failed_count:failed.length,failed_checks:failed,checks,selected:sel,runtime_files:37,source_preflight_records:36,inverse_counts:inverse.counts,native_originals:31,separate_host_originals:2,ray_binary_bytes:602216,ray_native_members_added:0,output_prediction:{bytes:predicted,cap:spec.limits.collection_total_bytes,headroom:spec.limits.collection_total_bytes-predicted},operations:{new_source_checker_invocations:1,prior_source_gates_replayed:0,actual_reader_invocations:0,decoder_invocations:0,native_processes:0,provider_original_requests:0,archive_requests:0,ref_mutations:0}};
}
