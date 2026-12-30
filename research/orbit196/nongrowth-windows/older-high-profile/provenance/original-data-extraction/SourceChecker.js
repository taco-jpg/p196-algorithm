function checkOlderHighOriginalDataSource(I,U){
 const checks=[],need=(p,label,detail=null)=>{checks.push({label,pass:!!p,detail});if(!p)throw Error("OlderHighDataSource: "+label);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),json=s=>JSON.parse(s);
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>{a=norm(a);b=norm(b);return a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;};
 const inv=json(I.full_inverse.body),pool={...inv.body_pool,...I.support_pool};
 U.assertIdentity(id(I.full_inverse.body),I.full_inverse.record,"whole inverse");need(true,"Whole complete inverse identity");
 for(const [hash,w]of Object.entries(pool)){need(w.record.computed_git_blob===hash,"Pool key "+hash);U.assertIdentity(id(w.body),w.record,"whole "+hash);need(true,"Whole body "+hash);}
 const role=name=>{const r=I.roles[name];need(!!r&&!!pool[r.computed_git_blob],"Complete role "+name);U.assertIdentity(pool[r.computed_git_blob].record,r,name);return pool[r.computed_git_blob];};
 const host=role("controller").body,S=json(role("spec").body),workflow=role("workflow").body,A=json(role("inactive").body);
 const admission=json(role("admission").body),P=json(role("projection").body),parent=json(role("parent_spec").body);
 const writer=json(role("producer_spec").body),authority=json(role("compact_authority").body);
 const transport=role("transport").body,gate=role("gate").body,exporter=role("exporter").body,decoder=role("generic_decoder").body;
 need(I.schema==="p196-older-high-data-author-source-input-v1","Exact complete source-input schema");
 need(I.operations.native_processes===0&&I.operations.provider_original_requests===0&&I.operations.actual_reader_invocations===0
   &&I.operations.decoder_invocations===0&&I.operations.fixture_invocations===0&&I.operations.ref_mutations===0
   &&I.operations.closed_gate_invocations===0,"No restricted or inherited-gate invocation");
 need(I.operations.builder_invocations===1,"Exactly one pure source construction invocation");
 need(inv.pair_count===13&&inv.pairs.length===13&&inv.stage_count===4&&inv.position_count===4,"Exact thirteen-pair/four-span complete inverse");
 let mutations=0,copies=0;
 for(const row of inv.pairs){
   const b=pool[row.before_record.computed_git_blob],a=pool[row.after_record.computed_git_blob];
   need(!!b&&!!a,"Whole pair bodies "+row.path);
   U.assertIdentity(b.record,row.before_record,"before "+row.path);U.assertIdentity(a.record,row.after_record,"after "+row.path);
   if(row.mode==="COPY"){copies++;need(row.steps.length===0&&b.body===a.body,"Literal source reuse "+row.path);}
   else {mutations++;need(row.steps.length===1,"One explicit full-source replacement "+row.path);const q=row.steps[0];
     need(q.before_offset===0&&q.after_offset===0&&q.before_length===b.body.length&&q.after_length===a.body.length,"Complete source offsets "+row.path);
     need(q.removed===b.body&&q.inserted===a.body,"Exact removed/inserted bodies "+row.path);
     need(b.body.slice(0,q.before_offset)+q.inserted+b.body.slice(q.before_length)===a.body,"Forward reconstruction "+row.path);
     need(a.body.slice(0,q.after_offset)+q.removed+a.body.slice(q.after_length)===b.body,"Inverse reconstruction "+row.path);}
 }
 need(mutations===4&&copies===9,"Four new-role mutations and nine literal copies");
 need(S.schema==="p196-older-high-original-data-spec-v1"&&S.state==="SOURCE_BOUND_DATA_ONLY_PARENT_AND_ADMISSION_FIXED","Fixed source-state predicate");
 need(host.includes('spec["state"] == "'+S.state+'"'),"Controller admits exactly the source specification state");
 need(S.mode==="RECOVER_ORIGINAL_ADMITTED_BYTES_NO_NATIVE","DATA-only mode");
 need(S.source_file_count===9&&S.source_preflight_count===12&&S.source_runtime_file_count===13,"Exact source/runtime closure counts");
 const byPath=Object.fromEntries(S.source_files.map(x=>[x.path,norm(x)]));
 need(Object.keys(byPath).length===9,"Unique nine fixed source paths");
 for(const [name,row]of Object.entries(S.fixed_files)){
   need(eq(byPath[row.path],row.record)&&eq(role(name).record,row.record),"Fixed-file role/source-record join "+name);
 }
 need(host.includes('SPEC_GIT = "'+I.roles.spec.computed_git_blob+'"'),"Exact current spec pin");
 for(const key of ["TRANSPORT","GATE","EXPORTER"]){
   const m=host.match(new RegExp("^"+key+" = (.+)$","m"));need(!!m&&eq(json(m[1]),I.roles[key.toLowerCase()]),"Exact helper pin "+key);
 }
 need(A.schema==="p196-older-high-original-data-activation-v1"&&A.state==="INACTIVE_SOURCE_ONLY","Inactive current activation");
 need(A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"All current activation authority NULL");
 need(A.controller_git_blob===I.roles.controller.computed_git_blob&&A.spec_git_blob===I.roles.spec.computed_git_blob
   &&A.workflow_git_blob===I.roles.workflow.computed_git_blob,"Inactive exact quartet pins");
 need(Object.values(S.future).every(x=>x===null),"All current execution/output slots remain NULL");
 need(workflow.includes(I.roles.controller.computed_git_blob)&&workflow.includes(I.roles.spec.computed_git_blob),"Workflow exact two source identities");
 need(workflow.includes("persist-credentials: false")&&workflow.includes("fetch-depth: 2"),"Credential-free exact two-commit checkout");
 need(workflow.includes("  contents: read")&&workflow.includes("  actions: read")&&!workflow.includes("write"),"Read-only workflow permissions");
 need(workflow.includes("cancel-in-progress: false")&&workflow.includes("group: older-high-original-data-once"),"Serialized once-only DATA workflow");
 need(workflow.includes("timeout-minutes: 40")&&workflow.includes("1830s python")&&workflow.includes("150s python"),"Finite execution and collection timeouts");
 need(workflow.includes("ulimit -v 2097152")&&S.limits.address_space_bytes===2147483648,"Finite two-GiB process address-space cap");
 need(workflow.includes("compression-level: 0")&&workflow.includes("if-no-files-found: error"),"Literal custody upload policy");
 need(workflow.split("uses: actions/upload-artifact@v4").length===2,"Exactly one DATA artifact upload");
 need(!/LEAN_NUM_THREADS|KERNEL_REPLAY|lake |lean |olean.*rebuild/i.test(workflow),"No native workflow step");
 const sourceCheck=host.slice(host.indexOf("def source_preflight("),host.indexOf("class OlderHighOriginalData"));
 for(const text of ['"ROOT_BOUND_SINGLE_DATA_ONLY_OLDER_HIGH_EXTRACTION"','"Exactly two new DATA-only activation paths may change"',
   '["rev-list","--parents","-n","1","HEAD"]','["status","--porcelain=v1","--untracked-files=all"]',
   '"ROOT_APPROVED_SINGLE_DATA_ONLY_EXTRACTION"','"FRESH_ORIGINAL_COMPACT_METADATA_CONFIRMED_DATA_INTAKE_UNREQUESTED"',
   'clearance["data_intake_requests"] == 0','clearance["archive_body_held"] is False',
   'clearance["no_closed_log_or_native_replay"] is True'])
   need(sourceCheck.includes(text),"Pre-request source/authorization guard "+text);
 need(sourceCheck.includes('review["selected"] == {"controller":own,"spec":identity(raw),"workflow":wr}'),"Whole Root source review binds exact selected sources");
 need(sourceCheck.includes('clearance["parent_artifact"] == spec["parent"]["artifact"]'),"Separate DATA clearance binds the exact original compact");
 need(host.includes('h.git(workspace,["cat-file","blob",pin],1024*1024)')&&host.includes('record["computed_git_blob"] == pin'),"Root approval and clearance raw Git identity authentication");
 need(S.parent.artifact.id===18004760272&&S.parent.artifact.bytes===634719345
   &&S.parent.artifact.sha256==="fd4dbcb1814da695263cb95f59b4f74372d76a8896c28eb246d10902e124ec89","Exact declared original compact");
 need(A.parent_artifact_id===S.parent.artifact.id,"Activation parent identity matches exact compact");
 need(same(S.parent,parent.parent)&&same(S.producer,parent.producer)&&same(S.compact_intake,parent.compact_intake),"Literal previously reviewed compact contract");
 need(same(S.producer.compact,writer.reusable_compact),"Literal executed compact writer policy");
 const execution={source_commit:S.parent.source_commit,base_commit:S.parent.base_commit,run_id:S.parent.run_id,job_id:S.parent.job_id,attempt:S.parent.attempt};
 need(same(admission.execution,execution)&&same(P.execution,execution),"Root and projection exact historical execution");
 need(admission.status==="ROOT_SCOPED_NATIVE_PREFIX_ADMITTED_SEVEN_FULL_ENDPOINTS"
   &&admission.original_terminal_conclusion==="failure","Partial mathematical admission preserves original failed outer batch");
 need(eq(admission.accepted_context_projection_record,I.roles.projection),"Root closes the exact original projection");
 need(authority.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY"
   &&authority.parent_native_adoption_record===null,"Compact authority remains custody-only");
 for(const key of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"])
   need(eq(S.parent[key],authority[key]),"Original compact observation "+key);
 need(S.target.module==="P196.Direct196Nongrowth.OlderHighAdjacentBounds","Only the admitted requested module");
 const admitted=admission.accepted_modules[S.target.module];
 need(admitted.completed_stages.join(",")==="01-compile,02-replay,03-audit"&&admitted.endpoints.length===5&&admitted.full_explicit_arguments===69,"Only the historically completed full admission is referenced");
 for(const k of ["source","object"]){
   need(eq(admitted[k],S.target[k]),"Exact Root admitted "+k);
   need(eq(P.accepted_context[S.target[k+"_path"]],S.target[k]),"Exact accepted projection "+k);
   need(eq(P.original_stage09_context[S.target[k+"_path"]],S.target[k]),"Exact original epoch byte projection "+k);
 }
 need(S.target.source.bytes===8444&&S.target.source.computed_git_blob==="5ece5e18fa0915dd847742c3da3a0b09e4c48e0a","Exact original source identity");
 need(S.target.object.bytes===1197056&&S.target.object.computed_git_blob==="7e968c811e683c33ea26a4c5d7c9d07e1a401acb"
   &&S.target.object.sha256==="2ab8272f68949f0a92f40b90f4a49b25937490c1956e75137010b279887c1827","Exact original object identity");
 need(eq(I.roles.selected_source,S.target.source),"Literal source body is complete in source packet");
 need(P.original_files===17&&Object.keys(P.original_stage09_context).length===17
   &&P.accepted_files===11&&Object.keys(P.accepted_context).length===11&&!P.original_context_mutated,"Original full seventeen versus admitted eleven context retained unchanged");
 need(![...Object.keys(P.original_stage09_context),...Object.keys(P.accepted_context)].some(x=>x.endsWith(".ilean")),"No observed .ilean exists");
 need(host.includes('target["object_path"][:-6]+".ilean" not in files')&&S.ilean_synthesized===false,"Unobserved selected-module .ilean is rejected");
 const main=host.slice(host.indexOf("def main():"));
 const pos=xs=>xs.map(x=>main.indexOf(x));
 const ordering=pos(["source_preflight(spec,raw)","host = OlderHighOriginalData(","host.current_job(token)","host.acquire(token)","host.authenticate_reusable177(path)","host.finish(failure)"]);
 need(ordering.every(x=>x>=0)&&ordering.every((x,i)=>!i||x>ordering[i-1]),"Exact source→once-only output→metadata→one acquisition→authentication→export order");
 need(main.indexOf('os.environ.pop("GH_TOKEN","")')<main.indexOf("source_preflight(spec,raw)"),"Bearer removed from process environment before read-only Git subprocesses");
 need(!/\b(?:materialize_runtime|execute_component|gate\.run|load_modules_and_scope|CompactInput|subprocess\.run|Popen|collect_existing)\b/.test(host),"No runtime/native/helper-stage execution path in new controller");
 need(!/\bsuper\s*\(/.test(host),"Native-bearing superclass constructor is never invoked");
 const init=host.slice(host.indexOf("class OlderHighOriginalData"),host.indexOf("    def remaining("));
 need(init.includes('not self.out.exists() and not self.out.is_symlink()')&&init.includes('"receipts/data-intake.once.json"'),"Fresh owned output and durable once-only intent before requests");
 for(const key of ["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"])
   need(host.includes('self.counts["'+key+'"] == 0'),"Once-only request guard "+key);
 need(host.includes("build_opener(NoRedirect())")&&transport.includes("def redirect_request(")&&transport.includes("return None"),"Automatic HTTP redirects remain disabled");
 const storage=host.slice(host.indexOf('urllib.request.Request(location,'),host.indexOf('return response',host.indexOf('urllib.request.Request(location,')));
 need(storage.includes('headers={"User-Agent": "p196-older-high-original-data"}')&&!storage.includes("token")&&!storage.includes("Authorization"),"Storage request carries no bearer");
 need(host.includes('parts.scheme == "https"')&&host.includes('parts.username is None and parts.password is None')
   &&host.includes('parts.port in (None, 443)'),"Fixed HTTPS storage redirect safety boundary");
 need(host.includes('os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW')&&host.includes('partial.chmod(0o444)'),"Exclusive no-symlink read-only whole custody");
 need(host.includes('total == art["bytes"] and digest.hexdigest() == art["sha256"]'),"Exact streamed whole-wrapper authentication before ZIP parsing");
 need(S.compact_intake.wrapper_regular_files===2&&same(S.compact_intake.wrapper_regular_members,["foundation177-reusable.zip","compact-creation.json"]),"Exact two-member uploaded wrapper");
 need(host.includes('len(candidates) == 1')&&host.includes('set(physical) != names'),"Unambiguous exact allowed wrapper roots");
 need(host.includes('self.stream_member(outer,members[cfg["archive_file"]],p["inner_archive_record"])'),"Whole virtual inner identity is authenticated without destination");
 need(host.includes('view = h.TimedSeekReader(stream,p["inner_archive_record"]["bytes"],self.remaining)'),"Read-only bounded virtual inner ZIP");
 need(!/\bextract(?:all)?\s*\(|\bTemporaryFile\s*\(|\bmkstemp\s*\(/.test(host),"No archive extraction or temporary inner ZIP");
 need(host.includes('set(physical) == {cfg["archive_prefix"]+name for name in files}|{binding_name}'),"Full inner inventory/member bijection");
 need(host.includes('for name,record in sorted(files.items()):')&&host.includes('self.stream_member(inner,physical[cfg["archive_prefix"]+name],record,destination)'),"Every selected and unselected inner leaf is authenticated");
 const selected=host.slice(host.indexOf("                    selected = {"),host.indexOf('                    object_member = '));
 need(selected.includes('for role in ("source","object")')&&!selected.includes('"runtime_zip"')&&!selected.includes('"foundation"'),"Only the two requested project leaves are materialized");
 need(selected.includes('"receipts/source-preflight.json"')&&selected.includes('"metadata/current-jobs.original.json"')
   &&selected.includes('"runtime_retirement"')&&selected.includes('"primary_binding_member"'),"Four exact original provenance leaves retained separately");
 need(host.includes('object_member in binding["accepted_object_members"]')&&host.includes('target["module"] in binding["worker_completed_prefix_modules"]'),"Worker custody member joins the separately Root-admitted object");
 need(host.includes('creation["created"] is creation["usable_compact"] is True')&&host.includes('creation["failure"] is None'),"Unusable creation-only/failure compacts fail closed");
 need(host.includes('creation[key] == marker[key]'),"Exact original LOG creation marker joins actual creation body");
 need(host.includes('source["source_records"] == prod["source_records"]')&&host.includes('"source/"+relative.replace("/","__")'),"Literal forty-seven-source flattened writer map");
 need(host.includes('job["id"] == p["job_id"] and job["run_id"] == p["run_id"]'),"Original parent job identity retained");
 need(host.includes('primary["request_counts"] == {"current_job_metadata_requests":1'),"Original parent custody counts are qualified historical observations");
 need(host.includes('expected_record(record,projected(primary_files[name]),"Compact/primary byte join "+name)'),"Every compact leaf joins the original primary inventory");
 need(host.includes('self.current_parent_authenticated = True')&&host.indexOf('self.current_parent_authenticated = True')>host.indexOf('self.validate_compact_originals(binding,creation,files)'),"Full authentication completes only after original provenance validation");
 const finish=host.slice(host.indexOf("    def finish("),host.indexOf("class BoundedConsole"));
 need(finish.includes('ok = failure is None and self.current_parent_authenticated'),"Export success requires actual complete authentication");
 need(finish.includes('(["selected/"+t["source_path"],"selected/"+t["object_path"]] if ok else [])+["receipts/data-extraction.json"]'),"Failure exports only a truthful diagnostic receipt");
 need(finish.includes('"original_selected_epoch_records"')&&finish.includes('"accepted_selected_byte_records"'),"Original epoch and byte-only reconstruction are distinct");
 need(finish.includes('"recovered_project_records":self.selected_project_records if ok else {}'),"Incomplete candidates never become the recovered pair");
 need(finish.includes('x.RawStageExporter(g,self.out,self.spec["raw_export"])')&&finish.includes('exporter.required(member)'),"Only three explicit original leaves use the unchanged exporter");
 need(!finish.includes("collect_existing"),"No historical stage-tree scan");
 need(S.raw_export.raw_export_max_files===3&&S.raw_export.small_input_bytes>=S.target.object.bytes
   &&S.raw_export.raw_export_chunk_bytes===12288&&S.raw_export.raw_export_wall_seconds===60,"Exact three-file/per-file/chunk/wall bounds");
 const sizes=[S.target.source.bytes,S.target.object.bytes,S.raw_export.receipt_max_bytes];
 const chunks=sizes.map(n=>Math.ceil(n/12288)),b64=sizes.map(n=>Math.floor(n/12288)*16384+4*Math.ceil((n%12288)/3));
 need(chunks[1]===98&&S.target.object.bytes-97*12288===5120&&b64[1]===1596076,"Real object size implies exactly ninety-eight bounded base64 chunks");
 const upper=b64.reduce((a,b)=>a+b,0)+chunks.reduce((a,b)=>a+b,0)*1500+6*2048+1024;
 need(upper<S.raw_export.console_max_bytes,"Conservative original-record framing envelope fits finite two-MiB console cap",{upper_bound:upper,cap:S.raw_export.console_max_bytes});
 need(host.includes("self.bytes+size <= self.maximum")&&host.includes("contextlib.redirect_stdout(console)"),"Console cap is enforced during original export");
 need(exporter.includes("Raw file changed during export")&&exporter.includes("Raw export byte identity differs"),"Exporter authenticates exact raw bytes and unchanged file epoch");
 need(exporter.includes('if path.suffix == ".bin" else self.limits["small_input_bytes"]'),"The .olean receives the actual non-bin per-file bound");
 need(exporter.includes("raw_bytes_not_reserialized")&&decoder.includes('row.raw_bytes_not_reserialized===true'),"Unchanged generic original-byte framing");
 need(I.roles.exporter.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91"
   &&I.roles.gate.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"
   &&I.roles.generic_decoder.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Literal exporter/gate/decoder reused without invocation");
 const collect=host.slice(host.indexOf("def collect("),host.indexOf("def main():"));
 need(collect.includes('"No DATA evidence exists; no receipt is synthesized"')&&collect.includes('"receipts/collection.once.json"'),"Absent or repeated custody is not synthesized");
 need(collect.includes('receipt is not None else None')&&collect.includes('"request_counts_known":request_counts is not None'),"Interrupted request evidence remains unknown");
 need(collect.includes('"INCOMPLETE_DATA_CUSTODY_INVENTORY"')&&collect.includes('"custody_errors":errors'),"Partial custody remains explicit");
 need(collect.includes('"data_pair_authenticated"')&&collect.includes('"three_original_raw_exports_complete"'),"Byte authentication and full LOG export are separate outcomes");
 need(S.output_budget.payload_upper_bound_bytes===634719345+16777216
   &&S.output_budget.archive_envelope_upper_bound_bytes===653202801
   &&S.output_budget.archive_envelope_upper_bound_bytes<S.output_budget.output_archive_cap_bytes,"Concrete finite artifact envelope, not observed future size");
 need(S.limits.minimum_free_bytes_before_intake===3221225472
   &&host.includes('shutil.disk_usage(tmp).free'),"Actual free-space guard before single intake");
 need(S.qualification.unobserved_ilean_cannot_be_synthesized&&S.qualification.recompile_allowed===false,"No reconstruction or accepted-object rebuild authority");
 need(!host.includes("@@")&&!workflow.includes("@@"),"No unresolved source construction placeholders");
 need(I.current_execution===null&&I.current_result===null&&I.current_originals===null,"No fake current data fixture or outcome");

 const correction=json(I.source_correction.body);
 U.assertIdentity(id(I.source_correction.body),I.source_correction.record,"whole missing-import correction");
 need(correction.pair_count===3&&correction.stage_count===4&&correction.position_count===4,"Three-pair/four-span missing-import correction");
 need(I.operations.source_correction_invocations===1,"Exactly one bounded source-correction construction");
 let correctionStages=0;
 for(const p of correction.pairs){
   const before=correction.body_pool[p.before_record.computed_git_blob],after=correction.body_pool[p.after_record.computed_git_blob];
   need(!!before&&!!after,"Complete corrected pair "+p.path);
   U.assertIdentity(id(before.body),p.before_record,"corrected before "+p.path);U.assertIdentity(id(after.body),p.after_record,"corrected after "+p.path);
   let current=before.body;
   for(const s of p.steps){correctionStages++;U.assertIdentity(id(current),s.before_record,"span before");
     need(current.slice(s.offset,s.offset+s.removed.length)===s.removed,"Exact correction operand "+p.path+"/"+s.stage);
     current=current.slice(0,s.offset)+s.inserted+current.slice(s.offset+s.removed.length);
     U.assertIdentity(id(current),s.after_record,"span after");}
   need(current===after.body,"Exact corrected forward body "+p.path);
   for(const s of [...p.steps].reverse()){need(current.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"Exact inverse correction operand "+p.path+"/"+s.stage);
     current=current.slice(0,s.offset)+s.removed+current.slice(s.offset+s.inserted.length);}
   need(current===before.body,"Exact corrected inverse body "+p.path);
 }
 need(correctionStages===4,"All four positioned correction spans");
 const originalController=correction.body_pool[correction.pairs[0].before_record.computed_git_blob].body;
 need(host.replace("import contextlib\nimport hashlib\n","import contextlib\n")===originalController,
   "Only one global hashlib import changes controller logic");
 for(const module of ["ast","contextlib","hashlib","importlib.util","json","os","re","shutil","stat","sys","time","urllib.error","urllib.parse","urllib.request","zipfile"])
   need(host.split("\nimport "+module+"\n").length===2,"Explicit required module import "+module);
 need(host.includes("from pathlib import Path")&&host.includes('NoRedirect = h.expected_record, h.failure_record, h.NoRedirect'),
   "Required path class and read-only redirect helper are defined");
 need(host.includes("digest = hashlib.sha256()")&&/^import hashlib$/m.test(host),
   "Copied download hash call resolves to a defined global module");
 need(I.prior_source_check.status==="PASS_SOURCE_DATA_INVERSE_DATA_ONLY_EXTRACTION_UNRUN"&&I.prior_source_check.check_count===233,
   "Prior source-only pass retained with its missed-import qualification");
 return {schema:"p196-older-high-original-data-author-source-checks-v1",
   status:"PASS_SOURCE_DATA_INVERSE_DATA_ONLY_EXTRACTION_UNRUN",check_count:checks.length,checks,
   selected:{controller:I.roles.controller,spec:I.roles.spec,workflow:I.roles.workflow,inactive:I.roles.inactive},
   target:S.target,parent_artifact:S.parent.artifact,
   source_files:9,source_preflight_files:12,runtime_files:13,inverse:{pairs:13,stages:4,positions:4},
   correction:{pairs:3,stages:4,positions:4,kind:"one missing global import and dependent identity pins"},
   source_checker_invocations_this_task:2,prior_source_check_count:233,
   original_object_chunk_count:98,original_object_base64_characters:1596076,
   max_console_envelope:upper,output_archive_envelope:S.output_budget.archive_envelope_upper_bound_bytes,
   actual_execution:null,actual_originals:null,actual_reader_invocations:0,decoder_invocations:0,native_processes:0,
   provider_original_requests:0,fixture_invocations:0,closed_gate_invocations:0,
   qualification:"Source/data checks and literal interface inspection only. No Python, native, provider, archive, actual reader or decoder executed."};
}
