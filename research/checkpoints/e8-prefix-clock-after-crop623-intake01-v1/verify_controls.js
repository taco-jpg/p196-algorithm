function verify(input,H,G){
 const checks=[];const ck=(name,ok,detail)=>{if(!ok)throw Error(name);checks.push({check:name,result:"PASS",detail});};
 const equal=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const T=k=>{const p=input.inputs[k],t=input.bodies[p.git_blob];ck("full input "+k,typeof t==="string"&&equal(G.textPin(t),p),p);return t;};
 const J=k=>JSON.parse(T(k));
 const inv=J("inverse"),outer=J("outer"),plan=J("result_plan"),native=J("native_plan"),master=J("native_master"),target=J("native_target"),adopt=J("prefix_adoption");
 const crop=J("crop_map"),req=J("complete_required"),pub=J("original_publication"),directory=J("directory"),parts=J("original_data_parts"),checkout=J("checkout"),api=J("api"),deps=J("dependencies");
 const wrapper=T("wrapper"),assembler=T("assembler"),workflow=T("workflow");
 for(const d of inv.derivations){
   let text=T("baseline_"+d.role);
   if(d.kind==="JSON_ROOTS"){
     let obj=JSON.parse(text);for(const g of d.groups){ck(d.role+" original JSON root "+g.key,equal(obj[g.key],g.old),g.key);obj[g.key]=g.new;}
     ck(d.role+" complete JSON forward",equal(obj,J(d.role)),d.current);
     for(const g of [...d.groups].reverse())obj[g.key]=g.old;
     ck(d.role+" complete JSON inverse",equal(obj,JSON.parse(text)),d.baseline);continue;
   }
   ck(d.role+" baseline identity",equal(G.textPin(text),d.baseline),d.baseline);
   for(const g of d.groups){
     ck(d.role+" before "+g.label,equal(G.textPin(text),g.before),g.before);
     ck(d.role+" disclosed occurrence count "+g.label,g.old_offsets.length===g.new_offsets.length&&g.old_offsets.length===g.count,g.count);
     for(const at of [...g.old_offsets].reverse()){ck(d.role+" old span "+g.label+" "+at,text.slice(at,at+g.old.length)===g.old,{offset:at});text=text.slice(0,at)+g.new+text.slice(at+g.old.length);}
     ck(d.role+" after "+g.label,equal(G.textPin(text),g.after),g.after);
   }
   ck(d.role+" complete forward",text===T(d.role),d.current);
   for(const g of [...d.groups].reverse())for(const at of [...g.new_offsets].reverse()){ck(d.role+" reverse span "+g.label+" "+at,text.slice(at,at+g.new.length)===g.new,{offset:at});text=text.slice(0,at)+g.old+text.slice(at+g.new.length);}
   ck(d.role+" complete reverse",text===T("baseline_"+d.role),d.baseline);
 }
 const spans=t=>[...t.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map((m,i,arr)=>{let end=arr[i+1]?.index??t.length;const q=t.slice(m.index,end).indexOf("\nif __name__");if(q>=0)end=m.index+q;return{name:m[1],start:m.index,end,text:t.slice(m.index,end).trimEnd()};});
 for(const report of api.full_changed_and_unchanged_functions){
   const old=spans(T("baseline_"+report.role)),now=spans(T(report.role));
   ck(report.role+" full function order",equal(old.map(x=>x.name),now.map(x=>x.name)),old.map(x=>x.name));
   for(let i=0;i<old.length;i++){const x=report.spans[i];ck(report.role+" whole baseline function "+x.name,old[i].text===x.baseline.text&&equal(G.textPin(old[i].text),{git_blob:x.baseline.git_blob,sha256:x.baseline.sha256,bytes:x.baseline.bytes}),x.baseline.git_blob);ck(report.role+" whole current function "+x.name,now[i].text===x.current.text&&equal(G.textPin(now[i].text),{git_blob:x.current.git_blob,sha256:x.current.sha256,bytes:x.current.bytes}),x.current.git_blob);ck(report.role+" unchanged classification "+x.name,x.unchanged===(old[i].text===now[i].text),x.unchanged);}
   ck(report.role+" unchanged count",report.unchanged===old.filter((x,i)=>x.text===now[i].text).length,report.unchanged);
 }
 for(const h of api.full_unchanged_helper_functions){const t=input.bodies[h.pin.git_blob];ck("whole unchanged helper "+h.role,typeof t==="string"&&equal(G.textPin(t),h.pin),h.pin);const actual=spans(t);ck("helper declaration count "+h.role,actual.length===h.complete_functions.length,actual.length);for(let i=0;i<actual.length;i++)ck("helper exact declaration "+h.role+" "+actual[i].name,equal(actual[i],Object.fromEntries(Object.entries(h.complete_functions[i]).filter(([k])=>k!=="pin")))&&equal(G.textPin(actual[i].text),h.complete_functions[i].pin),h.complete_functions[i].pin);}
 ck("one accepted target",adopt.status==="ACCEPTED_EXACT_ONE_MODULE_ONE_ENDPOINT"&&adopt.accepted_module_count===1&&adopt.accepted_endpoint_count===1,adopt.module);
 ck("exact accepted target source",equal(G.textPin(T("accepted_source")),adopt.source),adopt.source);
 ck("exact accepted public type",T("accepted_source").includes(adopt.exact_public_type),adopt.exact_type_pin);
 ck("exact original target",target.status==="passed"&&target.module===adopt.module&&equal(master.targets[adopt.module],target)&&equal(G.textPin(T("native_target")),adopt.target_receipt),adopt.target_receipt);
 ck("master remains complete successful one-target batch",master.status==="passed"&&master.proof_gate_status==="passed"&&equal(master.completed_targets,[adopt.module])&&equal(native.target_order,[adopt.module]),native.target_counts);
 ck("exact original runtime/compiler",master.compiler_sha256===adopt.compiler_sha256&&master.checker_sha256===adopt.checker_sha256&&master.checker_commit===adopt.checker_commit,plan.runtime);
 ck("strict/replay/audit existing success",["build","replay","endpoint_audit"].every(k=>target[k].exit_code===0&&target[k].wall_timeout===false),["0","0","0"]);
 ck("same exact accepted object",target.object_sha256===adopt.object.sha256&&target.object_unchanged&&target.strict_object_and_replayed_object_identical&&adopt.strict_object_and_replayed_object_identical,adopt.object);
 ck("standard exact axioms",equal(target.axioms,adopt.standard_axioms),adopt.standard_axioms);
 ck("parent cardinality",Object.keys(crop).length===623&&Object.keys(master.verified_import_bindings).length===623,623);
 for(const [name,rec] of Object.entries(crop))ck("whole parent record "+name,equal(rec,master.verified_import_bindings[name]),{source_sha256:rec.source_sha256,object_sha256:rec.object_sha256});
 ck("target disjoint from old map",!crop[adopt.module],adopt.module);
 const closed=new Set(),tc=new Set();function visit(n){if(!n.startsWith("P196.")){tc.add(n);return;}if(closed.has(n))return;ck("dependency exists "+n,!!crop[n],n);closed.add(n);for(const i of crop[n].imports)visit(i);}for(const i of native.modules[adopt.module].imports)visit(i);
 ck("exact101 transitive closure",closed.size===101&&equal([...closed].sort(),req.records.map(x=>x.module).sort())&&equal([...closed].sort(),deps.transitive_closure),101);
 ck("unshadowed toolchain",equal([...tc].sort(),["Lean.PrivateName","Std"])&&[...tc].every(x=>!crop[x]),[...tc]);
 const originals=pub.files.slice(0,1950),byPath=new Map(originals.map(x=>[x.path,x]));
 for(const x of req.records){ck("required complete record "+x.module,equal(x.complete_accepted_record,crop[x.module]),x.module);for(const k of ["source_original","object_original"]){const y=x[k],r=byPath.get(y.path);ck("required original carrier "+x.module+" "+k,!!r&&r.git_blob_sha===y.git_blob_sha&&r.sha256===y.sha256&&r.bytes===y.bytes,{path:y.path,git_blob:y.git_blob_sha});}}
 const packer=J("native_packer_receipt"),artifact=J("transport"),gate=J("native_gate_manifest"),context=J("native_context");
 const derived={...packer.outer_zip,gate_prefix:"gate",gate_manifest:"gate/artifact_files.json",gate_manifest_sha256:packer.expected_gate_manifest_sha256,gate_manifest_entries:Object.keys(gate).length,execution_sha256:packer.expected_execution_sha256,source_plan_sha256:master.source_plan_sha256,master_status:master.status,source_commit:master.source_commit,baseline_intake_prefix:null,baseline_intake_receipt_sha256:native.native_input.intake_receipt_sha256,baseline_modules_sha256:native.native_input.modules_sha256,baseline_pair_count:native.native_input.pairs,accepted_target_order:master.completed_targets,accepted_targets:{[adopt.module]:{source_sha256:target.source_sha256,object_sha256:target.object_sha256,receipt_sha256:gate["target-0.json"]}},accepted_pair_count:native.native_input.pairs+master.completed_targets.length,execution_mode:"native",native_run_id:master.native_run_id,source_tree:master.source_tree,native_context_sha256:master.native_context_sha256,baseline_source_plan_sha256:native.native_input.source_plan_sha256,native_source_packet:packer.native_source_packet};
 const raw=JSON.stringify(derived,null,2)+"\n";
 ck("exact transport reconstruction all2123 bytes",raw===T("transport")&&G.textPin(raw).bytes===packer.transport_artifact.bytes&&G.textPin(raw).sha256===packer.transport_artifact.sha256,packer.transport_artifact);
 let crc=0xffffffff;for(const b of H.utf8(raw)){crc^=b;for(let i=0;i<8;i++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;
 const obs=directory.historical_first_collector_directory_observation,origobs=pub.archive_directories.find(x=>x.artifact_id===18006919212);
 ck("whole original directory verbatim",equal(obs,origobs),{count:obs.member_count,expanded:obs.expanded_bytes});
 ck("transport CRC matches original directory",crc===obs.members.find(x=>x.name==="result_packet/transport_artifact.json").crc32,crc);
 ck("complete transport copied into result plan",equal(plan.transport_artifact,artifact),G.textPin(raw));
 ck("native context source binding",context.source_commit===outer.source.commit&&context.source_tree===outer.source.tree&&context.source_plan_sha256===outer.source.proof_plan_sha256&&context.source_bundle_sha256===outer.source.bundle.sha256,outer.source);
 ck("exact source plan body",G.textPin(T("native_plan")).sha256===outer.source.proof_plan_sha256&&G.textPin(T("native_plan")).bytes===outer.source.proof_plan_bytes,outer.source);
 const names=new Set();let expanded=0,max=0;
 for(const row of obs.members){const parts=row.name.replace(/\/$/,"").split("/"),mode=parseInt(row.original_zip_mode.slice(2),8);ck("archive member "+row.name,!names.has(row.name)&&!row.name.startsWith("/")&&!row.name.includes("\\")&&!row.name.includes("\0")&&parts.every(x=>x!==""&&x!=="."&&x!=="..")&&Number.isInteger(row.bytes)&&row.bytes>=0&&(row.directory?((mode&61440)===16384&&row.bytes===0):((mode&61440)===32768&&row.bytes<=64*1024**2)),{bytes:row.bytes,mode:row.original_zip_mode});names.add(row.name);expanded+=row.bytes;if(!row.directory)max=Math.max(max,row.bytes);}
 ck("all actual archive counts",obs.members.length===1922&&expanded===298312428&&max===39635184&&expanded<=512*1024**2,obs.member_count);
 ck("all assembler count occurrences corrected",!assembler.includes("1967")&&!assembler.includes("297670069")&&(assembler.match(/\b1922\b/g)||[]).length===3&&(assembler.match(/\b298312428\b/g)||[]).length===3,{members:1922,expanded:298312428});
 ck("original parts exact authority",parts.parts.length===27&&parts.archive_bytes===113072618&&parts.archive_sha256==="36d9ccee78f8ade60910ccacfc02c5e98f041ccb97577d833988174e0e8816b7"&&parts.artifact_id===18006919212&&parts.recompression===false,27);
 for(let i=0;i<parts.parts.length;i++){const x=parts.parts[i],r=byPath.get(x.path);ck("part "+i,x.offset===i*4194304&&x.bytes===Math.min(4194304,parts.archive_bytes-x.offset)&&!!r&&r.git_blob_sha===x.git_blob_sha&&r.bytes===x.bytes&&r.sha256===x.sha256,{path:x.path,git_blob:x.git_blob_sha});}
 const sparse=workflow.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode: false")[0].split("\n").filter(x=>x.trim()).map(x=>x.trim().slice(1));
 ck("complete118 checkout paths",sparse.length===118&&new Set(sparse).size===118&&equal(sparse,checkout.paths),118);
 for(const path of sparse)ck("checkout bound "+path,!!checkout.bindings[path],checkout.bindings[path].pin||{git_blob:checkout.bindings[path].git_blob,bytes:checkout.bindings[path].bytes});
 for(const d of checkout.runtime_descriptors){ck("runtime descriptor exact shape "+d.path,equal(Object.keys(d).sort(),["bytes","path","sha256"])&&Number.isInteger(d.bytes)&&d.bytes>=0,d);ck("runtime descriptor selected "+d.path,sparse.includes(d.path),d.path);}
 ck("generated outputs excluded from sparse",checkout.generated_not_sparse_selected.every(x=>!sparse.includes(x.path)),checkout.generated_not_sparse_selected);
 ck("bundle explicit direct alias",outer.source.bundle.path===input.config.controls+"/assets/prefix_clock_native_source.bundle"&&checkout.bindings[outer.source.bundle.path].pin.git_blob==="6bf7dd9b32ef3ec2a2296856a0e46740c8c1a2c3",outer.source.bundle);
 ck("uncreated metadata not selected",!sparse.some(x=>/43b452b3|8c5b2c800|original_output\/result_packet\/transport_artifact\.json/.test(x)),true);
 ck("original parent equals current accepted tuple",equal(outer.accepted_parent,native.native_input)&&equal(outer.accepted_parent,J("baseline_outer").accepted_parent),outer.accepted_parent);
 ck("resource and storage invariance",equal(outer.limits,J("baseline_outer").limits)&&equal(plan.limits,J("baseline_result_plan").limits)&&equal(plan.storage,J("baseline_result_plan").storage),outer.limits);
 ck("workflow timeouts invariant",equal([...workflow.matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1]),[...T("baseline_workflow").matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1])),true);
 ck("pinned Actions invariant",equal([...workflow.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]),[...T("baseline_workflow").matchAll(/uses: ([^\n]+)/g)].map(x=>x[1])),true);
 ck("passed target check and no failed successor",wrapper.includes('proof_basis/target-0.json')&&!wrapper.includes('proof_basis/target-1.json')&&wrapper.includes('read_json(passed)["status"] == "passed"'),true);
 ck("all future actuals null",deps.future.actual_input_map624===null&&deps.future.actual_intake_receipt===null&&deps.future.actual_transport===null, deps.future);
 return {schema:"p196.e8.prefix-clock-crop624.author-static-checks.v1",status:"PASS_STATIC_CONTROLS_ONLY_NO_RUNTIME",check_count:checks.length,checks,actions:{runtime:0,compiler:0,replay:0,originals:0,opaque_reads:0,refs:0}};
}
