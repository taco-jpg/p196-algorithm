function buildFreebit55FixedCohorts(input, resources, U) {
  "use strict";
  const need=(c,m)=>{if(!c)throw Error(m);}, project=r=>({bytes:r.bytes??r.size,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432)), rawRecord=s=>({body:s,record:identity(s)}), encode=o=>JSON.stringify(o,null,2)+"\n";
  const rawInput=(h,label)=>{need(h&&typeof h.body==="string",label+" whole body");U.assertIdentity(identity(h.body),h.record,label);return JSON.parse(h.body);};
  need(input.selected&&input.historical,"Complete selected continuation input");
  const manifest=rawInput(input.selected.manifest,"manifest"),closure=rawInput(input.selected.closure,"closure"),transfer=rawInput(input.selected.transfer,"transfer");
  const original=rawInput(input.historical.original_input,"whole original source input"),base=rawInput(input.historical.admission362,"admitted362");
  const copy=rawInput(input.historical.copy239_capsule,"historical239 capsule"),n1=rawInput(input.historical.n1_compile_capsule,"N1 capsule");
  const n1Admission=rawInput(input.historical.n1_admission,"N1 authority"),copyReview=rawInput(input.historical.copy341_review,"copy authority");
  const oldScope=rawInput(input.historical.r95_scope,"R95 scope");
  need(closure.nodes===41&&closure.project_edges===58,"Fixed41/58 closure");
  need(base.accepted_context.objects===34&&base.accepted_context.files===89,"Accepted34/89");
  for(const[name,sha]of [["engine","c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"],["exporter","690777b2d99c3ea6284581dbe5f4f1c423d58e91"],["peer362","2dc466fdf2f93b41a6aae24dd1e85679b87c62e4"],["root711_review","e35b67e4a5a0f11be150a213b04ade7a277074b5"]])need(identity(resources[name].body).computed_git_blob===sha,"Exact resource "+name);
  const common=rawRecord(resources.common.body),audits={
    [transfer.suppliers[0].module]:input.historical.copy239_audit,[transfer.suppliers[1].module]:input.historical.n1_audit,
    [manifest.upstream_pending[0].module]:input.historical.growing_audit,[manifest.upstream_pending[1].module]:input.historical.combined_audit};
  manifest.fixed_endpoints.forEach((r,i)=>{if(i===2)audits[r.module]=input.selected.audit;else{const f=original.files.find(x=>x.git_blob===r.execution_audit.computed_git_blob);need(f,"Fixed audit");audits[r.module]={body:f.body,record:{bytes:f.bytes,sha256:f.sha256,computed_git_blob:f.git_blob}};}});
  const sourceRows={};
  function target(meta) {
    const module=meta.module,body=original.sources[module],au=audits[module];
    need(typeof body==="string","Whole source "+module);U.assertIdentity(identity(body),meta.source,"Source "+module);U.assertIdentity(identity(au.body),au.record,"Audit "+module);
    const blocks=[...au.body.matchAll(/^example\b[\s\S]*?(?=\n(?:example|#check|#print)\b|(?![\s\S]))/gm)].map(r=>r[0].trimEnd()),eps=meta.endpoints??[meta];
    need(blocks.length===eps.length,"Full caller count "+module);
    const statements=eps.map((e,i)=>{
      const name=e.name??e.endpoint??meta.name??meta.qualified_name.split(".").pop(),endpoint=e.qualified_name??module+"."+name;
      const publicHeader=(e.full_header??e.header??meta.full_header).trimEnd(),delimiter=meta.audit_style==="term"?" :=":" := by",at=blocks[i].indexOf(delimiter);
      need(at>=0,"Audit delimiter "+module);
      const fullHeader=blocks[i].slice(0,at),fullCall=blocks[i].slice(at+delimiter.length).replace(/^\n/,"").trimEnd(),tokens=fullCall.trim().split(/\s+/),offset=tokens[0]==="exact"?1:0;
      need(tokens[offset].endsWith(name),"Caller "+module);
      const names=tokens.slice(offset+1),arity=e.arity??meta.arity;
      need(names.length===arity&&body.includes(publicHeader+" := by"),"Public binders "+module);
      return{endpoint,explicit_arguments:arity,argument_names:names,public_header:publicHeader,full_header:fullHeader,header_delimiter:delimiter,full_call:fullCall};
    });
    const stem=module.replaceAll(".","/"),rec=project(identity(body)),imports=[...body.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    const row={module,...rec,source:{...rec,path:"sources/"+stem+".lean",imports},audit:{...project(au.record),path:"audits/"+module.split(".").pop()+".full.lean"},imports,context_source:stem+".lean",context_object:stem+".olean",context_audit:"Freebit55Audits/"+module.split(".").pop()+".full.lean",source_axiom_endpoints:statements.map(s=>s.endpoint),endpoints:statements.map(s=>s.endpoint),full_statements:statements};
    sourceRows[module]={body,record:identity(body),row,audit:au};return row;
  }
  const rows={suppliers:transfer.suppliers.map(target),upstream31:manifest.upstream_pending.map(target),fixed55:manifest.fixed_endpoints.map(target)};
  const baseContext=Object.fromEntries(Object.entries(base.accepted_context_records).map(([p,r])=>[p,project(r)]));need(Object.keys(baseContext).length===89,"Base context");
  const capsuleMembers={};
  for(const[key,cap]of [["historical239",copy],["n1_runtime36",n1]]){
    const fs=key==="historical239"?Object.entries(cap.files).map(([path,v])=>({path,encoded:v.base64,record:v.record})):cap.files.map(v=>({path:v.path,encoded:v.content,record:v.identity})),records={};
    for(const f of fs){const id=U.rawIdentity(U.decodeCanonicalBase64(f.encoded));need(id.bytes===f.record.bytes&&id.sha256===f.record.sha256,"Capsule bytes "+f.path);const git=f.record.git_blob??f.record.computed_git_blob;need(!git||id.computed_git_blob===git,"Capsule Git "+f.path);need(!records[f.path],"Duplicate");records[f.path]=project(id);}
    capsuleMembers[key]=records;
  }
  need(Object.keys(capsuleMembers.historical239).length===10&&Object.keys(capsuleMembers.n1_runtime36).length===14,"Complete capsules");
  const supplierRecords={};
  for(let i=0;i<2;i++){
    const prior=transfer.suppliers[i],row=rows.suppliers[i],name=i===0?"historical239":"n1_runtime36",obj=prior.binary_records.find(x=>x.path.endsWith(".olean")),il=prior.binary_records.find(x=>x.path.endsWith(".ilean"));
    need(obj&&il,"Original object pair");
    supplierRecords[row.module]={name,capsule_path:"suppliers/"+name+".capsule.original.json",capsule_record:project(input.historical[i===0?"copy239_capsule":"n1_compile_capsule"].record),authority_path:"suppliers/"+name+".authority.original.json",authority_record:project(input.historical[i===0?"copy341_review":"n1_admission"].record),authority_status:i===0?copyReview.status:n1Admission.status,prior_run:i===0?null:n1.run_id,capsule_members:capsuleMembers[name],object_member:obj.path,ilean_member:il.path,source_member:i===0?"lean/"+row.context_source:null,object:project(obj),ilean:project(il),historical_key:i===0?prior.original_key:null,historical_foundation:i===0?prior.historical_foundation:prior.prior_foundation,foundation_object_equal:i===0?prior.historical_foundation_matches_r95_bytes_and_sha256:prior.object_foundation_same,source_compile:false,automatic_rebuild:false,current_transfer_acceptance:null,prior_proof_authority:prior.prior_authority};
  }
  const counts={
    suppliers:{modules:2,endpoints:4,arguments:35,stages:4,initial_objects:36,initial_files:97,final_objects:36,final_files:97,source_compiles:0,new_mathematical_credit:0,prior:[]},
    upstream31:{modules:2,endpoints:2,arguments:31,stages:6,initial_objects:36,initial_files:101,final_objects:38,final_files:103,source_compiles:2,new_mathematical_credit:2,prior:["suppliers"]},
    fixed55:{modules:3,endpoints:3,arguments:55,stages:9,initial_objects:38,initial_files:109,final_objects:41,final_files:112,source_compiles:3,new_mathematical_credit:3,prior:["suppliers","upstream31"]}};
  const files={},add=(p,b)=>{need(!files[p],"Duplicate output "+p);files[p]=rawRecord(b);};
  add("cohort_runtime.py",common.body);add("helpers/standalone_gate.py",resources.engine.body);add("helpers/export_stage_bytes.py",resources.exporter.body);
  add("authority/actual362-root-admission.original.json",input.historical.admission362.body);add("authority/actual362-peer-review.original.json",resources.peer362.body);add("authority/Root711Review.original.json",resources.root711_review.body);
  add("suppliers/historical239.capsule.original.json",input.historical.copy239_capsule.body);add("suppliers/historical239.authority.original.json",input.historical.copy341_review.body);
  add("suppliers/n1_runtime36.capsule.original.json",input.historical.n1_compile_capsule.body);add("suppliers/n1_runtime36.authority.original.json",input.historical.n1_admission.body);
  for(const{body,row,audit}of Object.values(sourceRows)){add(row.source.path,body);add(row.audit.path,audit.body);}
  const scopes={},bindings={},rawSets={};
  for(const mode of Object.keys(counts)){
    const prior={};for(const name of counts[mode].prior)prior[name]={acceptance_path:"prior-cohorts/"+name+"/acceptance.original.json",root_admission_path:"prior-cohorts/"+name+"/root-admission.original.json",independent_review_path:"prior-cohorts/"+name+"/independent-review.original.json",context_path:"prior-cohorts/"+name+"/context",targets:rows[name]};
    const scope={schema:"p196-freebit55-fixed-cohort-scope-v1",state:"INACTIVE_SOURCE_ONLY",cohort:mode,repository:"taco-jpg/p196-algorithm",scope_filename:mode+".scope.json",counts:counts[mode],targets:rows[mode],infrastructure:[],prior_cohorts:prior,base_context:baseContext,
      base_authority:{root_record:project(input.historical.admission362.record),peer_record:project(base.independent_review),schema:base.schema,status:base.status,execution:base.execution},
      paths:{base_context:"base362/context",base_root_admission:"authority/actual362-root-admission.original.json",base_independent_review:"authority/actual362-peer-review.original.json",input_custody:"root-current-input-custody.original.json"},
      helpers:[{path:"cohort_runtime.py",record:project(common.record)},{path:"helpers/standalone_gate.py",record:project(identity(resources.engine.body))},{path:"helpers/export_stage_bytes.py",record:project(identity(resources.exporter.body))}],
      runtime:transfer.target_runtime,target_foundation:transfer.target_foundation,allowed_axioms:["propext","Classical.choice","Quot.sound"],
      limits:{...oldScope.limits,carrier_max_bytes:16*1024**3},exporter_limits:{...oldScope.exporter_limits,raw_export_max_files:128},
      native_group_caps:{wall_seconds:1200,cpu_seconds:1200},native_prior_debits:{wall_seconds:0,cpu_seconds:0},supplier_records:supplierRecords,automatic_supplier_rebuild:false,provider_requests_by_component:0,canonical_ledger_written:false,
      future_full34_authority:null,future_full93_authority:null,future_current_execution:null,future_carrier_authority:null,
      proof_scope:{fixed55_sources_unchanged:true,accepted_source_compiles:0,supplier_transfer_new_mathematical_credit:0,
        physical_target_row:"v = orbit196(t-21), head[10,4+9a,7+9b,4,9,18,9]",distinct_predecessor_row:"u = orbit196(t-22); v head is never asserted on u",
        closure_record:input.selected.closure.record,original_source_packet:"0eff94719ea1b4fd85bdd51f3268e5d298aca0f1",prior_source_review:"e35b67e4a5a0f11be150a213b04ade7a277074b5",prior_source_review_index:"0551988e74915170b97d218f18de9d14660fa40d",old643_83_711_suites_reexecuted:false,N2_N3_owner370_expansion:false}};
    const scopeRaw=encode(scope),scopeRecord=identity(scopeRaw);
    const wrapper=`#!/usr/bin/env python3\n"""Inactive fixed ${mode} entry; full local binding is mandatory."""\nfrom pathlib import Path\nimport hashlib\nimport importlib.util\nimport stat\nimport sys\nsys.dont_write_bytecode = True\nHERE = Path(__file__).resolve().parent\nEXPECTED = ${JSON.stringify(project(common.record))}\npath = HERE / "cohort_runtime.py"\nfor item in reversed([path.parent, *path.parent.parents]):\n    if not item.is_dir() or item.is_symlink():\n        raise RuntimeError("Unsafe cohort helper parent")\nbefore = path.lstat()\nif not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != EXPECTED["bytes"]:\n    raise RuntimeError("Wrong cohort helper size/type")\nraw = path.read_bytes()\nactual = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(raw))+"\\0").encode()+raw).hexdigest()}\nafter = path.lstat()\nif actual != EXPECTED or (before.st_dev,before.st_ino,before.st_mode,before.st_size,before.st_mtime_ns,before.st_ctime_ns,before.st_nlink) != (after.st_dev,after.st_ino,after.st_mode,after.st_size,after.st_mtime_ns,after.st_ctime_ns,after.st_nlink):\n    raise RuntimeError("Cohort helper changed")\nspec = importlib.util.spec_from_file_location("p196_freebit55_fixed_runtime",path)\nmodule = importlib.util.module_from_spec(spec)\nexec(compile(raw,str(path),"exec"),module.__dict__)\nif __name__ == "__main__":\n    raise SystemExit(module.main(${JSON.stringify(mode)},${JSON.stringify(mode+".scope.json")},${JSON.stringify(project(scopeRecord))},${JSON.stringify(mode+".py")}))\n`;
    const binding={schema:"p196-freebit55-fixed-cohort-run-binding-v1",state:"INACTIVE_NO_CURRENT_EXECUTION_OR_CARRIER",cohort:mode,supplier_mode:"RESTORE_ONLY_NO_RECOMPILE",controller_record:project(identity(wrapper)),scope_record:project(scopeRecord),source_commit:null,base_commit:null,run_id:null,job_id:null,attempt:null,root_input_review:null,current_host_source_review:null,input_root:null,runtime_root:null,whole_current_carrier_custody:null,current_carrier_record:null,input_custody_record:null,prior_cohorts:Object.fromEntries(counts[mode].prior.map(x=>[x,null])),future_full34_authority:null,future_full93_authority:null,provider_requests_by_component:0,accepted_dependency_native_runs:0};
    scopes[mode]=scope;bindings[mode]=binding;add(mode+".scope.json",scopeRaw);add(mode+".py",wrapper);add(mode+".binding.inactive.json",encode(binding));
    const members=[];for(const phase of["before-native","after-native"]){members.push("compiler-"+phase+".json");for(const leaf of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/compiler-"+phase+"/"+leaf);}
    let number=0;for(const row of rows[mode])for(const kind of(mode==="suppliers"?["replay","audit"]:["compile","replay","audit"])){const n=String(++number).padStart(2,"0")+"-"+kind;for(const leaf of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+leaf);members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
    members.push("freebit-parent-validation.json","freebit-cohort-acceptance.json","attempt-result.json");need(new Set(members).size===members.length,"Unique originals");
    rawSets[mode]={success_native_raw_members:members,success_count:members.length,current_binding_originals_are_separate:true,actual_chunk_counts:null,actual_empty_counts:null,actual_object_sizes:null};
  }
  return{schema:"p196-freebit55-three-fixed-cohorts-source-construction-v1",status:"SOURCE_ONLY_INACTIVE_NO_NATIVE_OR_TRANSFER_ACCEPTANCE",files,rows,scopes,bindings,raw_sets:rawSets,counts,proof_sources_and_selected_audits_unchanged:true,base_authority:input.historical.admission362.record,current_carrier:null,current_execution:null,future_full34_authority:null,future_full93_authority:null,operations:{provider_requests:0,native_invocations:0,python_invocations:0,old_suite_reruns:0}};
}
