function reviewRestorationComponent(I,U,P){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s)),J=f=>JSON.parse(f.content);
 const old=P(I.baseline.content),now=P(I.restorer.content),delta=J(I.delta),contract=J(I.contract),desc=J(I.descriptor);
 const get=(rs,n)=>{const r=rs.find(x=>x.name===n);if(!r)throw Error("Missing Python region "+n);return r.body;};
 ok("actual baseline original Git binding",I.baseline.sha===delta.baseline.git_blob&&delta.baseline.commit==="75f80e16dc7321add4546049c7dbf666fce9ce21");
 ok("current restorer exact contract pin",bytes(I.restorer.content).length===contract.restorer.bytes&&hash(I.restorer.content)===contract.restorer.sha256&&I.restorer.sha===contract.restorer.git_blob);
 ok("current descriptor exact contract pin",bytes(I.descriptor.content).length===contract.descriptor.bytes&&hash(I.descriptor.content)===contract.descriptor.sha256&&I.descriptor.sha===contract.descriptor.git_blob);
 ok("six explicit Python functions only",eq(now.map(x=>x.name),["fetch_commit","bound_origin","checked_member","stored_original_members","restore_additional_module","restore"]));
 for(const n of delta.exact_reused_functions)ok("exact reused function "+n,get(old,n)===get(now,n));
 const before=get(old,delta.changed_function),after=get(now,delta.changed_function);let f=before;
 for(const d of delta.ordered_substitutions){ok("exact forward substitution count "+d.id,f.split(d.before).length-1===d.occurrences);f=f.replaceAll(d.before,d.after);}
 ok("whole accepted validator forward exact",f===after);let b=after;
 for(const d of delta.ordered_substitutions.slice().reverse()){ok("exact inverse substitution count "+d.id,b.split(d.after).length-1===d.occurrences);b=b.replaceAll(d.after,d.before);}
 ok("whole accepted validator inverse exact",b===before);
 ok("new code limited to two declared adapters",eq(delta.new_functions,["stored_original_members","restore"]));
 ok("fixed six full11 and five old scope",eq(contract.scope_counts,{new_modules:6,full_endpoints:11,native_stages:18,old_modules:5}));
 ok("descriptor zero new proof/intake/original actions",desc.new_original_acquisitions===0&&desc.new_intake_invocations===0&&desc.new_proof_commands===0&&desc.whole_archive_reconstruction===false);
 ok("fixed four-module restoration order",eq(desc.selected_modules,contract.fixed_old_order.slice(1))&&desc.modules.length===4);
 const known=new Set([contract.fixed_old_order[0]]),grafts=new Map();
 for(const spec of desc.modules){
  const m=spec.expected.module;
  ok("original fixed expected identity "+m,spec.expected.run_id===spec.original.run_id&&spec.expected.source_commit===spec.original.head_sha&&spec.expected.run_attempt===1&&spec.original.run_attempt===1);
  ok("topological original imports "+m,!known.has(m)&&spec.expected.imports.every(x=>known.has(x)));known.add(m);
  const parsed={};
  for(const role of ["intake_review","file_manifest","transport_receipt"]){
   const pin=spec[role],key=pin.commit+":"+pin.path,file=I.evidence[key],raw=bytes(file.content);
   ok("actual genuine "+role+" pin "+m,raw.length===pin.bytes&&hash(file.content)===pin.sha256&&file.sha===pin.git_blob);
   parsed[role]=J(file);const prior=grafts.get(pin.local_file);ok("unambiguous evidence graft "+pin.local_file,!prior||eq(prior,pin));grafts.set(pin.local_file,pin);
  }
  const report=parsed.intake_review,manifest=parsed.file_manifest,transport=parsed.transport_receipt;
  ok("genuine completed prior intake "+m,report.checks_failed===0&&eq(report.blockers,[]));
  for(const assertion of spec.intake_assertions){let value=report;for(const key of assertion.path)value=value[key];ok("actual intake assertion "+m+" "+assertion.path.join("."),eq(value,assertion.value));}
  for(const [role,value]of [["manifest",manifest],["transport",transport]]){
   ok("actual "+role+" original/archive binding "+m,eq(value.original,spec.original)&&value.original_archive_bytes===spec.archive.bytes&&value.original_archive_sha256===spec.archive.sha256&&value.computed_original_zip_git_blob===spec.archive.computed_git_blob&&value.original_zip_git_blob===null&&value.original_zip_path===null&&eq(value.original_artifact_acquisitions,spec.archive.original_artifact_acquisitions));
  }
  ok("completed transport and genuine carrier "+m,transport.status==="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"&&transport.all_original_bytes_preserved===true&&transport.all_original_member_crc_and_manifest_pins_verified===true&&transport.original_zip_verified===true&&transport.proof_native_commands===0&&transport.carrier_prefix===spec.carrier.prefix&&!spec.archive.whole_blob_stored);
  const names=new Set();
  for(const item of spec.members){
   const saved=manifest.files["members/"+item.member];
   ok("saved exact member "+m+" "+item.member,!names.has(item.member)&&!item.member.startsWith("/")&&!item.member.split("/").includes("..")&&item.commit===spec.carrier.commit&&item.path===spec.carrier.prefix+"/members/"+item.member&&saved.role==="unchanged-original-zip-member"&&["bytes","sha256","git_blob"].every(k=>item[k]===saved[k]));names.add(item.member);
   const prior=grafts.get(item.local_file);ok("unambiguous member graft "+item.local_file,!prior||eq(prior,item));grafts.set(item.local_file,item);
  }
  for(const role of ["source_member","object","audit_member","accepted_module","manifest","dependency_context","run_identity","native_result"]){const pin=spec[role];ok("required original "+role+" "+m,names.has(pin.member)&&spec.members.some(x=>x.member===pin.member&&["bytes","sha256","git_blob"].every(k=>x[k]===pin[k])));}
  for(const role of ["stage_receipts","stage_started","stage_logs"])ok("three original "+role+" "+m,spec[role].length===3&&spec[role].every(p=>names.has(p.member)));
  ok("original source audit object paired "+m,spec.source_member.bytes===spec.expected.source.bytes&&spec.source_member.sha256===spec.expected.source.sha256&&spec.source_member.git_blob===spec.expected.source.git_blob&&spec.audit_member.bytes===spec.expected.audit.bytes&&spec.audit_member.sha256===spec.expected.audit.sha256&&spec.audit_member.git_blob===spec.expected.audit.git_blob&&spec.trace===null&&spec.canonical_replay_key===null);
 }
 ok("exact 76 immutable metadata/member graft pins",grafts.size===76);
 const reader=get(now,"stored_original_members"),wrapper=get(now,"restore");
 const requiredReader=['report["checks_failed"]==0','spec["intake_assertions"]','inventory["files"]["members/"+name]','saved["role"]=="unchanged-original-zip-member"','item["commit"]==spec["carrier"]["commit"]','bodies[name]=bound_origin(item)','original=={"bytes":item["bytes"],"sha256":item["sha256"]}'];
 for(const needle of requiredReader)ok("new reader guard "+needle,reader.includes(needle));
 const requiredWrapper=['assert set(old)=={FOUNDATION}','assert descriptor["selected_modules"]==ADDITIONAL_MODULES','assert [s["expected"]["module"] for s in specs]==ADDITIONAL_MODULES','item=restore_additional_module(spec,closure,old)','assert module not in old and item["module"]==module','assert set(old)=={FOUNDATION,*ADDITIONAL_MODULES}'];
 for(const needle of requiredWrapper)ok("new wrapper guard "+needle,wrapper.includes(needle));
 ok("new adapters contain no proof/subprocess/archive action",!/(subprocess\.|os\.system|ZipFile|tarfile\.|\/actions\/artifacts\/|urllib\.|exec\(|eval\()/g.test(reader+wrapper));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-root95-affine-original-restoration-component-review-v1",status:failures.length?"BLOCKED":"PASS_COMPONENT_ONLY",reviewed_commit:I.commit,scope:"Genuine static inspection of new restoration adapter and exact accepted validator reuse; not final gate approval.",original196_status:"UNDECIDED",full_gate_control_approval:false,restorer:contract.restorer,descriptor:contract.descriptor,baseline:delta.baseline,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(x=>x.name),old_modules:contract.fixed_old_order,immutable_graft_count:grafts.size,old_native_commands:0,new_intake_invocations:0,original_endpoint_calls:0,binary_payload_reads:0};
}

