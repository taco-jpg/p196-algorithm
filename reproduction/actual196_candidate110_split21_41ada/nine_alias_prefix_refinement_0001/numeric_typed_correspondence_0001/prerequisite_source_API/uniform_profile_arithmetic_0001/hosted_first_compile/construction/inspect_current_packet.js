function inspectUniformProfileArithmeticPacket(s,donor,e,H){
 const checks=[],f=s.files,o=s.objects,c=s.config,root="/workspace/scratch/41adaf5a294f";
 const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const same=(a,b)=>canonical(a)===canonical(b);
 const brief=v=>{const raw=canonical(v);return raw&&raw.length>1200?{canonical_identity:H.pinText(raw),value_omitted_for_size:true}:v;};
 function test(name,actual,expected){checks.push({name,pass:same(actual,expected),actual:brief(actual),expected:brief(expected)});}
 const codeHas=(path,label,text)=>test("source."+path+"."+label,f[path].raw.includes(text),true);
 const pin=p=>f[p].pin,J=p=>o[p]||JSON.parse(f[p].raw),plan=J("plan.json");
 for(const [path,v]of Object.entries(f))if(v.raw!==null&&!v.existing_blob)test("new_raw_identity."+path,H.pinText(v.raw),v.pin);
 for(const d of s.derivations){
  let current=donor[d.path].raw;
  test("derivative."+d.path+".donor",H.pinText(current),d.donor);
  for(let i=0;i<d.operations.length;i++){
   const op=d.operations[i],parts=current.split(op.from);
   test("derivative."+d.path+"."+i+".count",parts.length-1,op.count);
   test("derivative."+d.path+"."+i+".before",H.pinText(current),op.before);
   const next=parts.join(op.to);test("derivative."+d.path+"."+i+".after",H.pinText(next),op.after);
   let inverse=next;
   for(let j=op.result_offsets.length-1;j>=0;j--){const at=op.result_offsets[j];test("derivative."+d.path+"."+i+".offset."+j,inverse.slice(at,at+op.to.length),op.to);inverse=inverse.slice(0,at)+op.from+inverse.slice(at+op.to.length);}
   test("derivative."+d.path+"."+i+".inverse",inverse===current,true);current=next;
  }
  test("derivative."+d.path+".exact_result",current===f[d.path].raw,true);
 }
 test("derivative.count",s.derivations.length,10);test("helper.unchanged",pin("official/replay_owned_module.py"),donor["official/replay_owned_module.py"].pin);
 const req=J("requirements.json"),inv=J("compile_source/harness/import_inventory.json"),srcInv=J("reference/accepted_source_inventory.json"),imports=J("accepted_imports.json"),inputs=J("compile_source/harness/execution_inputs.json"),contract=J("compile_source/first_compile_contract.json"),accept=J("acceptance_contracts.json"),binding=J("dependency_binding.json"),checkout=J("checkout_payload_index.json"),transport=J("checkout_transport_contract.json"),shape=J("expected_official_protection_shape.json");
 test("scope.counts",s.counts,{accepted_dependencies:14,target_closure:15,physical_import_paths:28,restoration_paths:38,payload_locators:38,compile_protections:39,official_protections:61,checkout_payloads:36,checkout_bytes:15353927,checkout_maximum_payload_bytes:1048576,endpoint_count:1,diagnostic_roles:37,dispatch_fields:27,parent_source_files:7});
 for(const [label,actual]of Object.entries({plan:plan.accepted_dependencies,required:plan.required_dependencies,req:req.accepted_dependencies,inv:inv.accepted_dependency_modules,requiredInv:inv.required_dependency_modules,srcInv:srcInv.accepted_import_module_count,importReceipt:imports.accepted_dependency_modules,input:inputs.dependency_count,contract:contract.accepted_dependencies,binding:binding.accepted_dependencies,decoder:J("owned_decoder/binding_contract.json").scope.accepted_dependencies}))test("count.imports."+label,actual,14);
 for(const [label,actual]of Object.entries({plan:plan.target_closure,req:req.target_closure,inv:inv.prospective_total_module_closure,srcInv:srcInv.target_closure_module_count,importReceipt:imports.target_closure_modules,input:inputs.complete_closure_count,contract:contract.target_closure,binding:binding.target_closure,decoder:J("owned_decoder/binding_contract.json").scope.prospective_target_closure}))test("count.closure."+label,actual,15);
 test("count.restoration_paths",req.destinations.length,38);test("count.distinct_content_bodies",Object.keys(req.contents).length,38);test("count.unique_paths",new Set(req.destinations.map(x=>x.path)).size,38);
 test("count.protected",inputs.protected_files.length,38);test("count.import_pair_files",imports.protected_files.length,28);
 test("count.compile_protection",plan.prospective_compile_protection_entries,39);test("count.official_protection",plan.prospective_official_protection_entries,61);
 test("current.module_inventory",srcInv.modules,inv.modules);test("current.inherited_thirteen_rows",inv.modules.slice(0,13),donor["reference/accepted_source_inventory.json"].data.modules);
 test("current.direct_import",inv.direct_p196_imports,[c.direct_import]);test("current.additional_import",inv.modules[13].module,c.direct_import);test("current.additional_parent",inv.modules[13].direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 const full=e.uniform_FULL.data,locator=e.part_locator.data,uniformRow=inv.modules[13],ordered=req.contents[full.object.sha256];
 test("Uniform.source",{bytes:uniformRow.source_bytes,sha256:uniformRow.source_sha256,git_blob:uniformRow.source_git_blob},e.uniform_source.pin);
 test("Uniform.object",{bytes:uniformRow.object_bytes,sha256:uniformRow.object_sha256,computed_git_blob:uniformRow.object_computed_git_blob,git_blob:uniformRow.object_git_blob},{bytes:full.object.bytes,sha256:full.object.sha256,computed_git_blob:full.object.computed_git_blob,git_blob:null});
 test("Uniform.module_contract",accept.uniform_module_row,uniformRow);
 test("Uniform.object.parts_binding",ordered.parts,locator.parts.map(p=>({kind:"git_blob",repository:locator.repository,blob:p.git_blob,bytes:p.bytes,sha256:p.sha256,index:p.index,offset:p.offset,path:p.path})));
 test("Uniform.object.whole_identity",{bytes:ordered.bytes,sha256:ordered.sha256,computed_git_blob:ordered.computed_git_blob},locator.whole);
 test("Uniform.no_direct_blob",{direct:ordered.direct_whole_git_blob,separate:ordered.whole_git_blob_is_separately_uploaded,own_blob:("blob" in ordered)},{direct:null,separate:false,own_blob:false});
 test("Uniform.part_count",ordered.part_count,14);test("Uniform.part_bound",ordered.maximum_part_bytes,1048576);test("Uniform.whole_bound",ordered.maximum_object_bytes,16777216);
 test("Uniform.FULL.commit",binding.uniform_FULL.commit,c.uniform_FULL.commit);test("Uniform.FULL.pin",binding.uniform_FULL.record,e.uniform_FULL.pin);
 test("Uniform.FULL.raw_alias",pin("reference/Uniform_Root_FULL.json"),e.uniform_FULL.pin);test("Uniform.locator.raw_alias",pin("reference/Uniform_object_part_locator.json"),e.part_locator.pin);
 test("Uniform.source.raw_alias",pin("reference/Uniform_source.lean"),e.uniform_source.pin);
 for(const[k,v]of Object.entries(accept.uniform_FULL.required_fields))test("Uniform.FULL.selector."+k,full[k],v);
 const expectedParts=locator.parts.map(p=>({index:p.index,offset:p.offset,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 test("Uniform.join_receipt_parts",plan.expected_ordered_part_join_receipts[0].parts,expectedParts);
 test("Uniform.join_receipt_identity",{bytes:plan.expected_ordered_part_join_receipts[0].bytes,sha256:plan.expected_ordered_part_join_receipts[0].sha256,computed_git_blob:plan.expected_ordered_part_join_receipts[0].computed_git_blob},locator.whole);
 for(const row of req.destinations){const body=req.contents[row.content_key];test("restoration."+row.path,{content_key:row.content_key,sha256:row.sha256,bytes:row.bytes},{content_key:body.sha256,sha256:body.sha256,bytes:body.bytes});}
 test("restoration.protection_map",inputs.protected_files,req.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256})));
 test("restoration.old_artifacts_unchanged",req.artifacts,donor["requirements.json"].data.artifacts);
 test("restoration.old_runtime_unchanged",req.runtime,donor["requirements.json"].data.runtime);
 const payloads={};for(const row of Object.values(req.contents)){for(const p of row.kind==="git_blob"?[row]:row.kind==="ordered_git_parts"?row.parts:[])payloads[p.sha256]={sha256:p.sha256,git_blob:p.blob,bytes:p.bytes};}
 test("checkout.union",checkout.entries,Object.values(payloads).sort((a,b)=>a.sha256.localeCompare(b.sha256)));
 const tree=[];for(const p of checkout.entries){test("checkout.alias."+p.sha256,pin("checkout_payloads/"+p.sha256),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});tree.push(...H.utf8Bytes("100644 "+p.sha256+"\0"));for(let i=0;i<40;i+=2)tree.push(parseInt(p.git_blob.slice(i,i+2),16));}
 test("checkout.tree",H.treeHash(tree),plan.checkout_payload_tree);
 test("checkout.total",checkout.entries.reduce((n,x)=>n+x.bytes,0),plan.checkout_payload_bytes);test("checkout.maximum",Math.max(...checkout.entries.map(x=>x.bytes)),plan.checkout_maximum_payload_bytes);
 test("checkout.transport",{count:transport.checkout.unique_payloads,bytes:transport.checkout.total_payload_bytes,max:transport.checkout.maximum_payload_bytes,tree:transport.checkout.git_tree},{count:36,bytes:15353927,max:1048576,tree:plan.checkout_payload_tree});
 test("protections.original",shape.original_fixed_files,inputs.protected_files);test("protections.newly_bound",shape.newly_bound_paths.length,23);test("protections.complete",shape.expected_complete_count,61);
 const peer=JSON.parse(f["compile_source/independent_source_API_review.json"].raw),rootAPI=JSON.parse(f["reference/current_Root_source_API_review.json"].raw);
 for(const[k,v]of Object.entries(accept.source_api.required_fields))test("source_API.peer."+k,peer[k],v);
 for(const[k,v]of Object.entries(accept.Root_source_api.required_fields))test("source_API.Root."+k,rootAPI[k],v);
 test("source_API.current_Source_alias",pin("compile_source/"+c.name+".lean.txt"),c.source);
 test("source_API.genuine_distinct_records",c.source_API.git_blob!==c.Root_source_API.git_blob,true);
 test("parent.files",J("history/parent_source_inventory.json").files,e.parent.files);
 test("parent.commit",J("history/parent_source_inventory.json").commit,plan.compile_preparation_commit);test("parent.prefix",J("history/parent_source_inventory.json").prefix,plan.parent_source_prefix);
 codeHas("workflow.yml.draft","parent_source_checkout",c.source_prefix);codeHas("run_first_compile.py","parent_seven","len(parent_inventory['files']) == 7");
 for(const[k,p]of Object.entries(s.digest_paths))test("plan.digest."+k,plan[k],pin(p).sha256);
 for(const row of plan.compile_source_files)test("compile_input."+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},pin("compile_source/"+row.path));
 for(const row of J("metadata/named_dispatch_fields.json").bindings){if(row.path==="source_manifest.json"){test("dispatch.manifest_late_binding",row.identity,null);continue;}test("dispatch.current."+row.field,row.identity,pin(row.path));test("dispatch.required."+row.field,s.required_operations_fields[row.field],pin(row.path).sha256);}
 test("plan.status",plan.status,"BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION");test("contract.status",contract.status,plan.status);
 test("plan.limits",{compile:plan.first_timeout_seconds,kernel:plan.official_timeout_by_stage.official_kernel_replay,audit:plan.official_timeout_by_stage.imported_axiom_audit,memory:plan.address_space_limit_bytes,threads:plan.lean_threads,stack:plan.stack_kib,warning:plan.warning_as_error},{compile:120,kernel:120,audit:60,memory:8589934592,threads:1,stack:262144,warning:true});
 test("endpoint.query",plan.fresh_imported_audit_query,"import "+c.module+"\n#print axioms "+c.endpoints[0]+"\n");test("endpoint.plan",J("compile_source/harness/endpoint_plan.json").endpoints.map(x=>x.qualified_name),c.endpoints);
 const guarded={
 "compile_source/harness/compile_new_module.py":[['imports','data["accepted_dependency_modules"]!=14'],['closure','data["target_closure_modules"]!=15'],['physical','len(rows)!=28'],['unique_physical','len({row["path"] for row in rows})!=28'],['protected','len(rows)!=38'],['unique_protected','len({row["path"] for row in rows})!=38'],['input_closure','extra["complete_closure_count"]!=15']],
 "restore_inputs.py":[['imports',"requirements['accepted_dependencies'] == 14"],['closure',"requirements['target_closure'] == 15"],['paths',"requirements['required_paths'] == int('38')"],['checkout_count',"index['entry_count'] == 36"],['checkout_max',"index['maximum_payload_bytes'] == 1048576"],['checkout_total',"index['total_payload_bytes'] == 15353927"],['ordered_dispatch',"elif kind == 'ordered_git_parts':"],['ordered_index',"for part in row['parts']:\n                    include(part)"],['bound_status',"BOUND_EXACT_ACCEPTED_CORE_AND_UNIFORM_FULL_INPUTS"],['source_pair_receipt',"'source_object_import_pairs': 14"]],
 "install_new_source.py":[['bound_status',"BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION"],['paths',"contract['protected_paths']==38"]],
 "run_first_compile.py":[['imports',"inventory['required_dependency_modules'] == 14"],['closure',"inventory['prospective_total_module_closure'] == 15"],['status',"BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION"],['direct',JSON.stringify([c.direct_import])],['closure_result',"len(new_closure) == 15"],['protected',"PROTECTED_COUNT = int('38')"],['join_consumed',"restored['ordered_part_objects'] == plan['expected_ordered_part_join_receipts']"],['guard_status',"PASS_EXACT_ACCEPTED_CORE_AND_UNIFORM_FULL_IMPORT_BINDING"]],
 "official/run_same_object.py":[['imports',"inventory['accepted_dependency_modules'] == 14"],['closure',"inventory['prospective_total_module_closure'] == 15"],['before',"len(before) == int('61')"],['compile_protected',"len(original) == int('39')"],['one_fresh',"fresh_endpoint_audits=1"],['one_report',"'fresh_endpoint_audits': 1"]],
 "require_actual_dependencies.py":[['source_pin',"source_inventory['source_bytes'] == 40473"],['new_full',"uniform['status'] == 'FULL'"],['new_full_binding',"plan['Uniform_FULL_commit'] == 'd39070e303c0156eb91118c7ccc69ca553c85c14'"],['new_row',"source_row == contracts['uniform_module_row']"],['old_row',"need(source_row == custody_by_name[name], 'Exact accepted custody row')"],['part_union',"for part in ordered['parts']:"],['path_count',"plan['protected_paths'] == 38"],['checksum_before_restore',"uniform['object']['part_locator']['sha256'] == contracts['uniform_object_part_locator']['sha256']"]]};
 for(const[path,items]of Object.entries(guarded))for(const[label,value]of items)codeHas(path,label,value);
 codeHas("restore_inputs.py","whole_join_source_exact",e.join_fragment);codeHas("require_actual_dependencies.py","current_source_API_block_exact",e.API_guard_fragment.trimEnd());
 for(const text of ["row['direct_whole_git_blob'] is None","row['whole_git_blob_is_separately_uploaded'] is False","row['bytes'] == 13916232","row['maximum_object_bytes'] == (16 << 20)","part['offset'] == offset","part['bytes'] == expected_size","self.blob(part)","os.O_NOFOLLOW","part_sha.hexdigest() == part['sha256']","part_git.hexdigest() == part['blob']","whole_sha.hexdigest() == row['sha256']","whole_git.hexdigest() == row['computed_git_blob']","os.link(partial, path)","outgoing.flush()","os.fsync(outgoing.fileno())"])codeHas("restore_inputs.py","ordered_join."+text,text);
 const joined=f["restore_inputs.py"].raw;test("join.verification_precedes_install",joined.indexOf("'Exact concatenated object identity before installation'")<joined.indexOf("os.link(partial, path)",joined.indexOf("    def ordered_git_parts")),true);
 test("join.method_no_network_or_execution",!/\b(?:subprocess|urllib|requests|exec|eval|importlib|ZipFile|deserialize)\b/.test(e.join_fragment),true);
 test("current_required_part_binding",s.required_operations_fields.imported_object_part_count,14);test("current_required_direct_whole",s.required_operations_fields.imported_object_direct_git_blob,null);
 const decoder=f["owned_decoder/decode_owned_original.js"].raw,producer=f["print_retained_diagnostics.py"].raw,projection=J("owned_decoder/role_projection.json"),oldDecoder=donor["owned_decoder/decode_owned_original.js"].raw;
 test("protocol.role_count",projection.roles.length,37);test("protocol.role_uniqueness",new Set(projection.roles.map(x=>x.role)).size,37);test("protocol.source",projection.protocol,c.protocol);
 for(const r of projection.roles){codeHas("owned_decoder/decode_owned_original.js","role."+r.role,"['"+r.role+"',"+r.javascript_expression+"]");codeHas("print_retained_diagnostics.py","role."+r.role,"('"+r.role+"', "+r.python_expression+", "+r.python_root+")");const p=/^([A-Z]+)\+'([^']*)'$/.exec(r.javascript_expression);test("protocol.role_resolved."+r.role,p?projection.variables[p[1]]+p[2]:null,r.canonical_expected_path);}
 function slice(t,a,b){const i=t.indexOf(a),j=t.indexOf(b,i);return i<0||j<0?null:t.slice(i,j);}
 const helpers=[["sha256","function sha256Bytes(","function decodeUniform"],["encode","  function encode(bytes) {","  function decode(value) {"],["decode","  function decode(value) {","  const ROOT="],["sameObject","  function sameObject(a,b) {","  function header(v) {"],["header","  function header(v) {","  const "]];
 for(const[label,a,b]of helpers)test("decoder.unchanged_helper."+label,slice(decoder,a,b),slice(oldDecoder,a,b));
 test("decoder.unchanged_whole_UTF8_gate",slice(decoder,"  const MAX_ORIGINAL_LOG_UTF8_BYTES=","  const alphabet="),slice(oldDecoder,"  const MAX_ORIGINAL_LOG_UTF8_BYTES=","  const alphabet="));
 test("decoder.UTF8_gate_bytes",H.pinText(slice(decoder,"  const MAX_ORIGINAL_LOG_UTF8_BYTES=","  const alphabet=")).bytes,566);
 for(const [path,pairs]of Object.entries({"owned_decoder/binding_contract.json":[["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"],["current_role_projection","owned_decoder/role_projection.json"]],"stdout_export_contract.json":[["producer","print_retained_diagnostics.py"]],"original_intake_contract.json":[["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"],["fixed_role_projection","owned_decoder/role_projection.json"]]}))for(const[k,p]of pairs)test("decoder.descriptor."+path+"."+k,J(path)[k],{path:p,...pin(p)});
 for(const[k,v]of Object.entries(s.required_decoder_fields)){if(k==="source_manifest_sha256")test("decoder.required.manifest_pending_finalization",v,null);else if(k in {decoder_sha256:1,producer_sha256:1,contract_sha256:1,plan_sha256:1,original_intake_contract_sha256:1,stdout_export_contract_sha256:1,role_projection_sha256:1}){const path={decoder_sha256:"owned_decoder/decode_owned_original.js",producer_sha256:"print_retained_diagnostics.py",contract_sha256:"owned_decoder/binding_contract.json",plan_sha256:"plan.json",original_intake_contract_sha256:"original_intake_contract.json",stdout_export_contract_sha256:"stdout_export_contract.json",role_projection_sha256:"owned_decoder/role_projection.json"}[k];test("decoder.required.current."+k,v,pin(path).sha256);}}
 for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"])test("inert.plan."+k,plan[k],null);
 for(const k of ["compiler_calls","checker_calls","decoder_calls","original_requests","workflow_activations","ref_mutations","old_import_compiles","old_proof_replays"])test("inert.plan."+k,plan[k],0);
 test("inert.source_only",plan.source_only,true);test("inert.execution",plan.execution_authorized,false);test("inert.full",plan.full_kernel_acceptance,false);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196.uniform_profile_arithmetic.current_source_data_checks.v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,accepted_checks_replayed:0,source_program_calls:0,compiler_calls:0,kernel_calls:0,physical_calls:0,decoder_calls:0,producer_calls:0,archive_calls:0,original_calls:0,ref_calls:0,table_evaluations:0,source_status:"UNCOMPILED",full_kernel_acceptance:false};
}
return inspectUniformProfileArithmeticPacket;
