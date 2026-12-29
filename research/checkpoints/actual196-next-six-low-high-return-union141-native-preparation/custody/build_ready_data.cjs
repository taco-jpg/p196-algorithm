"use strict";
function build(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x,eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const checks=[],ok=(label,value)=>{checks.push({label,pass:!!value});if(!value)throw Error(label);};
 const d=JSON.parse(I.descriptor.content),a=JSON.parse(I.admission.content),batch=JSON.parse(I.batch.content),c=JSON.parse(I.case.content),old=JSON.parse(I.base.content),u=JSON.parse(I.union.content),pr=JSON.parse(I.project.content),plan=JSON.parse(I.plan.content),cache=JSON.parse(I.cache.content);
 const desc={commit:I.descriptor.ref,path:I.descriptor.path,...H(I.descriptor.content)},admission={commit:I.admission.ref,path:I.admission.path,...H(I.admission.content)};
 ok("Root final admission",a.status==="PASS"&&a.admission==="ACCEPTED_ORIGINAL_GIT_CUSTODY"&&a.checks_failed===0&&a.selected_available_provider_count===141&&a.retained_old_provider_count===139);
 ok("Root returned admission",a.reproduction.returned==="PASSED_237_FAILED_0");
 ok("Root exact descriptor",eq(a.descriptor,desc)&&eq(batch.groups[0].descriptor_origin,desc));
 ok("Root exact carrier",eq(a.carrier,d.carrier)&&a.data_core===d.carrier.commit);
 ok("Root complete member boundary",a.selected_member_count===17&&a.original_stage_receipts===6&&a.accepted_endpoint_count===4);
 ok("Exact descriptor boundary",d.status==="VERIFIED"&&d.schema==="p196-verified-original-modules-receiving-v2"&&d.selected_member_count===17&&d.original_stage_receipts===6&&d.historical_context_provider_count===139);
 ok("Exact selected pair",eq(d.module_order,plan.module_order)&&eq(a.admitted_provider_modules,plan.module_order)&&eq(batch.module_order,plan.module_order));
 ok("Literal historical139 provider rows",eq(u.providers.slice(0,139),old.providers)&&old.provider_count===139&&old.source_object_files===278);
 ok("CASE exact bytes",eq(H(I.case.content),{bytes:d.case_origin.bytes,sha256:d.case_origin.sha256,git_blob:d.case_origin.git_blob}));
 ok("CASE original identity and partition",eq(d.original,c.original)&&eq(d.original_partition,c.original_partition)&&d.original_source_packet_commit===c.original_source_packet_commit);
 ok("CASE full types",eq(d.full_public_types,Object.fromEntries(c.providers.map(x=>[x.module,x.full_type]))));
 ok("CASE complete accepted records",eq(d.accepted_records,c.providers.map(x=>x.accepted_record)));
 ok("CASE historical139 context",c.original_old_module_count===139&&eq(c.expected_old_objects,Object.fromEntries(old.providers.map(r=>[r.module,{bytes:r.object.bytes,sha256:r.object.sha256}]))));
 const ctx=JSON.parse(I.ordinary.dependency_context.content);ok("Exact historical context digest",H(I.ordinary.dependency_context.content).sha256===c.dependency_context_sha256);
 const available=Object.fromEntries(old.providers.map(r=>[r.module,{source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256}}]));
 for(const r of u.providers.slice(139)){
  const module=r.module,v=d.providers[module],origins=Object.fromEntries(Object.entries(d.carrier.members).filter(([k])=>k.startsWith(module+"/")).map(([k,o])=>[k.slice(module.length+1),clone(o)])),provider=c.providers.find(x=>x.module===module);
  ok(module+" seven roles",Object.keys(origins).length===7);
  ok(module+" exact accepted record body",eq(JSON.parse(I.ordinary[module+"/accepted_record"].content),provider.accepted_record)&&eq(provider.accepted_record,r.acceptance.record));
  ok(module+" direct imports",eq(r.imports,provider.imports)&&eq(v.imports,r.imports));
  for(const dep of provider.imports)ok(module+" dependency fullpair "+dep,eq(provider.direct_dependency_pins[dep],available[dep]));
  for(const role of ["source","object"])ok(module+" "+role+" exact pair",eq(v[role],{bytes:r[role].bytes,sha256:r[role].sha256}));
  r.source.received_commit=origins.source.commit;r.source.received_path=origins.source.path;r.source.received_git_blob=origins.source.git_blob;
  r.object={...r.object,...origins.object};
  r.acceptance_kind="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT";
  r.acceptance.accepted_record_origin=origins.accepted_record;r.acceptance.descriptor_origin=clone(desc);r.acceptance.documentary_case_origin=clone(d.case_origin);
  r.transport_status="VERIFIED_ACTUAL_RECEIVED_GIT_MEMBERS";r.descriptor_origin=clone(desc);r.member_origins=origins;
  ok(module+" import-only authority",r.accepted_key===null&&r.trace===null&&r.accepted_proof_replay_allowed===false&&r.restoration==="received_task51_high_family");
  available[module]={source:clone(v.source),object:clone(v.object)};
 }
 u.status="VERIFIED_ACTUAL_RECEIVED_GIT_PROVIDER_UNION";u.ready_provider_count=141;u.ready_source_object_files=282;
 u.received_group_descriptor=clone(desc);u.received_output_final=I.batch.commit;u.root_custody_admission_confirmed=true;u.historical_root_custody_admission_confirmed=true;
 u.current_context_authority={root_admission:admission,root_admission_final:I.admission.ref,receiver_descriptor:desc,carrier_commit:d.carrier.commit,received_batch:clone(a.batch)};
 u.pending_received_modules=[];u.qualification="The complete139 baseline rows remain literal. Two already accepted providers are appended only from Root-admitted immutable received members. The six new targets exclude this accepted pair; no preparation restoration, original acquisition, proof build or replay occurred.";
 const unionText=json(u),unionPin=H(unionText);
 pr.status="SOURCE_API_CLOSURE_BOUND_TO_ACTUAL141_CUSTODY";
 pr.old_modules=u.providers.map(row=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,clone(row[k])])));
 pr.provider_union_pin=unionPin;pr.qualification="Every141 seven-field old_modules row is regenerated from the exact current union. All139 previous rows, the six target interfaces,147 nodes and287 P196-only edges are preserved. Both accepted first targets are import-only.";
 ok("Full141 projection",eq(pr.old_modules,u.providers.map(row=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,row[k]])))));
 let seen=new Set();for(const row of [...pr.old_modules,...pr.new_modules]){const deps=row.imports.filter(x=>x.startsWith("P196."));ok("Exact ordered graph "+row.module,eq(pr.project_edges[row.module],deps)&&deps.every(x=>seen.has(x)));seen.add(row.module);}
 ok("Exact147 nodes287 edges",seen.size===147&&Object.values(pr.project_edges).reduce((n,x)=>n+x.length,0)===287);
 plan.status="VERIFIED_RECEIVED_MEMBERS";plan.complete_union_pin=unionPin;
 Object.assign(plan.groups[0],{case_origin:clone(d.case_origin),descriptor_origin:clone(desc),receiver_identity:clone(d.receiver),carrier:clone(d.carrier)});
 plan.measured_selected_and_descriptor_bytes=d.selected_member_count&&Object.values(d.carrier.members).reduce((n,x)=>n+x.bytes,0)+desc.bytes;
 plan.root_custody_admission=admission;plan.root_custody_admission_final=I.admission.ref;
 plan.qualification="Data-only restoration of the Root-admitted accepted pair after the complete139 pipeline. Exact17 original members, six receipts, original139 context and received source/object identities are required. All acquisition, native execution and ref operations remain Root-owned; this preparation performed none.";
 ok("Fixed restoration caps",plan.measured_selected_and_descriptor_bytes<=plan.limits.max_total_bytes&&Math.max(...Object.entries(d.carrier.members).filter(([k])=>k.endsWith("/object")).map(([,o])=>o.bytes))===plan.limits.max_object_bytes);
 const previousEntries=clone(cache.entries),additions=[];
 for(const proof of I.originProofs){
  const opaque=proof.role.endsWith("/object"),cap=opaque?plan.limits.max_object_bytes:plan.limits.max_metadata_bytes;
  ok("New immutable origin "+proof.role,proof.leaf.sha===proof.git_blob&&proof.leaf.size===proof.bytes&&proof.leaf.type==="blob"&&proof.leaf.mode==="100644"&&proof.bytes<=cap);
  if(!opaque){const body=proof.role==="received_descriptor"?I.descriptor.content:proof.role==="received_case"?I.case.content:I.ordinary[proof.role].content;ok("Whole ordinary pin "+proof.role,eq(H(body),{bytes:proof.bytes,sha256:proof.sha256,git_blob:proof.git_blob}));}
  ok("New origin not inherited "+proof.role,!cache.entries.some(e=>e.original_commit===proof.commit&&e.original_path===proof.path));
  const entry={original_commit:proof.commit,original_path:proof.path,original_root_tree:proof.root_tree,original_path_chain:clone(proof.path_chain),original_leaf:clone(proof.leaf),expected:{bytes:proof.bytes,sha256:proof.sha256,git_blob_sha1:proof.git_blob,mode:"100644",type:"blob"},content_kind:opaque?"opaque_binary":"utf8",read_roles:[{role:"received_task51_high_family:run-52428315379:"+proof.role,maximum_bytes:cap}],cache_path:I.prefix+"/origin-cache/"+proof.commit+"/"+proof.path,publication_method:"link_existing_git_blob_without_reencoding",verification_method:opaque?"Actual immutable original commit/tree/path/leaf metadata; opaque body unread":"Complete UTF-8 body bytes, SHA256, Git blob and actual original tree path",snapshot_author_payload_reads:opaque?0:1,payload_read_qualification:opaque?"Opaque object body remains unread.":"Complete ordinary received metadata/source text; no proof or parser execution."};
  additions.push(entry);
 }
 cache.entries.push(...additions);
 for(const [commit,meta]of Object.entries(I.newCommits))cache.original_api_commits[commit]=clone(meta);
 cache.parent_commit=I.parentCommit;cache.parent_tree=I.parentTree;cache.snapshot_commit=null;
 cache.snapshot_commit_binding="The actual immutable DATA child binds this exact740-address cache. All19 accepted-pair transport addresses are authenticated; Root admission is sealed.";
 Object.assign(cache.scope,{addresses:cache.entries.length,original_commits:Object.keys(cache.original_api_commits).length,utf8_entries:cache.entries.filter(e=>e.content_kind==="utf8").length,opaque_binary_entries:cache.entries.filter(e=>e.content_kind==="opaque_binary").length,total_bytes:cache.entries.reduce((n,e)=>n+e.expected.bytes,0),inherited_addresses:721,new_addresses:19,new_complete_text_hash_checks:17,unread_binary_entries:63,current_received_task51_high_family_addresses:19,ready_provider_count:141,accepted_pair_custody_pending:false});
 cache.preservation={immediate_parent_commit:I.parentCommit,conditional_data_commit:"d42cc1ccab35d0c52a86854e0891c3a773c372ac",prior_entry_count:721,prior_original_commit_count:189,prior_opaque_entry_count:61,prior_complete_entries_literal:true,old139_provider_rows_literal:true,historical_cache_body_reads:0,earlier_preservation:clone(cache.preservation)};
 cache.qualification="The721 conditional cache entries remain exact. Nineteen actual received-pair addresses add17 whole ordinary sources/metadata and two unread opaque object links. Historical original logs and object bodies were not reacquired.";
 ok("Exact740/191/63 cache",cache.scope.addresses===740&&cache.scope.original_commits===191&&cache.scope.opaque_binary_entries===63&&eq(cache.entries.slice(0,721),previousEntries));
 ok("Exact139 rows retained after all changes",eq(u.providers.slice(0,139),old.providers));
 const files={"PROVIDER_UNION141.json":unionText,"PROJECT_CLOSURE.json":json(pr),"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json":json(plan),"GIT_ORIGIN_CACHE_MANIFEST.json":json(cache)};
 files["custody/ROOT_ADMISSION.json"]=I.admission.content;files["custody/VERIFIED_ORIGINALS.json"]=I.descriptor.content;files["custody/VERIFIED_BATCH.json"]=I.batch.content;
 const delta={schema:"p196-six-union141-actual-custody-data-delta-v1",status:"SOURCE_ONLY_ACTUAL_CUSTODY_DATA",parent:{commit:I.parentCommit,tree:I.parentTree},root_admission:admission,descriptor:desc,carrier:{commit:d.carrier.commit,tree:d.carrier.tree},batch:clone(a.batch),old139_rows_literal:true,old721_cache_entries_literal:true,new_cache_entries:19,new_original_commits:2,new_unread_objects:2,full141_projection_regenerated:true,graph:{nodes:147,edges:287},scope:{new_modules:6,new_endpoints:15,new_native_stages:18,retained:141},files:Object.entries(files).map(([path,body])=>({path,pin:H(body),prior_origin:I.priorOrigins[path]||null})),operations:{proof_replays:0,native_processes:0,original_requests:0,archive_requests:0,parser_invocations:0,opaque_body_reads:0,ref_mutations:0}};
 files["custody/DATA_DELTA.json"]=json(delta);files["custody/DATA_CHECKS.json"]=json({schema:"p196-six-actual-custody-data-checks-v1",passed:checks.length,failed:checks.filter(x=>!x.pass).length,checks});
 return {files,checks,union:u,project:pr,plan,cache,cacheAdditions:additions,descriptorOrigin:desc,admissionOrigin:admission};
}
module.exports={build};
