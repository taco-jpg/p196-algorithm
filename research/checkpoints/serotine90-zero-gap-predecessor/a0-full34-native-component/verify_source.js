function verifyA0Full34BoundParentSource(input,U){
 const checks=[],stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>stable(a)===stable(b);
 const need=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
 const id=raw=>pin(U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)));
 const valid=f=>typeof f.raw==="string"&&eq(id(f.raw),pin(f.record));
 need("source-only known-parent input",input.schema==="p196-a0-full34-bound349-source-input-v1");
 need("all native/provider/archive/ref/synthetic actions zero",Object.values(input.actions).every(x=>x===0));
 need("current outputs and unacquired binary bodies remain null",input.current_execution===null&&input.current_native_outputs===null&&input.original_object_body===null&&input.primary_binding_body===null&&input.primary_archive_body===null);
 need("previous174 retained without rerun",valid(input.prior174.verifier)&&valid(input.prior174.checks)&&JSON.parse(input.prior174.checks.raw).check_count===174&&JSON.parse(input.prior174.checks.raw).status==="PASS_SOURCE_ONLY_INACTIVE"&&input.prior174.reruns_in_current_amendment===0);
 need("previous preparation correction retained",valid(input.prior174.checker_history)&&JSON.parse(input.prior174.checker_history.raw).runtime_source_changes===0);
 need("eighteen selected runtime files",Object.keys(input.runtime_files).length===18);
 for(const [p,f] of Object.entries(input.runtime_files))need("exact final runtime bytes: "+p,valid(f)&&f.path===p&&f.current_blob_readback===true);
 for(const [k,f] of Object.entries(input.metadata))need("exact final metadata: "+k,valid(f));
 for(const [k,f] of Object.entries(input.evidence))need("exact supplied historical evidence: "+k,valid(f));
 need("complete inverse and bounded delta identities",valid(input.complete_inverse)&&valid(input.parent_binding_delta));
 const all=JSON.parse(input.complete_inverse.raw),delta=JSON.parse(input.parent_binding_delta.raw);
 function apply(pair){
  let raw=pair.before.body,ok=eq(id(raw),pin(pair.before.record));
  for(const st of pair.stages){
   ok=ok&&eq(id(raw),pin(st.before))&&st.positions.every((p,i)=>Number.isSafeInteger(p)&&p>=0&&(!i||st.positions[i-1]<p)&&raw.slice(p,p+st.old.length)===st.old);
   if(st.old==="")ok=ok&&raw===""&&eq(st.positions,[0]);
   for(const p of st.positions.slice().reverse())raw=raw.slice(0,p)+st.new+raw.slice(p+st.old.length);
   ok=ok&&eq(id(raw),pin(st.after));
  }
  ok=ok&&raw===pair.after.body&&eq(id(raw),pin(pair.after.record));
  for(const st of pair.stages.slice().reverse()){
   const positions=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));
   ok=ok&&eq(id(raw),pin(st.after))&&positions.every(p=>raw.slice(p,p+st.new.length)===st.new);
   for(const p of positions.slice().reverse())raw=raw.slice(0,p)+st.old+raw.slice(p+st.new.length);
   ok=ok&&eq(id(raw),pin(st.before));
  }
  return ok&&raw===pair.before.body;
 }
 for(const p of delta.pairs)need("exact bounded parent amendment both directions: "+p.path,apply(p));
 need("seven-pair twelve-span bounded parent amendment",eq(delta.counts,{pairs:7,stages:12,positions:12})&&delta.pairs.length===7);
 need("entire23-pair89-stage161-position inverse",eq(all.counts,{pairs:23,positioned_successors:4,literal_copies:14,whole_creations:5,stages:89,positions:161})&&all.pairs.length===23&&all.pairs.every(apply)&&all.pairs.reduce((n,p)=>n+p.stages.length,0)===89&&all.pairs.reduce((n,p)=>n+p.stages.reduce((m,s)=>m+s.positions.length,0),0)===161);
 const files=input.runtime_files,byPath=new Map(delta.pairs.map(p=>[p.path,p])),selectedByPath={...files,...Object.fromEntries(Object.values(input.metadata).map(f=>[f.path,f]))};
 need("all final inverse endpoints are actual selected files",all.pairs.every(p=>selectedByPath[p.path]?.raw===p.after.body));
 need("all delta before-bodies are the sealed174 selection",delta.pairs.every(p=>eq(pin(p.before.record),pin(input.prior174.runtime_records[p.path]||input.prior174.metadata_records[Object.keys(input.metadata).find(k=>input.metadata[k].path===p.path)]))));
 const s=JSON.parse(files["scope.json"].raw),b=JSON.parse(files["run-binding.inactive.json"].raw),old=JSON.parse(byPath.get("scope.json").before.body),r=s.accepted_next18_requirement,c=files["a0_full34.py"].raw,h=files["helpers/accepted_next18_parent.py"].raw;
 const root=JSON.parse(input.evidence.root.raw),peer=JSON.parse(input.evidence.peer.raw),acc=U.parseLosslessJSON(input.evidence.acceptance.raw).value,rawIndex=JSON.parse(input.evidence.raw_index.raw),art=root.artifact_metadata.artifacts[0];
 need("genuine actual349 Root and independent422 admission",root.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&peer.status==="PASS_INDEPENDENT_CURRENT_NEXT18_NATIVE_RESULT"&&root.independent.independent_check_count===422);
 need("genuine original full18 next18 result",acc.status==="A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED"&&acc.fresh_explicit_arguments===18&&acc.fresh_module_count===1&&acc.current_stage_records.length===3&&acc.current_stage_records.every(x=>x.status==="PASS")&&acc.final_context_objects===27&&Object.keys(acc.final_context_records).length===66);
 need("Root peer acceptance object byte joins",eq(pin(root.original_acceptance),pin(input.evidence.acceptance.record))&&eq(pin(root.new_object),pin(peer.new_object_record))&&eq(pin(root.independent.review),pin(input.evidence.peer.record))&&eq(pin(acc.fresh_modules[r.core.module].object),pin(root.new_object)));
 need("known parent fixed source and audit literal",eq(pin(root.source),pin(r.core.source))&&eq(pin(root.imported_full_audit),pin(r.core.audit))&&eq(acc.fresh_modules[r.core.module].full_statements,r.core.full_statements));
 need("entire accepted parent source binding is literal",eq(b.accepted_next18,r.bound_parent)&&b.accepted_next18.status===root.status&&eq(pin(b.accepted_next18.object_record),pin(root.new_object)));
 need("all original parent execution joins",["source_commit","base_commit","run_id","job_id","attempt"].every(k=>b.accepted_next18.execution[k]===root.execution[k]&&root.execution[k]===peer.execution[k]&&root.execution[k]===acc[k]));
 need("sole genuine primary with no companion inference",root.artifact_metadata.artifacts.length===1&&art.id===17964920078&&b.accepted_next18.carrier.artifact_id===art.id&&b.accepted_next18.carrier.archive_record.bytes===art.size_in_bytes&&b.accepted_next18.carrier.archive_record.sha256===art.digest.slice(7)&&s.accepted_next18_authority.optional_companion_available===false);
 need("primary binding still artifact-only",eq(pin(b.accepted_next18.carrier_binding_record),pin(root.primary_binding_record))&&b.accepted_next18.carrier_payload_files===951&&root.primary_binding_body==="ARTIFACT_ONLY"&&s.accepted_next18_authority.primary_binding_body==="ARTIFACT_ONLY");
 need("exact observed producer current binding schema",input.evidence.original_producer.raw.includes('"schema": "p196-a0-next18-future-core14-complete-custody-v1"')&&b.accepted_next18.carrier_binding_schema==="p196-a0-next18-future-core14-complete-custody-v1");
 need("native31 mapping derives from complete original index",rawIndex.native_files.length===31&&r.raw_members.every(name=>{const f=rawIndex.native_files.find(x=>x.member===name),v=b.accepted_next18.evidence_members["native/"+name];return !!f&&v.primary_member==="child/evidence/"+name&&eq(pin(v.record),pin(f.record));}));
 need("two binding original member mappings are exact",rawIndex.host_binding_files.length===2&&[r.root_binding_file,r.effective_binding_file].every((k,i)=>{const f=rawIndex.host_binding_files[i],v=b.accepted_next18.evidence_members[k];return v.primary_member===f.member&&eq(pin(v.record),pin(f.record));}));
 need("accepted A0 and next18 objects are carried separately",eq(pin(b.accepted_next18.evidence_members[r.object_file].record),pin(root.new_object))&&eq(pin(b.accepted_next18.evidence_members[r.a0_object_file].record),pin(r.known_a0.object_record))&&b.accepted_next18.evidence_members[r.object_file].primary_member==="child/context/"+r.core.context_object&&b.accepted_next18.evidence_members[r.a0_object_file].primary_member==="child/context/"+r.known_a0.core.context_object);
 need("complete38-file reader stays unchanged in extent",Object.keys(b.accepted_next18.evidence_members).length===35&&r.local_evidence_file_count===38);
 need("historical compact authority is the actual next18 input",eq(b.compact_parent,acc.compact_carrier)&&eq(r.bound_compact_parent,acc.compact_carrier));
 need("genuine accepted A0 binding remains exact",eq(r.known_a0,old.accepted_next18_requirement.known_a0)&&U.equalLosslessValues(acc.accepted_a0_parent,r.known_a0.accepted_binding));
 need("current full34 identity and custody paths remain null",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","whole_compact_carrier_custody","accepted_next18_root","whole_next18_carrier_custody"].every(k=>b[k]===null)&&s.future_current_execution===null);
 need("current component inactive state stays blocking",b.state==="INACTIVE_ACTUAL349_NEXT18_BOUND_CURRENT_FULL34_UNBOUND"&&c.includes('"ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"'));
 need("all sources audits full34 counts limits strict helpers literal",["targets","counts","infrastructure","runtime","limits","allowed_axioms","exporter_limits","native_group_caps","native_prior_debits","parent_context","admitted_parent","parent_contract","compact_producer","preparation_limits","fixed_input_files"].every(k=>eq(s[k],old[k]))&&s.helpers.slice(0,3).every((x,i)=>eq(x,old.helpers[i])));
 need("all unmodified runtime bodies remain literal",Object.entries(files).filter(([p])=>!byPath.has(p)).every(([p,f])=>eq(pin(f.record),pin(input.prior174.runtime_records[p]))));
 need("all full17 hypothesis and audit bodies untouched",s.targets.every(t=>["source","audit"].every(k=>eq(pin(files[t[k].path].record),pin(input.prior174.runtime_records[t[k].path]))))&&s.targets.every(t=>t.full_statements[0].explicit_arguments===17));
 need("final controller scope helper binding pins exact",eq(pin(b.controller_record),pin(files["a0_full34.py"].record))&&eq(pin(b.scope_record),pin(files["scope.json"].record))&&eq(pin(s.helpers[3].record),pin(files["helpers/accepted_next18_parent.py"].record)));
 need("runtime literal immutable parent check",h.includes('b == r["bound_parent"] and binding["compact_parent"] == r["bound_compact_parent"]'));
 need("runtime observed Root and peer schemas fixed",h.includes(root.schema)&&h.includes(peer.schema)&&h.includes(root.status)&&h.includes(peer.status));
 need("runtime Root peer object and original acceptance joins",h.includes('identity(peer_review["new_object_record"]) == identity(b["object_record"])')&&h.includes('identity(root_review["original_acceptance"]) == identity(r["actual_acceptance"])')&&h.includes('identity(root_review["primary_binding_record"]) == identity(b["carrier_binding_record"])'));
 need("loader binds past admission and leaves current execution null",c.includes('parent["actual_object"] is not None and parent["actual_acceptance"] is not None')&&c.includes('spec["future_current_execution"] is None')&&!c.includes("future_accepted_next18_authority"));
 need("accepted native reruns remain forbidden",h.includes('"accepted_source_compiles": 0, "accepted_object_replays": 0, "accepted_full_audit_reruns": 0')&&c.includes('"retained_prefix_recompilations": 0, "retained_prefix_replays": 0')&&s.counts.native_stages===6);
 need("full27/66 ->27/70 ->29/72 gate preserved",c.includes("len(self.objects) == 27 and len(self.parent_snapshot) == 66")&&c.includes("len(self.context_snapshot()) == 70 and len(self.objects) == 27")&&c.includes("len(self.accepted) == 2 and len(self.objects) == 29 and len(final) == 72"));
 need("no helper network or native process entry point",!/\b(?:subprocess|urllib|requests)\b|\.(?:stage|run_owned|compiler_observation)\s*\(/.test(h));
 const contract=JSON.parse(input.metadata.contract.raw),closure=JSON.parse(input.metadata.closure.raw);
 need("metadata carries admitted parent with current execution unbound",eq(contract.accepted_parent_authority,s.accepted_next18_authority)&&Object.values(contract.required_later_binding).every(x=>x===null)&&closure.nodes.find(x=>x.module===r.core.module).role==="ADMITTED_NEXT18_349");
 need("raw49 plus two separate binding originals unchanged",contract.raw_native_original_count===49&&contract.raw_native_originals.length===49&&contract.current_binding_originals.count===2&&contract.current_binding_originals.outside_native49===true);
 need("no mathematical scope change or acceptance transfer",delta.proof_audit_or_native_helper_changes===0&&delta.current_execution===null&&all.source_or_audit_edits===0&&input.prior174.reruns_in_current_amendment===0);
 return {schema:"p196-a0-full34-actual349-bound-source-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL349_BOUND_CURRENT_FULL34_UNBOUND",check_count:checks.length,checks,retained_prior_source_checks:174,prior174_reruns:0,full_scope:s.counts,delta_counts:delta.counts,complete_inverse_counts:all.counts,current_execution:null,original_primary_and_binary_payloads_inspected:false,actions:input.actions};
}
