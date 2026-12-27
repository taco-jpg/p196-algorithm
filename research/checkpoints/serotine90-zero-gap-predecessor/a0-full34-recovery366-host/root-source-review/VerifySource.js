function reviewRecovery366Source(I,U){
 const checks=[];const n=(v,m)=>{if(!v)throw Error("Recovery366Source: "+m);checks.push(m);},eq=(a,b,m)=>n(U.equalLosslessValues(a,b),m);
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const p=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const same=(a,b,m)=>{U.assertIdentity(p(a),p(b),m);checks.push(m);};
 const raw=(v,m)=>{const s=v.raw??v.body;n(typeof s==="string",m+" whole body");same(id(s),v.record,m+" identity");return s;};
 const obj=(v,m)=>JSON.parse(raw(v,m));
 const D=I.selected,B=obj(I.before.spec,"Failed366 spec"),S=obj(D[I.paths.spec],"Recovery spec"),w=S.workflow;
 const host=raw(D[I.paths.host],"Recovery host"),workflow=raw(D[I.paths.workflow],"Recovery workflow"),selector=raw(D[I.paths.selector],"Recovery companion"),inactive=obj(D[I.paths.activation],"Inactive binding");
 const oldHost=raw(I.before.host,"Failed host");
 for(const[k,v]of Object.entries(D))raw(v,"Runtime "+k);
 for(const[k,v]of Object.entries(I.before))raw(v,"Baseline "+k);
 for(const[k,v]of Object.entries(I.provenance))raw(v,"Provenance "+k);
 raw(I.utility,"Utility");const inv=obj(I.inverse,"Complete exact inverse");
 n(Object.keys(D).length===29&&S.source_files.length===24,"29 complete runtime files and24 source rows");
 const paths=[...Object.values(I.paths),...S.source_files.map(x=>x.path)];
 n(paths.length===29&&new Set(paths).size===29,"No duplicate runtime selection");
 eq(Object.keys(D).sort(),paths.sort(),"No missing or extra runtime source");
 const map=new Map(S.source_files.map(x=>[x.path,x]));for(const r of S.source_files)same(D[r.path].record,r,"Selected source "+r.path);
 const beforeMap=new Map(Object.values(I.before).map(x=>[x.path,x]));
 const priorRecords=new Map(B.source_files.map(x=>[x.path,x]));priorRecords.set(B.parent.root_custody_review_file,B.parent.root_custody_review_record);
 n(inv.pairs.length===29&&inv.counts.stages===27&&inv.counts.positions===27,"Exact29pair27stage27position inverse");
 let stages=0,positions=0;const outputs=new Set();
 for(const q of inv.pairs){
   n(!outputs.has(q.after_path)&&D[q.after_path],"Unique complete inverse target "+q.after_path);outputs.add(q.after_path);
   let s;
   if(q.kind==="LITERAL_COPY"){
     n(q.stages.length===0,"No hidden literal edit "+q.tag);s=D[q.after_path].raw;same(q.before_record,q.after_record,"Literal before/after "+q.tag);
     const known=priorRecords.get(q.before_path);
     if(known)same(q.before_record,known,"Genuine old source pin "+q.tag);
     else{
       const r=q.before_record.computed_git_blob;
       n(q.before_path==="saved-authority/"+r+".json"&&["7577b545983bf56af1dfa47cce3d74ada8744f76","c26c8a7b0c3a38c997ef1442ec44315494145a03"].includes(r),"Only two genuine newly selected custody reviews "+q.tag);
     }
   }else{
     n(q.kind==="EXACT_CHANGED_BODY"&&beforeMap.has(q.before_path),"Changed source has actual failed baseline "+q.tag);
     s=beforeMap.get(q.before_path).raw;same(id(s),q.before_record,"Exact inverse baseline "+q.tag);
   }
   for(const step of q.stages){
     stages++;same(id(s),step.before_record,"Whole stage before "+step.label);n(step.positions.length===1,"One bounded positioned edit "+step.label);
     const z=step.positions[0];positions++;
     n(z.utf16_end-z.utf16_start===z.before.length&&s.slice(z.utf16_start,z.utf16_end)===z.before,"Exact positioned old body "+step.label);
     n(U.utf8Encode(s.slice(0,z.utf16_start),U.LIMITS.logical_record_bytes).length===z.utf8_start,"Exact UTF8 position "+step.label);
     const t=s.slice(0,z.utf16_start)+z.after+s.slice(z.utf16_end);
     same(id(t),step.after_record,"Whole stage after "+step.label);
     n(t.slice(0,z.utf16_start)+z.before+t.slice(z.utf16_start+z.after.length)===s,"Full reversible edit "+step.label);s=t;
   }
   same(id(s),q.after_record,"Final complete inverse "+q.tag);n(s===D[q.after_path].raw,"Exact selected final source "+q.tag);
 }
 eq([...outputs].sort(),Object.keys(D).sort(),"Every runtime source has complete inverse");
 n(stages===27&&positions===27,"All27 actual edits accounted");
 const literal=["component","accepted_next18","compact_parent","native_limits","preparation_limits","parent_native_contract","host_binding_export","output_raw_contract","native_component_unchanged","retained352","retained352_producer_reference","retained352_accepted_prefix","retained352_input","retained356_producer_reference","retained356_native_contract","retained356","retained356_context_records","retained356_native_original_records","strict_input_selection","counts"];
 for(const k of literal)eq(S[k],B[k],"Literal already-reviewed section "+k);
 n(S.component.controller.computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194"&&S.component.spec.computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"&&S.component.parent_helper.computed_git_blob==="23dae717b3a191fb3300581373dd86eb1bbe8087","Unchanged native ca84/scope59/helper23");
 eq(S.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Same fixed1200 native group");
 n(S.component.native_prior_debits.wall_seconds===0&&S.component.native_prior_debits.cpu_seconds===0,"Same zero prior native debit");
 n(S.counts.explicit_arguments===34&&S.counts.native_stages===6&&S.counts.new_full_endpoints===2&&S.counts.parent_objects===27&&S.counts.final_objects===29,"Two full17 six-stage scope only");
 const parent=S.parent,old=S.retained_audit;
 eq(parent.artifact,{id:17972463584,bytes:7259174803,sha256:"2b5d3627f46e00ea2fde12d23f0e6026379c47013fecefb399ccee87bf3da4f9"},"Only exact unused366 primary");
 eq(old.artifact,B.parent.artifact,"Historical362 bytes are not relabeled");
 n(S.forbidden_artifact_ids.includes(old.artifact.id)&&!S.forbidden_artifact_ids.includes(parent.artifact.id),"Closed362 versus current366 request boundary");
 for(const a of B.forbidden_artifact_ids)n(S.forbidden_artifact_ids.includes(a),"Prior closed archive remains forbidden "+a);
 for(const k of Object.keys(B.parent))if(!["root_custody_review_file","archive_role","role","terminal_outcome"].includes(k))eq(old[k],B.parent[k],"Preserve historical362 authority "+k);
 for(const[field,rec,file]of[["root_review_file","root_admission_record","root.original.json"],["peer_review_file","independent_review_record","peer.original.json"]]){
   const path=S.accepted_next18_input[field];n(path===w.packet_directory+"/accepted349/"+file&&map.has(path),"Closed runtime accepted349 alias "+field);same(map.get(path),S.accepted_next18[rec],"Exact349 authority "+field);
 }
 for(const role of["parent","retained_audit"]){const r=S[role];n(map.has(r.root_custody_review_file),"Selected Root custody source "+role);same(map.get(r.root_custody_review_file),r.root_custody_review_record,"Root custody alias "+role);}
 n(parent.independent_custody_review==="c26c8a7b0c3a38c997ef1442ec44315494145a03"&&map.has(parent.independent_custody_review_file),"Genuine peer572 current source");
 same(map.get(parent.independent_custody_review_file),parent.independent_custody_review_record,"Peer custody alias");
 const R=obj(D[parent.root_custody_review_file],"Root85"),P=obj(D[parent.independent_custody_review_file],"Peer572");
 const execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","runner_temp","os_defpath","terminal_outcome"].map(k=>[k,parent[k]]));
 eq(R.execution,execution,"Root exact failed366 execution");eq(P.execution,execution,"Peer exact failed366 execution");
 n(parent.source_commit==="704aed58f7515882ed5e4aaf40f57780d2729947"&&parent.run_id===52101848951&&parent.job_id===161104443219&&parent.attempt===1&&parent.terminal_outcome==="FAILURE","Failed366 actual identity");
 n(R.check_count===85&&P.check_count===572&&R.native_acceptance===false&&P.conclusion.native_acceptance===false,"Diagnostic custody has zero native acceptance");
 eq(R.output_primary,P.custody.output_primary,"Both reviewers bind the same output primary");eq(R.current_output_binding_record,parent.primary_binding_record,"Root complete binding");eq(P.custody.primary_binding_record,parent.primary_binding_record,"Peer complete binding");
 eq(R.host_failure.value,parent.observed_failure,"Exact pre-native failure");eq(R.binding_export_metadata.value.report,parent.binding_export_report,"Exact honest missing-bindings export");
 n(parent.regular_files===1872&&parent.primary_payload_files===1871&&parent.observed_native_raw_members===0&&parent.observed_binding_originals===0&&parent.root_native_admission===null,"Full inventory/no fabricated prior success");
 const parse=raw=>{const lines=raw.split("\n"),out=[];for(let i=0;i<lines.length;i++){const m=lines[i].match(/^([ \t]*)def ([A-Za-z_]\w*)\(/);if(!m)continue;let end=lines.length;for(let j=i+1;j<lines.length;j++)if(lines[j].trim()&&!lines[j].trim().startsWith("#")&&lines[j].search(/\S/)<=m[1].length){end=j;break;}out.push({name:m[2],indent:m[1].length,body:lines.slice(i,end).join("\n")});}return out;};
 const functions=parse(host),oldFunctions=parse(oldHost),fn=(name,indent)=>{const a=functions.filter(x=>x.name===name&&x.indent===indent);n(a.length===1,"Single source function "+name);return a[0].body;};
 const before=(s,a,b,m)=>n(s.indexOf(a)>=0&&s.indexOf(b)>s.indexOf(a),m);
 const pre=fn("source_preflight",0),aliases=fn("validate_authority_source_paths",0),authorities=fn("validate_failed366_authorities",0),run=fn("run",4),cur=fn("authenticate_failed366",4),audit=fn("authenticate_audit_primary",4),material=fn("materialize_parent27",4),execute=fn("execute_component",4),collect=fn("collect",0),retire=fn("retire_derived_next18",4);
 before(pre,"validate_authority_source_paths(spec)",'activation, _, arec = read_json',"Path closure before activation read");
 before(pre,'for row in spec["source_files"]',"validate_failed366_authorities(spec, workspace)","Both complete reviews hashed before authority validation");
 n(pre.includes('require(len(records) == 28')&&pre.includes('provider_requests_before_source_gate=0'),"Complete28-record pre-intake source gate");
 n(aliases.includes('path == directory+"/accepted349/"+filename and path in rows')&&aliases.includes('peer_path == directory+"/accepted366/peer-custody.original.json" and peer_path in rows'),"Executable current349 and peer aliases");
 n(authorities.includes('root["execution"] == execution')&&authorities.includes('peer["execution"] == execution')&&authorities.includes('conclusion["second_lookup_reached"] is False')&&authorities.includes('root["native_acceptance"] is False'),"Executable full Root/peer failure agreement");
 before(run,"self.current_job(token)","self.acquire(token)","One current metadata observation before one current acquire");before(run,"self.acquire(token)","self.authenticate_failed366(path)","Whole primary acquired before validation");before(run,"self.authenticate_failed366(path)","self.execute_component()","No native before complete366 validation");
 before(cur,"self.stream_member(archive,members[prefix+name],files[name])",'with archive.open(members[prefix+p["nested_audit_member"]]',"Every current payload hash before local nested route");
 n(cur.includes("self.bound_inventory(archive,p")&&cur.includes("self.audit_archive_record = audit_record")&&cur.includes("self.authenticate_audit_primary(audit_zip)"),"Distinct current and historical archive identities");
 n(audit.includes('p, ref, lim = self.spec["retained_audit"]')&&audit.includes('self.audit_archive_record["bytes"] == p["artifact"]["bytes"]')&&!audit.includes("zipfile.ZipFile(path"),"Closed362 remains a virtual local ZIP view");
 n(cur.includes("len(expected_partial) == 36 and partial == expected_partial")&&cur.includes('partial_input_files_retained_only":36')&&cur.includes('exported["files"] == {}'),"Old36 partial inputs and absent bindings remain diagnostic-only");
 n(cur.includes('source["source_records"] == ref["source_records"]')&&cur.includes('len(source["source_records"]) == 26'),"All26 exact failed producer source snapshots bound");
 n(cur.includes('validated["materialized_original_records"] == historical_records')&&cur.includes('result["original_audit_outcome"] == self.observed_audit'),"Literal old receipts joined to nested original bytes");
 before(cur,"new_json(","self.current366_authenticated = True","Current validated flag follows complete receipt");
 n(material.includes("self.current366_authenticated and self.audit_authenticated and self.remaining3_authenticated")&&material.includes('len(records) == inp["files"] == 38'),"Exactly38 originals after complete current custody");
 for(const name of["validate_full34_input_contract","bound_inventory","authenticate_retained356","actual_component_binding","export_original_component_bindings"]){const a=oldFunctions.filter(x=>x.name===name),b=functions.filter(x=>x.name===name);n(a.length===1&&b.length===1&&a[0].body===b[0].body,"Literal reused implementation "+name);}
 eq(S.reused_transport_methods,B.reused_transport_methods,"Literal inherited request and stream methods");
 n(S.transport.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","Exact reviewed transport helper");same(D[S.transport.path].record,S.transport,"Transport source pin");
 before(execute,"self.actual_component_binding()","prepared.authenticate().materialize_runtime()","Original binding before native runtime");
 before(execute,'new_bytes(self.out / "receipts/materialized-component-binding.json"',"self.component.AZeroFullConsumers(","Materialized original before gate construction");
 n((host.match(/\bgate\.run\(\)/g)||[]).length===1&&(host.match(/self\.component\.AZeroFullConsumers\(/g)||[]).length===1,"One fixed native gate");
 n(execute.includes("gate.close_receipt(failure)")&&execute.includes("self.component_closed = True"),"Native failure receipt always preserved");
 n(retire.includes("expected_record(outer,self.archive_record")&&retire.includes("expected_record(rec,self.nested_record")&&retire.includes("self.gate is None or self.component_closed")&&retire.includes("target.unlink()"),"Only reauthenticated temporary349 may retire after closure");
 n(collect.includes('"whole_current366_verified":verified')&&collect.includes('"whole_audit_materializations":0')&&collect.includes('"native_acceptance_claimed_by_collector":False')&&collect.includes("fallback.append(str(path))"),"Complete primary/failure custody with no collector proof credit");
 n(S.host_binding_export.maximum_files===2&&S.host_binding_export.first_transfer_id===8600000000&&S.host_binding_export.prefix==="FULL34_HOST_BINDING"&&S.host_binding_export.native_raw_members_added===0,"Literal49 plus2 separate binding protocol");
 for(const k of["host","spec","selector"])n(workflow.includes(D[I.paths[k]].record.computed_git_blob),"Workflow exact "+k+" pin");
 n(host.includes('SPEC_GIT = "'+D[I.paths.spec].record.computed_git_blob+'"'),"Host pins exact reviewed spec");
 n(workflow.includes("timeout-minutes: 90")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes("ulimit -v 8388608"),"Finite original native limits");
 before(workflow,"Upload complete primary custody","Select bounded companion","Full primary before optional companion");
 n(workflow.includes("steps.primary.outcome == 'success'")&&workflow.includes("continue-on-error: true")&&selector.includes("OMITTED_NO_PARTIAL_COMPANION_SELECTION"),"Optional omission preserves whole primary");
 n(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"Current activation remains unbound");
 for(const[k,role]of[["controller_git_blob","host"],["spec_git_blob","spec"],["selector_git_blob","selector"],["workflow_git_blob","workflow"]])n(inactive[k]===D[I.paths[role]].record.computed_git_blob,"Inactive exact pin "+role);
 n(inactive.parent_artifact_id===parent.artifact.id,"Inactive new366 carrier selection");
 for(const[k,v]of Object.entries(S.future))n(v===null,"No guessed future authority "+k);
 for(const[k,v]of Object.entries(I.operations))n(v===0,"No author operation "+k);
 return{schema:"p196-root179-full34-recovery366-independent-source-review-v1",status:"PASS_SOURCE_ONLY_NEW366_RECOVERY_NATIVE_PENDING",check_count:checks.length,checks,selected:Object.fromEntries(Object.entries(I.paths).map(([k,path])=>[k,D[path].record])),runtime_files:29,source_gate_records:28,source_rows:24,complete_inverse:I.inverse.record,inverse_counts:inv.counts,parent:parent.artifact,retained362:old.artifact,root366_review:parent.root_custody_review_record,peer366_review:parent.independent_custody_review_record,old362_endpoint:"CONSUMED_ONCE_CLOSED",new366_endpoint:"UNREQUESTED_ROOT179_ONLY",native_controller:S.component.controller,native_scope:S.component.spec,scope:{modules:2,endpoints:2,explicit_arguments:34,native_stages:6,group_caps:S.component.native_group_caps,prior_debits:S.component.native_prior_debits},all_authority_aliases_closed_before_intake:true,complete_archive_inventory_authentication_pending:true,earlier_source_or_proof_suites_replayed:0,current_native_acceptance:false,new_mathematical_endpoints:0,provider_requests:0,native_processes:0,reference_changes:0};
}
