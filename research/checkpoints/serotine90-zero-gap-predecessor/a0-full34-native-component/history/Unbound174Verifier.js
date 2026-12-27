function verifyA0Full34Source(input,U){
 const checks=[];
 const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>stable(a)===stable(b);
 const need=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
 const id=raw=>pin(U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)));
 const valid=f=>typeof f.raw==="string"&&eq(id(f.raw),pin(f.record));
 const count=(s,t)=>s.split(t).length-1;
 need("source-only input schema",input.schema==="p196-a0-full34-source-check-input-v1");
 need("all prohibited or deferred actions remain zero",Object.values(input.actions).every(x=>x===0));
 need("future output and authority are null",input.current_native_outputs===null&&input.current_execution===null&&input.future_next18_admission===null);
 need("public byte utility identity",valid(input.utility)&&pin(input.utility.record).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const files=input.runtime_files;
 need("eighteen complete runtime files",Object.keys(files).length===18);
 for(const [p,f] of Object.entries(files))need("complete byte identity: "+p,f.path===p&&valid(f)&&f.current_blob_readback===true);
 for(const [k,f] of Object.entries(input.metadata))need("complete metadata: "+k,valid(f));
 for(const [k,f] of Object.entries(input.baseline))need("complete preserved baseline: "+k,valid(f));
 for(const [k,f] of Object.entries(input.evidence))need("complete supplied evidence: "+k,valid(f));
 need("whole inverse byte identity",valid(input.complete_inverse));
 const inverse=JSON.parse(input.complete_inverse.raw);
 need("inverse exact extent",eq(inverse.counts,{pairs:23,positioned_successors:4,literal_copies:14,whole_creations:5,stages:77,positions:149})&&inverse.pairs.length===23);
 let stageN=0,posN=0;
 const byPath=new Map(inverse.pairs.map(p=>[p.path,p]));
 for(const p of inverse.pairs){
  let raw=p.before.body;
  let ok=eq(id(raw),pin(p.before.record));
  for(const st of p.stages){
   stageN++;posN+=st.positions.length;
   ok=ok&&st.offset_units==="UTF16_CODE_UNITS"&&eq(id(raw),pin(st.before));
   const ps=st.positions;
   ok=ok&&ps.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&(!i||ps[i-1]<x)&&raw.slice(x,x+st.old.length)===st.old);
   if(st.old==="")ok=ok&&raw===""&&eq(ps,[0]);
   for(const p0 of ps.slice().reverse())raw=raw.slice(0,p0)+st.new+raw.slice(p0+st.old.length);
   ok=ok&&eq(id(raw),pin(st.after));
  }
  ok=ok&&raw===p.after.body&&eq(id(raw),pin(p.after.record));
  const selected=files[p.path]||Object.values(input.metadata).find(f=>f.path===p.path);
  ok=ok&&selected?.raw===raw;
  need("complete forward positions: "+p.path,ok);
  let back=p.after.body;
  for(const st of p.stages.slice().reverse()){
   const ps=st.positions.map((x,i)=>x+i*(st.new.length-st.old.length));
   ok=ok&&eq(id(back),pin(st.after))&&ps.every(x=>back.slice(x,x+st.new.length)===st.new);
   for(const p0 of ps.slice().reverse())back=back.slice(0,p0)+st.old+back.slice(p0+st.new.length);
   ok=ok&&eq(id(back),pin(st.before));
  }
  need("complete inverse positions: "+p.path,ok&&back===p.before.body);
 }
 need("all stages and positions accounted",stageN===77&&posN===149);
 for(const [path,key] of [["a0_full34.py","controller"],["scope.json","scope"],["run-binding.inactive.json","binding"],["helpers/accepted_next18_parent.py","parent_helper"]])
  need("full before-body: "+key,byPath.get(path).before.body===input.baseline[key].raw);
 const s=JSON.parse(files["scope.json"].raw),b=JSON.parse(files["run-binding.inactive.json"].raw);
 const old=JSON.parse(input.baseline.scope.raw),c=files["a0_full34.py"].raw,h=files["helpers/accepted_next18_parent.py"].raw;
 const api=JSON.parse(input.metadata.api.raw),types=JSON.parse(input.metadata.types.raw),contract=JSON.parse(input.metadata.contract.raw),closure=JSON.parse(input.metadata.closure.raw);
 const packet=JSON.parse(input.evidence.reservation.raw),availability=JSON.parse(input.evidence.availability.raw);
 const expectedCounts={fresh_modules:2,new_full_endpoints:2,explicit_arguments:34,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_base_parent_objects:25,retained_base_parent_context_files:60,additional_accepted_objects:2,additional_accepted_context_files:6,retained_parent_objects:27,retained_parent_context_files:66,new_fixed_source_audit_files:4,initial_context_files:70,final_context_objects:29,final_context_files:72,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0};
 need("exact two-module six-stage full34 counts",eq(s.counts,expectedCounts)&&eq(contract.counts,expectedCounts));
 need("no infrastructure additions",eq(s.infrastructure,[])&&s.targets.length===2);
 for(const k of ["runtime","limits","admitted_parent","parent_contract","parent_context","compact_producer","preparation_limits","allowed_axioms","exporter_limits"])
  need("literal inherited control: "+k,eq(s[k],old[k]));
 for(const f of s.helpers.slice(0,3))need("literal accepted strict helper: "+f.path,byPath.get(f.path).kind==="LITERAL_COPY"&&eq(pin(files[f.path].record),pin(f.record)));
 need("new helper exact selection",eq(pin(s.helpers[3].record),pin(files[s.helpers[3].path].record))&&s.helpers[3].path==="helpers/accepted_next18_parent.py");
 need("fixed source audit authority inputs complete",s.fixed_input_files.length===11&&s.fixed_input_files.every(f=>eq(pin(f.record),pin(files[f.path].record))));
 need("group1200 and zero target prior",eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.native_prior_debits.wall_seconds===0&&s.native_prior_debits.cpu_seconds===0);
 need("strict unchanged finite resource envelope",s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.per_audit_wall_seconds===60&&s.limits.cleanup_wall_seconds===3&&s.limits.default_stack_unchanged===true);
 need("no accepted prefix native actions",s.accepted_prefix_dependency_authority.already_in_admitted_base25===true&&["new_compiles","new_replays","new_imported_audits"].every(k=>s.accepted_prefix_dependency_authority[k]===0));
 need("six existing dependency source/object joins",availability.rows.length===6&&availability.rows.every(r=>eq(pin(r.expected),pin(s.parent_context[r.path]))&&eq(pin(r.actual_original_fingerprint),pin(r.expected))));
 need("future authority stays null in literal scope",s.future_compact_authority===null&&s.future_current_execution===null&&s.future_accepted_next18_authority===null);
 need("inactive current execution fields",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","accepted_next18_root","whole_next18_carrier_custody"].every(k=>b[k]===null));
 need("inactive parent object and admission fields",["object_record","root_admission_record","independent_review_record","carrier_binding_record","carrier_payload_files","carrier_binding_schema","root_input_review"].every(k=>b.accepted_next18[k]===null));
 need("inactive future parent execution and carrier fields",Object.values(b.accepted_next18.execution).every(x=>x===null)&&Object.values(b.accepted_next18.carrier).every(x=>x===null));
 need("current controller and scope pin propagation",eq(pin(b.controller_record),pin(files["a0_full34.py"].record))&&eq(pin(b.scope_record),pin(files["scope.json"].record)));
 need("run protocol exact and inactive",b.schema==="p196-a0-full34-run-binding-v1"&&b.state==="INACTIVE_NO_BOUND_NEXT18_PARENT27_OR_CURRENT_EXECUTION"&&b.supplier_mode==="RESTORE_ACCEPTED27_BUILD_FULL34"&&b.provider_requests_by_component===0);
 need("no stale shorter helper count field",c.includes('parent["local_evidence_file_count"] == 38')&&!c.includes("local_original_evidence_files"));
 need("scope and helper pins in executable",eq(pin(JSON.parse(c.match(/^SPEC = (.+)$/m)[1])),pin(files["scope.json"].record))&&eq(pin(JSON.parse(c.match(/^NEXT18_PARENT_HELPER = (.+)$/m)[1])),pin(files["helpers/accepted_next18_parent.py"].record)));
 need("null and source gates before preparation",c.indexOf("check_binding(binding, spec)\n")<c.indexOf("prepared = CompactInput(spec, binding)")&&c.includes('n18.check_parent_binding(g, binding, spec)'));
 need("only fresh target triple loop",count(c,'for kind in ("compile", "replay", "audit"):')===1&&c.includes('for row in self.scope["targets"]:')&&count(c,"self.stage(")===1);
 need("whole parent restore before new source installation",c.indexOf("self.next18_validation = n18.restore(g, self)")<c.indexOf('for row in s["targets"]:'));
 need("27/66 parent then27/70 initial guards",c.includes("len(self.objects) == 27 and len(self.parent_snapshot) == 66")&&c.includes("len(self.context_snapshot()) == 70 and len(self.objects) == 27"));
 need("29/72 and all six stages required",c.includes("len(self.accepted) == 2 and len(self.objects) == 29 and len(final) == 72")&&c.includes('len(self.stage_records) == 6 and all(r["status"] == "PASS"'));
 need("full34 success and failure labels exact",c.includes(contract.success.schema)&&c.includes(contract.success.status)&&c.includes(contract.failure.schema)&&c.includes(contract.failure.status));
 need("group cap applies through inherited stage calls",c.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&c.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))')&&c.includes("self.remaining()\n        self.status ="));
 const parsed=Function("return ("+input.textual_function_parser.raw+");")(),f0=parsed(input.baseline.controller.raw),f1=parsed(c);
 need("textual parser byte identity",valid(input.textual_function_parser));
 need("literal function sequence retained",f0.length===27&&f1.length===27&&f0.every((f,i)=>f.name===f1[i].name&&f.indent===f1[i].indent));
 const unchanged=f0.map((f,i)=>f.body===f1[i].body);
 need("nineteen inherited function bodies are literal",unchanged.filter(Boolean).length===19&&eq(unchanged,input.expected_function_correspondence.map(x=>x.unchanged)));
 const args=["t","L","m","d","e","ht","hm","hfit","hcan","hc","hfirst","hpal","hp","he","hce","hsource","hwide"];
 need("API and literal type metadata agree",eq(api.targets,s.targets)&&types.theorems.length===2&&api.explicit_arguments===34);
 for(let i=0;i<s.targets.length;i++){
  const t=s.targets[i],src=files[t.source.path].raw,audit=files[t.audit.path].raw,st=t.full_statements[0],pm=packet.manifests[i];
  need("unchanged reviewed source/audit: "+t.module,eq(pin(t.source),pin(pm.source))&&eq(pin(t.audit),pin(pm.audit))&&byPath.get(t.source.path).kind==="LITERAL_COPY"&&byPath.get(t.audit.path).kind==="LITERAL_COPY");
  need("complete17 arguments: "+t.module,t.full_statements.length===1&&st.explicit_arguments===17&&eq(st.argument_names,args)&&eq(pm.explicit_arguments,args));
  need("literal full source header: "+t.module,count(src,st.public_header+" := by")===1);
  need("literal full imported audit: "+t.module,count(audit,st.full_header+st.header_delimiter)===1&&count(audit,st.full_call)===1);
  need("qualified print correspondence: "+t.module,eq(t.source_axiom_endpoints,t.endpoints)&&count(src,"#print axioms "+t.endpoints[0].split(".").at(-1))===1&&count(audit,"#print axioms "+t.endpoints[0])===1);
  need("project imports and stage order: "+t.module,eq([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports)&&contract.stage_order.slice(i*3,i*3+3).every(x=>x.module===t.module));
  need("original theorem review retained: "+t.module,t.source_independent_review===(i===0?packet.review_reuse.residue:packet.review_reuse.palindromic)&&t.source_native_acceptance===null);
 }
 need("seven-node eight-edge literal dependency closure",closure.nodes.length===7&&closure.edges.length===8&&eq(closure.nodes,s.dependency_closure.nodes)&&eq(closure.edges,s.dependency_closure.edges));
 const cone=new Map(input.source_cone.map(x=>[pin(x.record).git_blob,x]));
 for(const n of closure.nodes){
  const f=cone.get(n.git_blob);
  need("full dependency source identity and imports: "+n.module,!!f&&valid(f)&&eq([...f.raw.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),n.imports));
 }
 need("fresh second target depends on newly accepted first",s.targets[1].imports.includes(s.targets[0].module));
 const r=s.accepted_next18_requirement,known=r.known_a0;
 need("next18 fixed original31 and complete local38 boundary",r.raw_members.length===31&&new Set(r.raw_members).size===31&&r.local_evidence_file_count===38&&Object.keys(b.accepted_next18.evidence_members).length===35);
 const evidencePaths=[...r.raw_members.map(x=>r.raw_prefix+"/"+x),r.root_binding_file,r.effective_binding_file,r.object_file,r.a0_object_file];
 need("all future native/binding/object member identities null",eq(Object.keys(b.accepted_next18.evidence_members).sort(),evidencePaths.sort())&&Object.values(b.accepted_next18.evidence_members).every(x=>x.primary_member===null&&x.record===null));
 need("next18 source producer and unchanged full18 bound",eq(pin(r.controller_record),pin(input.baseline.controller.record))&&eq(pin(r.scope_record),pin(input.baseline.scope.record))&&eq(r.core,old.targets[0]));
 need("known actual346 A0 records stay literal",known.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14"&&known.repository_files.root.record.git_blob==="fadc67ff39eb2a3606042ccac0bada16bc758782"&&known.repository_files.peer.record.git_blob==="d2092bd6af3abac0dc6fa24d55b34afdcf091454");
 const root=JSON.parse(files[known.repository_files.root.path].raw),peer=JSON.parse(files[known.repository_files.peer.path].raw),acc=U.parseLosslessJSON(files[known.repository_files.acceptance.path].raw).value;
 need("known346 object/full14/Root/peer join",root.status===known.status&&peer.status==="PASS_GENUINE_A0_CORE14_NATIVE_AND_HOST_BOUNDARY"&&eq(pin(root.new_object),pin(known.object_record))&&eq(pin(peer.new_object),pin(known.object_record))&&eq(pin(root.original_acceptance),pin(known.repository_files.acceptance.record))&&eq(pin(root.independent.review),pin(known.repository_files.peer.record)));
 need("known346 original acceptance and full63 retained",acc.status==="A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"&&acc.fresh_explicit_arguments===14&&acc.final_context_objects===26&&Object.keys(acc.final_context_records).length===63&&eq(pin(acc.fresh_modules[known.core.module].object),pin(known.object_record)));
 need("known346 source and all original full14 statements match",eq(pin(acc.fresh_modules[known.core.module].source),pin(known.core.source))&&eq(acc.fresh_modules[known.core.module].full_statements,known.core.full_statements));
 need("original346 epochs remain separate from next restoration",h.includes('a0validation["original_final26_context"] == a0accepted["final_context_records"]')&&h.includes('"new_parent27_context_epoch": current')&&h.includes('"original_final27_context": prior_after'));
 need("whole local accepted-next18 archive retained without old A0 archive",r.no_old_a0_archive_reacquisition===true&&h.includes('gate.binding["whole_next18_carrier_custody"]')&&!h.includes('gate.binding["whole_a0_carrier_custody"]')&&h.includes("gate.protected_inputs[str(archive)] = record"));
 need("parent helper has no native/provider entry point",!/\b(?:subprocess|urllib|requests)\b|\.(?:stage|run_owned|compiler_observation)\s*\(/.test(h));
 need("complete physical parent input closure",h.includes('actual_paths == expected_paths and len(expected_paths) == 38')&&h.includes('identity(carrier["files"][entry["primary_member"]]) == identity(entry["record"])'));
 need("literal original root/materialized bindings",h.includes('root_binding["accepted_a0"] == r["known_a0"]["accepted_binding"]')&&h.includes('set(root_binding) - {"input_root", "runtime_root", "whole_current_carrier_custody"}'));
 need("accepted next18 full triple and original epoch checks",h.includes('receipt["current_stage_records"]')&&h.includes('inputs["full_interface_count"] == (2 if kind == "audit" else None)')&&h.includes('before == prior_after and after == before')&&h.includes('stage["observed_axioms"] == (None if kind == "replay" else printed)'));
 need("real compiler/version/resource observations required",h.includes('process["returncode"] == 0 and process["timed_out"] is False')&&h.includes('start["virtual_memory_bytes"] == 8 * 1024 * 1024 * 1024')&&h.includes('start["default_stack_unchanged"] is True')&&h.includes('1 <= start["cpu_remaining_seconds"] <= 1200')&&h.includes('receipt["compiler_observations"] == observations'));
 need("both accepted core objects restored and byte-joined",h.includes('(a0core, r["a0_object_file"], known["repository_files"])')&&h.includes('(core, r["object_file"], r["repository_files"])')&&h.includes('len(current) == 66 and len(gate.objects) == 27'));
 need("earlier base25 whole epochs stay unchanged",h.includes('all(current[p] == old for p, old in old_current.items())')&&h.includes('all(gate.objects[m] == old for m, old in old_objects.items())'));
 need("current parent full epochs protected through final acceptance",c.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&c.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
 need("accepted dependency compile replay audit remain zero",h.includes('"accepted_source_compiles": 0, "accepted_object_replays": 0, "accepted_full_audit_reruns": 0')&&c.includes('"retained_prefix_recompilations": 0, "retained_prefix_replays": 0'));
 const raw=["full34-parent27-validation.json","full34-acceptance.json","attempt-result.json"];
 for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;raw.push(...["started.json","process-result.json","stdout.bin","stderr.bin"].map(x=>"stages/"+n+"/"+x),n+".json");}
 let n=0;
 for(const row of s.targets)for(const kind of ["compile","replay","audit"]){const name=String(++n).padStart(2,"0")+"-"+kind;raw.push(...["started.json","process-result.json","stdout.bin","stderr.bin"].map(x=>"stages/"+name+"/"+x),"stage-inputs/"+name+".json","stage-results/"+name+".json");}
 need("complete current raw49 map",raw.length===49&&new Set(raw).size===49&&eq(raw,contract.raw_native_originals)&&contract.raw_native_original_count===49);
 need("two current bindings separate from native49",contract.current_binding_originals.count===2&&contract.current_binding_originals.outside_native49===true&&contract.current_binding_originals.require_outer_host_complete_raw_export===true);
 need("all partial failures remain qualified",c.includes('"partial_object_presence_is_not_acceptance": True')&&c.includes("gate.close_receipt(failure)")&&contract.failure.whole_inputs_retained===true);
 need("no host or guessed native outcome",contract.required_later_binding.current_host===null&&Object.values(contract.required_later_binding).every(x=>x===null)&&!Object.keys(files).some(p=>/workflow|host\.py/.test(p)));
 need("no math edits or inherited suite executions",inverse.source_or_audit_edits===0&&inverse.old_native_or_proof_suites_rerun===0&&s.source_review_provenance.old_reviews_repeated===0);
 return {schema:"p196-a0-full34-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE",check_count:checks.length,checks,scope:expectedCounts,inverse:inverse.counts,actions:input.actions,python_ast_execution:false,actual_native_acceptance:false,current_execution:null};
}
