/* Focused independent source review of the inactive full34 component.
   Reuses prior174 evidence. Only the new focused80 source checker is reproduced.
   No Python/AST, Lean/native, archive fixture, provider, or reference operation. */
function verifyFull34IndependentSource(I,U) {
  const checks=[],req=(v,m)=>{if(!v)throw Error("full34 independent: "+m);checks.push(m);};
  const equal=(a,b)=>U.equalLosslessValues(a,b);
  const same=(a,b,m)=>req(equal(a,b),m);
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  function body(row,label,git){req(row&&typeof row.raw==="string",label+" full bytes");U.assertIdentity(id(row.raw),norm(row.record),label);req(!git||id(row.raw).computed_git_blob===git,label+" immutable identity");return row.raw;}
  const has=(s,x,m)=>req(s.includes(x),m);
  const count=(s,x)=>s.split(x).length-1;
  req(I.schema==="p196-current-gaps-full34-component-independent-source-input-v1","source-only complete input");
  const P=JSON.parse(body(I.author_input,"Full source recovery","43426e5a773f0b7ca408c1e3297d469f3d5ae6a0"));
  const J=JSON.parse(body(I.author_index,"Sealed author index","572d937f1f6dda8ff3bd731098baf971a8a963df"));
  const F=P.runtime_files,M=P.metadata;
  const H=body(F["a0_full34.py"],"Full34 controller","ca84f90bdde5de381222acac8453315bcfb59194");
  const S=JSON.parse(body(F["scope.json"],"Full34 scope","59c84b3332703973dd03c252a837763a04d724b5"));
  const B=JSON.parse(body(F["run-binding.inactive.json"],"Inactive binding","b6f83064ce2be3a83d30e62a45926e4b3bd17ad2"));
  const A=body(F["helpers/accepted_next18_parent.py"],"Complete accepted-parent helper","23dae717b3a191fb3300581373dd86eb1bbe8087");
  req(Object.keys(F).length===18,"Exactly eighteen selected runtime files");
  for(const [p,row]of Object.entries(F)){body(row,"Selected runtime "+p);req(row.path===p,"Exact runtime path "+p);}
  for(const [p,row]of Object.entries(M))body(row,"Full metadata "+p);
  const inv=JSON.parse(body(P.complete_inverse,"Complete inverse","fbf9361d7885cafbbf8dd445ddcd181ad6de7c9e"));
  const delta=JSON.parse(body(P.parent_binding_delta,"Actual349 parent amendment","2ab219a8a8babe5c8a4278b899be3ed9fdd8af5c"));
  function inverse(pair,label){
    let text=pair.before.body;
    U.assertIdentity(id(text),norm(pair.before.record),label+" before");
    for(const st of pair.stages){
      U.assertIdentity(id(text),norm(st.before),label+" stage before");
      let last=-1;for(const p of st.positions){req(Number.isSafeInteger(p)&&p>=0&&p>last&&text.slice(p,p+st.old.length)===st.old,label+" exact replacement");last=p;}
      for(const p of [...st.positions].reverse())text=text.slice(0,p)+st.new+text.slice(p+st.old.length);
      U.assertIdentity(id(text),norm(st.after),label+" stage after");
    }
    req(text===pair.after.body,label+" full forward");
    U.assertIdentity(id(text),norm(pair.after.record),label+" final");
    for(const st of [...pair.stages].reverse()){
      const ps=st.positions.map((p,k)=>p+k*(st.new.length-st.old.length));
      for(const p of ps)req(text.slice(p,p+st.new.length)===st.new,label+" reverse span");
      for(const p of [...ps].reverse())text=text.slice(0,p)+st.old+text.slice(p+st.new.length);
    }
    req(text===pair.before.body,label+" full inverse");
  }
  for(const p of inv.pairs)inverse(p,"Whole "+p.path);
  same(inv.counts,{pairs:23,positioned_successors:4,literal_copies:14,whole_creations:5,stages:89,positions:161},"Complete23/89/161 inverse extent");
  same(delta.counts,{pairs:7,stages:12,positions:12},"Bounded final parent7/12/12 amendment");
  req(delta.proof_audit_or_native_helper_changes===0&&inv.source_or_audit_edits===0,"No proof/audit/native-helper edit");
  for(const p of delta.pairs){const whole=inv.pairs.find(x=>x.path===p.path);req(whole&&whole.after.body===p.after.body,"Parent amendment joins final whole pair "+p.path);}
  body(P.prior174.verifier,"Retained174 verifier");
  const old=JSON.parse(body(P.prior174.checks,"Retained174 result"));
  req(old.check_count===174&&old.status==="PASS_SOURCE_ONLY_INACTIVE"&&P.prior174.reruns_in_current_amendment===0,"Old174 retained without invocation");
  req(S.targets.length===2&&S.infrastructure.length===0,"Only two fresh target modules");
  const expectedNames=["P196.Direct196Overflow.AZeroMinimumWidthResidue","P196.Direct196Overflow.AZeroMinimumWidthPalindromic"];
  same(S.targets.map(r=>r.module),expectedNames,"Literal topological target order");
  req(S.counts.new_full_endpoints===2&&S.counts.explicit_arguments===34&&S.counts.native_stages===6,"Two full17 endpoints and six stages");
  req(S.counts.retained_parent_objects===27&&S.counts.retained_parent_context_files===66&&S.counts.initial_context_files===70&&S.counts.final_context_objects===29&&S.counts.final_context_files===72,"Exact27/66 to27/70 to29/72");
  for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(S.counts[k]===0,"No accepted or synthetic work "+k);
  const r=S.accepted_next18_requirement,known=r.known_a0,available=new Set(Object.keys(S.parent_context).filter(p=>p.endsWith(".olean")).map(p=>p.slice(0,-6).replaceAll("/",".")));
  req(available.size===25&&Object.keys(S.parent_context).length===60,"Existing exact base25/60 remains literal");
  req(available.has("P196.Agent104P620Witness.PrefixInverse")&&available.has("P196.Agent104P620Witness.ActualPrefix"),"Both prefix dependencies already belong to accepted base25");
  available.add(known.core.module);available.add(r.core.module);
  req(available.size===27,"Only two separately admitted cores augment the base");
  const caller=["t","L","m","d","e","ht","hm","hfit","hcan","hc","hfirst","hpal","hp","he","hce","hsource","hwide"];
  let totalArgs=0,fullCalls=0;
  for(const row of S.targets){
    const src=body(F[row.source.path],row.module+" exact source",norm(row.source).computed_git_blob),audit=body(F[row.audit.path],row.module+" full audit",norm(row.audit).computed_git_blob);
    same([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),row.imports,"Literal imports "+row.module);
    req(!available.has(row.module)&&row.imports.every(m=>available.has(m)),"No accepted rebuild and all imports ready "+row.module);
    req(row.full_statements.length===1&&row.endpoints.length===1,"One complete endpoint "+row.module);
    const st=row.full_statements[0];
    req(st.explicit_arguments===17&&st.endpoint===row.endpoints[0],"Full17 metadata "+row.module);
    same(st.argument_names,caller,"All original seventeen binders "+row.module);
    req(count(src,st.public_header+" := by")===1&&count(audit,st.full_header+st.header_delimiter)===1&&count(audit,st.full_call)===1,"Literal full imported call "+row.module);
    req(st.full_call===st.endpoint+" "+caller.join(" "),"No partial caller specialization "+row.module);
    req(audit.includes("#print axioms "+st.endpoint)&&src.includes("#print axioms "+st.endpoint.split(".").at(-1)),"Exact source and imported axiom queries "+row.module);
    req(!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(src+"\n"+audit),"No proof-hole or native_decide introduction "+row.module);
    available.add(row.module);totalArgs+=st.explicit_arguments;fullCalls++;
  }
  req(totalArgs===34&&fullCalls===2&&available.size===29,"Final fresh endpoint/argument/module totals");
  has(H,'checked_pin = valid_pin',"Inherited parent validator alias remains defined");
  has(H,'spec["future_compact_authority"] is None and spec["future_current_execution"] is None',"No current execution invented in fixed scope");
  req(B.state==="INACTIVE_ACTUAL349_NEXT18_BOUND_CURRENT_FULL34_UNBOUND","Inactive component state is explicit");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","whole_compact_carrier_custody","accepted_next18_root","whole_next18_carrier_custody"])req(B[k]===null,"Unbound current "+k);
  has(H,'binding["state"] == "ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"',"A genuine current binding is required before preparation");
  req(H.indexOf("check_binding(binding, spec)")<H.indexOf("prepared = CompactInput(spec, binding)"),"Current identity gate precedes local preparation");
  req(!/\b(import requests|import urllib|from urllib|import subprocess)\b/.test(H+"\n"+A),"No component/helper network or independent native launcher");
  same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative group1200 cap");
  req(S.native_prior_debits.wall_seconds===0&&S.native_prior_debits.cpu_seconds===0&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800,"Fresh targets have no unrelated retry debit and preserve original limits");
  has(H,'caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)',"Used wall time remains cumulative");
  has(H,'caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)',"Used CPU remains cumulative");
  req(S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.per_audit_wall_seconds===60,"Unchanged memory/CPU/thread/audit bounds");
  const parent=JSON.parse(body(P.evidence.root,"Actual349 Root admission","3d16ce659a013504553e4b594dd2531a136f3ecd"));
  const peer=JSON.parse(body(P.evidence.peer,"Actual349 independent review","af055d51611849b9d1dc484f0ca585973eaf4b85"));
  const accepted=U.parseLosslessJSON(body(P.evidence.acceptance,"Actual349 acceptance","714d1b0a8d7e2f850dc738c3da3e9d5e7392c109")).value;
  const originals=JSON.parse(body(P.evidence.raw_index,"Actual349 raw index","c031c99284664692b6165b0ce7096e66c04e80f1"));
  req(parent.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&peer.status==="PASS_INDEPENDENT_CURRENT_NEXT18_NATIVE_RESULT","Only genuine completed next18 admission is reused");
  same(norm(parent.new_object),norm(B.accepted_next18.object_record),"Accepted next18 object pin");
  same(norm(parent.original_acceptance),norm(P.evidence.acceptance.record),"Accepted original receipt pin");
  req(r.local_evidence_file_count===38&&r.raw_members.length===31&&new Set(r.raw_members).size===31,"Complete local38 evidence set");
  const members=B.accepted_next18.evidence_members;
  req(Object.keys(members).length===35,"Native31 plus two original bindings plus two objects");
  for(const f of originals.native_files){const key=r.raw_prefix+"/"+f.member;req(members[key]&&members[key].primary_member==="child/evidence/"+f.member,"Literal old native member path "+f.member);same(norm(members[key].record),norm(f.record),"Exact original byte pin "+f.member);}
  req(B.accepted_next18.carrier.artifact_id===17964920078&&B.accepted_next18.carrier_payload_files===951,"Only pinned historical next18 primary supplies the local parent");
  req(S.accepted_next18_authority.optional_companion_available===false&&S.accepted_next18_authority.primary_binding_body==="ARTIFACT_ONLY"&&S.accepted_next18_authority.object_body==="ARTIFACT_ONLY","No nonexistent companion or acquired binary claim");
  req(accepted.final_context_objects===27&&Object.keys(accepted.final_context_records).length===66,"Genuine accepted next18 final27/66 epoch");
  for(const [needle,label]of [
    ['b == r["bound_parent"] and binding["compact_parent"] == r["bound_compact_parent"]',"Immutable whole parent/compact authority"],
    ['actual_paths == expected_paths and len(expected_paths) == 38',"Exact local evidence closure"],
    ['g.require_identity(record, b["carrier"]["archive_record"], "whole accepted next18 carrier")',"Whole held parent archive authenticated locally"],
    ['gate.protected_inputs[str(archive)] = record',"Whole historical carrier remains protected"],
    ['identity(carrier["files"][entry["primary_member"]]) == identity(entry["record"])',"Every selected parent file joins full binding"],
    ['identity(root_review["primary_binding_record"]) == identity(b["carrier_binding_record"])',"Root admission/full carrier binding join"],
    ['root_binding["accepted_a0"] == r["known_a0"]["accepted_binding"]',"Actual346 authority retained through original349"],
    ['effective[key] == root_binding[key]',"Only declared materialization fields differ"],
    ['receipt["compiler_observations"] == observations',"Both genuine original compiler observations"],
    ['printed == axiom_map("03-audit") == accepted["observed_axioms"]',"Source and full audit axiom sets agree"],
    ['before == prior_after and after == before',"Original replay/audit same-object epochs"],
    ['len(gate.objects) == 25 and len(gate.context_snapshot()) == 60',"Restoration begins at exact base25/60"],
    ['all(current[p] == old for p, old in old_current.items())',"Existing base epoch unchanged by restoration"],
    ['all(gate.objects[m] == old for m, old in old_objects.items())',"Accepted base objects unchanged"],
    ['"accepted_source_compiles": 0, "accepted_object_replays": 0, "accepted_full_audit_reruns": 0',"No accepted-core native calls"],
    ['"original_final27_context": prior_after',"Original parent epoch preserved separately"],
    ['"new_parent27_context_epoch": current',"Fresh restoration epoch recorded separately"]
  ])has(A,needle,label);
  for(const [needle,label]of [
    ['for row in self.scope["targets"]:',"Only selected fresh targets are scheduled"],
    ['for kind in ("compile", "replay", "audit"):',"Each fresh module has one full triple"],
    ['self.stage(number, kind, row, "NEW_SOURCE")',"Native engine receives only fresh classification"],
    ['observations["compile"] == observations["audit"]',"Source/audit complete axiom equality"],
    ['self.observed_compiler("before-native")',"Current compiler-before observation"],
    ['self.observed_compiler("after-native")',"Current compiler-after observation"],
    ['len(self.accepted) == 2 and len(self.objects) == 29 and len(final) == 72',"Final complete29/72 gate"],
    ['len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records)',"All six genuine native stages required"],
    ['all(self.objects[m] == old for m, old in self.parent_objects.items())',"No accepted object mutation"],
    ['self.protected_unchanged(full=True)',"Protected inputs checked after native work"],
    ['self.remaining()\n        self.status = "A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED"',"Resource cap checked before success"],
    ['"partial_object_presence_is_not_acceptance": True',"Partial binary presence cannot imply acceptance"],
    ['"FAILED_NO_FULL34_ACCEPTANCE"',"Failure remains explicit"],
    ['self.export("required", "attempt-result.json")',"Genuine final attempt always exported"]
  ])has(H,needle,label);
  const contract=JSON.parse(M.contract.raw);
  req(contract.raw_native_original_count===49&&contract.raw_native_originals.length===49&&new Set(contract.raw_native_originals).size===49,"Literal49 original success members");
  req(contract.current_binding_originals.count===2&&contract.current_binding_originals.outside_native49===true,"Two original binding bodies are a separate required host handoff");
  req(S.exporter_limits.raw_export_chunk_bytes===32768&&S.exporter_limits.raw_export_max_files>=49,"Existing bounded native exporter covers49");
  req(J.current_host===null&&J.current_source===null&&J.current_base===null&&J.current_run===null&&J.current_job===null&&J.current_carrier===null&&J.current_native_outputs===null,"No host, route or future runtime authority supplied by this component");
  const v=body(I.author_verifier,"Focused80 verifier","4fcb8290bdfc228aa6b79b133f174ad756cb3c35"),saved=body(I.author_checks,"Saved focused80 checks","1acd18f6cd966f8433a87e6ef6fce85c18cc80e2");
  const result=Function(v+";return verifyA0Full34BoundParentSource;")()(P,U),resultRaw=JSON.stringify(result,null,2)+"\n";
  req(result.check_count===80&&resultRaw===saved,"Only new focused80 reproduces byte-exactly once");
  req(Object.values(I.actions).every(v=>v===0),"No native/provider/archive/ref/old174 execution");
  return {schema:"p196-current-gaps-full34-independent-source-checks-v1",status:"PASS_FULL34_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND",check_count:checks.length,checks,
    scope:{modules:2,endpoints:2,arguments:34,native_stages:6,parent_objects:27,parent_files:66,initial_files:70,final_objects:29,final_files:72,local_parent_files:38,native_raw:49,external_bindings:2},
    inverse:inv.counts,parent_amendment:delta.counts,
    author_reproduction:{focused_checks:80,invocations:1,exact:true,record:id(resultRaw),retained174_reruns:0},
    selected:J.selected,current_execution:null,original_archive_and_object_bytes_held:false,actions:I.actions,
    source_involvement:I.source_involvement,
    qualification:"Static full-component and exact original-producer schema review. All proof/audit bytes and standard native helpers remain literal. The next host must supply all38 genuine local parent files and the held complete next18 primary, plus separately export both current bindings. No current full34 proof/native acceptance or provider route is granted."};
}
