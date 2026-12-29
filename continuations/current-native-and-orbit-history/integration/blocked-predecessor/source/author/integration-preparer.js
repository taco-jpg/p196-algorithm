"use strict";
/*
Fixed chained-progress integration preparation. Pure JavaScript; no I/O.
No afterimages can be emitted without the exact donor DATA selection accepted by
the pinned native preparer and an explicitly selected complete producer SOURCE.
Output is SOURCE only. It does not issue acceptance, controls, grants or a run.
*/
return function chainedProgressIntegration(H) {
 const P={
  final11:{bytes:1465231,git_blob:"e9503d6aef7bea19c42279ae2683d6cc7af08a89",sha256:"8970cf0f70d2e0e1c757052903c1ffd3c7e7973a58059bec4fb5a7a0b7af81ea"},
  consumer:{bytes:2665346,git_blob:"8531de12e588fabf9b47efa9ed2dc43153a4b2f2",sha256:"b31ab13a671fed65a84092677a9ea7dd75bc7d856feff42acea27924f7846203"},
  progressFixtures:{bytes:1448809,git_blob:"2c2a0ab6f470cdea2922d700d10ba306e2f33497",sha256:"9c272bf273c1ab66300d13d7d53874e8bf199a26a837b692871dfb6d785ecf93"},
  nativeSource:{bytes:1829678,git_blob:"937856e7a0c7e9d18cf0d76bd3d5bdf5d844900d",sha256:"4a1da58cd58d9d5d7fd0ca653ed6807f412b3d77baf04556bec822897c3c1405"},
  nativePreparer:{bytes:29587,git_blob:"5062ff9314933af0b1a79ce1dc0355fc879feab3",sha256:"a013f0ea93bd9baf86b021d90c5c8e7400ab8cde979fccf220c4bc7de161dade"},
  donorBinding:{bytes:13501130,git_blob:"741fefc214d940e85ecf3bd9eea53390009b47c9",sha256:"5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"},
  actual31:{bytes:4756,git_blob:"92aed8b2abfb2f80527bca430471e6fe2e58e92b",sha256:"713188fddc7bc8394d75d8d91ab4d6995fa26573e1bab0f81747f9d702bdd233"}
 };
 const TARGET={run_id:"52441574576",attempt:1,controller_commit:"bae9e5842ea58076f1ebaaca102e8846daa67429",job_id:"162225651832"};
 const COUNTS={active_modules:7492,mathematical_inputs:8181,native_inputs:8185,registered_endpoints:13362,registered_projects:685,registry_fragments:685,tracked_files:36503};
 const need=(ok,msg)=>{if(!ok)throw Error(msg);};
 const copy=v=>JSON.parse(JSON.stringify(v));
 const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 function canonical(v){
  if(v===null||typeof v!=="object")return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";
  return "{"+Object.keys(v).sort().map(k=>canonical(k)+":"+canonical(v[k])).join(",")+"}";
 }
 const eq=(a,b)=>canonical(a)===canonical(b);
 function parse(raw){
  need(typeof raw==="string","Complete JSON text missing");const out=JSON.parse(raw);let i=0;
  const ws=()=>{while(i<raw.length&&/\s/.test(raw[i]))i++;};
  function str(){const start=i++;while(i<raw.length){const c=raw[i++];if(c==="\\"){i++;continue;}if(c==='"')return JSON.parse(raw.slice(start,i));}throw Error("Unterminated JSON string");}
  function val(){ws();const c=raw[i];if(c==="{"){i++;ws();const keys=new Set();if(raw[i]==="}"){i++;return;}for(;;){ws();need(raw[i]==='"',"JSON object key");const k=str();need(!keys.has(k),"Duplicate JSON key");keys.add(k);ws();need(raw[i++]===":","JSON colon");val();ws();if(raw[i]==="}"){i++;return;}need(raw[i++]===",","JSON comma");}}
   if(c==="["){i++;ws();if(raw[i]==="]"){i++;return;}for(;;){val();ws();if(raw[i]==="]"){i++;return;}need(raw[i++]===",","JSON array comma");}}
   if(c==='"'){str();return;}while(i<raw.length&&!/[\s,\]}]/.test(raw[i]))i++;}
  val();ws();need(i===raw.length,"Trailing JSON");return out;
 }
 function valid(p,max=16*1024**2){need(p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=max&&/^[a-f0-9]{64}$/.test(p.sha256)&&/^[a-f0-9]{40}$/.test(p.git_blob),"Complete bounded pin required");}
 function auth(raw,p,max){valid(p,max);need(typeof raw==="string"&&eq(H.pin(raw),pin(p)),"Whole input identity differs: "+p.git_blob);return parse(raw);}
 function exactRecord(r){need(r&&typeof r.complete_utf8==="string","Complete record required");auth(r.complete_utf8,r.identity);return r.complete_utf8;}
 function rec(path,text){return {path,identity:H.pin(text),complete_utf8:text};}
 function py(v){if(v===null)return "None";if(v===true)return "True";if(v===false)return "False";if(Array.isArray(v))return "["+v.map(py).join(", ")+"]";if(typeof v==="object")return "{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";return JSON.stringify(v);}
 function functionText(raw,name){
  const m=new RegExp("^def "+name+"\\(","m").exec(raw);need(m,"Function missing: "+name);
  const lines=raw.slice(m.index).split(/(?<=\n)/);let size=lines[0].length;
  for(let j=1;j<lines.length;j++){if(lines[j].trim()&&!/^\s/.test(lines[j])&&!lines[j].startsWith("#"))break;size+=lines[j].length;}
  return raw.slice(m.index,m.index+size);
 }
 function methods(raw){
  const hits=[...raw.matchAll(/^    def (test_[A-Za-z0-9_]+)\(self\):/gm)],o={};
  for(let i=0;i<hits.length;i++){const rest=raw.slice(hits[i].index);const next=i+1<hits.length?hits[i+1].index:raw.indexOf("\ndef ",hits[i].index);
   o[hits[i][1]]=raw.slice(hits[i].index,next<0?raw.length:next);}
  return o;
 }
 function once(raw,a,b,label){need(a!==b&&raw.split(a).length===2,"Exact unique preimage: "+label);return raw.replace(a,b);}
 function line(raw,name,value){const matches=raw.split("\n").filter(x=>x.startsWith(name+" = "));need(matches.length===1,"Exact constant "+name);return once(raw,matches[0],name+" = "+value,name);}
 function mapRecords(doc,kind){
  const out={};for(const r of doc.records){
   const body=r.complete_utf8??r.body;need(typeof body==="string"&&eq(H.pin(body),pin(r.identity)),"Whole inline record");
   const names=kind==="consumer"?r.roles:[r.path??r.role];
   for(const name of names){need(typeof name==="string"&&!out[name],"Unique named record");out[name]={body,identity:pin(r.identity)};}
  }return out;
 }
 function inputs(i){
  need(i&&typeof i==="object","Input object required");
  const fdoc=auth(i.final11_source_utf8,P.final11),cdoc=auth(i.consumer_source_utf8,P.consumer),pdoc=auth(i.progress_fixture_source_utf8,P.progressFixtures);
  const ndoc=auth(i.native_source_utf8,P.nativeSource),actual31=auth(i.historical_actual31_utf8,P.actual31);
  need(actual31.decision==="ACCEPT_EXACT_CURRENT_31_SOURCE_FIXTURE_EXECUTION"&&actual31.actual_fixture_methods===31&&actual31.native_acceptance===false,"Historical exact31 receipt differs");
  const f=mapRecords(fdoc,"final"),c=mapRecords(cdoc,"consumer"),pf=mapRecords(pdoc,"final"),n=mapRecords(ndoc,"native");
  need(eq(actual31.accepted_subjects["core/controls/final11.py"],f["after/core/controls/final11.py"].identity)&&eq(actual31.accepted_subjects["core/controls/final11-plan.json"],f["after/core/controls/final11-plan.json"].identity)&&eq(actual31.accepted_subjects["host/source/host_final11.py"],f["after/host/source/host_final11.py"].identity),"No current31 identity transfer");
  const vf=functionText(c["current/consumer/package_native_evidence.py"].body,"validate_full_progress");
  need(vf===functionText(f["after/core/controls/final11.py"].body,"validate_full_progress"),"Shared validator before-body differs");
  for(const name of ["validate_full_progress_metadata","validate_full_current_policy_tests"])
   need(functionText(c["current/consumer/package_native_evidence.py"].body,name)===functionText(f["after/core/controls/final11.py"].body,name),"Literal shared helper differs");
  const plan=parse(f["after/core/controls/final11-plan.json"].body);
  need(plan.maintenance.collected_count===undefined||plan.maintenance.collected_count===1016,"Discovery count mismatch");
  need(eq(plan.native_evidence.progress_mode_boundary.frozen_source.counts,COUNTS),"Frozen native counts differ");
  need(Object.keys(methods(f["after/source-tests/test_final11_fresh_scope.py"].body)).length===14&&Object.keys(methods(pf["fixture/source-tests/test_final11_progress_admission.py"].body)).length===17,"Exact14+17 methods");
  return {fdoc,cdoc,pdoc,ndoc,actual31,f,c,pf,n,plan,validator:vf};
 }
 function inspect(i){
  const s=inputs(i);
  return {schema:"p196.chained-progress.integration-preparation.v1",status:"INERT_DATA_AND_REVIEW_SELECTION_REQUIRED",
   predecessors:{Final11:P.final11,consumer:P.consumer,producer:P.nativeSource,historical_exact31:P.actual31},donor_binding:P.donorBinding,target:TARGET,
   exact_frozen_counts:COUNTS,discovery_identity_preserved:s.plan.maintenance,
   fixed_incompatibilities:["Exact old donor constant","Old23/25-to26/28 policy pair","Old fresh-to-progress gate pair","Complete fresh-project-cache prior execution equality","Literal50-member donor inventory","Transitive producer/consumer/core/host/plan identities"],
   data_gate:"Invoke only the pinned native preparer with the same exact ten donor roles and genuine Root/independent DATA selection.",
   producer_gate:"A separate Root-issued reviewed-producer-selection must name the complete producer SOURCE, complete reviewed manifest/contract/role-interface/binding-template, exact generated controls, and genuine source reviews.",
   current_DATA:null,current_marker:null,current_member_count:null,current_producer_SOURCE:null,current_consumer_SOURCE:null,current_Final11_SOURCE:null,
   actual_new31:null,actual_consumer19:null,actual_native:null,actual_authority:null,actual_controller:null,actual_run:null,
   unchanged:["7492 fresh official replays","accepted_unchanged=0","five fresh audits","all68 required originals plus only the census-bound ledger","92/93 consumer roles under161;95/96 Final11 aliases under192","103 Python/113 tools and exact1016 discovery identity","all existing runtime, byte, process, per-file and timeout ceilings"]};
 }

 function completedProducerManifest(prepared,roleIdentity){
  const manifest=parse(prepared.complete_utf8);
  manifest.original_role_interface=pin(roleIdentity);
  return rec("source-manifest.json",canonical(manifest)+"\n");
 }
 function producerSelection(i,s,np){
  need(i.producer_selection&&i.producer_source&&i.producer_root_review&&i.producer_independent_review,"Reviewed producer selection is absent");
  const sel=auth(exactRecord(i.producer_selection),i.producer_selection.identity);
  need(eq(Object.keys(sel).sort(),["schema","status","issuer","producer_source","root_source_review","independent_source_review","native_preparation_helper","donor_data_selection","expected_binding","actual_authority","actual_controller","actual_run","actual_native"].sort()),"Exact producer selection field domain");
  need(sel.schema==="p196.chained-progress.reviewed-producer-selection.v1"&&sel.status==="EXACT_REVIEWED_SOURCE_ONLY"&&sel.issuer==="/root","Exact Root SOURCE-only selection required");
  need(eq(sel.producer_source,i.producer_source.identity)&&eq(sel.root_source_review,i.producer_root_review.identity)&&eq(sel.independent_source_review,i.producer_independent_review.identity)&&eq(sel.native_preparation_helper,P.nativePreparer)&&eq(sel.donor_data_selection,i.native_inputs.selection.identity)&&eq(sel.expected_binding,np.exact_binding_derivation.new_binding_identity),"Producer/DATA/derivation selection differs");
  for(const k of ["actual_authority","actual_controller","actual_run","actual_native"])need(sel[k]===null,"Future execution must remain null");
  const pr=auth(exactRecord(i.producer_source),i.producer_source.identity);
  const rr=auth(exactRecord(i.producer_root_review),i.producer_root_review.identity),ir=auth(exactRecord(i.producer_independent_review),i.producer_independent_review.identity);
  function containsPin(x,p){if(x&&typeof x==="object"){if(x.git_blob===p.git_blob&&x.bytes===p.bytes&&x.sha256===p.sha256)return true;return Object.values(x).some(v=>containsPin(v,p));}return false;}
  const approved=r=>[r.status,r.decision].some(v=>typeof v==="string"&&/^(PASS(?:_|$)|ACCEPT(?:_|$)|APPROVED(?:_|$))/.test(v));
  need(approved(rr)&&approved(ir),"Current producer SOURCE reviews must explicitly accept");
  need(containsPin(rr,i.producer_source.identity)&&containsPin(ir,i.producer_source.identity),"Complete source reviews must bind the exact new producer");
  need(rr.issuer==="/root"||rr.reviewer_task==="/root"||rr.author==="/root","Root review issuer differs");
  const rows={};for(const r of pr.records||[]){const raw=r.complete_utf8??r.body;need(typeof raw==="string"&&eq(H.pin(raw),pin(r.identity)),"Complete producer record");for(const role of r.roles??[r.role??r.path]){need(typeof role==="string"&&!rows[role],"Unique producer role");rows[role]={body:raw,identity:pin(r.identity)};}}
  function row(n){const r=rows[n]??rows["current/"+n];need(r,"Missing complete producer role: "+n);return r;}
  for(const c of np.controls)need(row(c.role).body===c.complete_utf8,"Producer control differs from native preparation: "+c.role);
  const completedManifest=completedProducerManifest(np.manifest,row("role-interface.json").identity);
  need(row("source-manifest.json").body===completedManifest.complete_utf8&&row("donor.json").body===np.donor.complete_utf8,"Exact deterministically completed manifest/donor required");
  const donor=parse(np.donor.complete_utf8),manifest=parse(completedManifest.complete_utf8);
  const contract=parse(row("contract.json").body),roles=parse(row("role-interface.json").body),template=parse(row("binding-template.json").body);
  const oldContract=parse(s.n["contract.json"].body),oldRoles=parse(s.n["role-interface.json"].body),oldTemplate=parse(s.n["binding-template.json"].body);
  for(const k of ["budgets","canonical_verifier","canonical_verifier_delta","current_census_context","historical_census_context","historical_native","literal_audits","mode","policy","requirements","runtime_fit"])
   need(eq(contract[k],oldContract[k]),"Producer protected contract field changed: "+k);
  need(eq(contract.source_manifest,completedManifest.identity)&&eq(contract.controls.source,completedManifest.identity)&&contract.controls.files===12&&contract.controls.synthetic_tests===40&&contract.controls.actual_tests===null&&contract.controls.actual_syntax===null,"Exact producer controls contract");
  need(eq(contract.progress_donor,donor)&&eq(contract.original_role_interface,row("role-interface.json").identity),"Producer donor/interface join");
  const expectedAuthority={...oldContract.authority,assembly_fence:29,transport_fence:31};
  need(eq(contract.authority,expectedAuthority)&&contract.source_binding===null&&Object.values(contract.actual).every(x=>x===null),"No inherited authority/native binding");
  for(const k of ["counts","active_mode","required_original_roles","required_full_roles","optional_original_roles","full_aliases","fresh_literals","full22_literal_audit","build_streams","schemas","runtime_command_logs"])
   need(eq(roles[k],oldRoles[k]),"Producer role interface changed: "+k);
  need(eq(roles.existing_donor_input_roles,Object.fromEntries(Object.entries(donor.files).map(([n,x])=>[n,x.identity]))),"Ten exact current donor role identities");
  const controls=Object.fromEntries(manifest.files.map(x=>[x.path,{bytes:x.bytes,sha256:x.sha256}]));
  need(eq(template.control_files,controls)&&eq(template.compiler_policy_execution.donor,donor)&&template.compiler_policy_execution.mode==="same-policy-build-progress"&&template.compiler_policy_execution.fresh_official_replays_required===7492&&template.compiler_policy_execution.accepted_unchanged_count_required===0,"Future execution template requires exact fresh progress mode");
  need(template.source===null&&eq(template.runtime_contract,oldTemplate.runtime_contract)&&eq(template.native_command,oldTemplate.native_command)&&template.candidate_commit===oldTemplate.candidate_commit&&template.candidate_tree===oldTemplate.candidate_tree&&template.cache_epoch===oldTemplate.cache_epoch&&template.main_updated===false,"No native source/runtime rewrite");
  const expectedExecution=copy(oldTemplate.compiler_policy_execution);expectedExecution.donor=copy(donor);
  need(eq(template.compiler_policy_execution,expectedExecution),"Complete future execution template changed outside donor");
  return {sel,rows,row,donor,manifest,contract,roles,template,controls};
 }
 function pair(path,before,after,notes=[]){
  need(before!==after,"No-op correspondence");
  let left=0;while(left<before.length&&left<after.length&&before[left]===after[left])left++;
  if(left>0&&/[\uDC00-\uDFFF]/.test(before[left]||""))left--;
  let end=0;while(end<before.length-left&&end<after.length-left&&before[before.length-1-end]===after[after.length-1-end])end++;
  if(end>0&&/[\uDC00-\uDFFF]/.test(before[before.length-end]||""))end--;
  const head=before.slice(0,left),remove=before.slice(left,before.length-end),insert=after.slice(left,after.length-end);
  const offset=H.utf8(head).length;
  need(head+insert+before.slice(before.length-end)===after&&after.slice(0,left)+remove+after.slice(after.length-end)===before,"Whole reversible correspondence");
  return {path,before:rec("before/"+path,before),after:rec("after/"+path,after),notes,
   forward:[{offset,remove,insert}],inverse:[{offset,remove:insert,insert:remove}],coordinate:"UTF8 bytes; complete literal bodies retained"};
 }
 function encoding(raw){const d=parse(raw),formats=[v=>JSON.stringify(v,null,2)+"\n",v=>JSON.stringify(v)+"\n",v=>canonical(v)+"\n",v=>JSON.stringify(v,null,2),v=>JSON.stringify(v),v=>canonical(v)];const f=formats.find(fn=>fn(d)===raw);need(f,"Unsupported exact JSON serialization");return f;}
 function namedConstant(raw,name,value){return line(raw,name,py(value));}
 function replaceValidator(before,priorExecution,oldControls,newControls,memberCount){
  need(Number.isSafeInteger(memberCount)&&memberCount>0&&memberCount<=128,"Exact observed member count");
  let out=before;
  const originalPolicy="    need(old[\"control_files\"].get(policy_name) == {'bytes': 22363, 'sha256': 'f8ecfb8c758e9ae8e9d595c7e1472d213ccdb90092ec6079a8744d004b69b031'}\n         and binding[\"control_files\"].get(policy_name) == {'bytes': 22363, 'sha256': 'ae6c7974da1e6b933aeebf97fccc18667ba027cd8d1ba3ba108284fb6d87e505'},\n         \"Only the exact donor23/25 to current26/28 policy transition is admitted\")";
  const nextPolicy='    need(old["control_files"].get(policy_name) == '+py(oldControls["compiler_policy_transition.py"])+'\n         and binding["control_files"].get(policy_name) == '+py(newControls["compiler_policy_transition.py"])+',\n         "Only the exact donor26/28 to current29/31 policy transition is admitted")';
  out=once(out,originalPolicy,nextPolicy,"exact policy pair");
  const originalGate="    need(old[\"control_files\"].get(gate_name) == {'bytes': 31662, 'sha256': '52aafc34880c7de13328ab7652e4d4cf00819df13aebba36a8da9ed63945cc17'}\n         and binding[\"control_files\"].get(gate_name) == {'bytes': 31692, 'sha256': '4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093'},\n         \"Only the reviewed complete-contract mode gate transition is admitted\")";
  need(eq(oldControls["final_full_gate.py"],newControls["final_full_gate.py"]),"Complete-contract gate must remain literal");
  out=once(out,originalGate,'    need(old["control_files"].get(gate_name) == '+py(oldControls["final_full_gate.py"])+'\n         and binding["control_files"].get(gate_name) == '+py(newControls["final_full_gate.py"])+',\n         "The reviewed complete-contract gate is literal on both sides")',"literal gate pair");
  const start=out.indexOf('    need(prior_execution == {'),end=out.indexOf('    members = donor["member-inventory.json"].get("members")',start);
  need(start>=0&&end>start,"Complete prior execution preimage");
  const old=out.slice(start,end);
  need(old.includes('"mode": "fresh-project-cache"')&&old.includes('"native_acceptance": False}'),"Exact original fresh contract");
  const next='    need(prior_execution == FULL_PROGRESS_PRIOR_EXECUTION\n         and prior_execution.get("schema") == "p196.compiler-policy.same-policy-full-continuation.v1"\n         and prior_execution.get("mode") == "same-policy-build-progress"\n         and prior_execution.get("source_state_sha256") == fingerprint(old["source"])\n         and prior_execution.get("fresh_official_replays_required") == FULL_MODULES\n         and prior_execution.get("accepted_unchanged_count_required") == 0\n         and prior_execution.get("inherited_replay_acceptance") is False\n         and prior_execution.get("native_acceptance") is False,\n         "The exact complete prior same-source progress execution differs")\n';
  out=once(out,old,next,"complete prior progress equality");
  out=once(out,'type(members) is list and len(members) == 50','type(members) is list and len(members) == FULL_PROGRESS_DONOR_MEMBER_COUNT',"observed archive count");
  out=once(out,'donor["member-inventory.json"].get("regular_members") == 50','donor["member-inventory.json"].get("regular_members") == FULL_PROGRESS_DONOR_MEMBER_COUNT',"observed regular count");
  return out;
 }
 function adaptFixture(before){
  let out=before;
  const begin=out.indexOf("    old['compiler_policy_execution']=dict(schema='p196.compiler-policy.fresh-full-execution.v1',"),end=out.indexOf("    original_runtime=runtime_record()",begin);
  need(begin>=0&&end>begin,"Fixture prior execution preimage");
  out=once(out,out.slice(begin,end),"    expected_prior_execution=copy.deepcopy(C.FULL_PROGRESS_PRIOR_EXECUTION)\n    expected_prior_execution['source_state_sha256']=C.fingerprint(state)\n    expected_prior_execution['fresh_official_replays_required']=C.FULL_MODULES\n    old['compiler_policy_execution']=copy.deepcopy(expected_prior_execution)\n","synthetic exact prior execution");
  out=once(out,"range(50-len(members))","range(C.FULL_PROGRESS_DONOR_MEMBER_COUNT-len(members))","synthetic exact archive population");
  out=once(out,"regular_members=50,members=members)","regular_members=C.FULL_PROGRESS_DONOR_MEMBER_COUNT,members=members)","synthetic exact regular population");
  out=once(out,"before=before,source_root=root,donor_config=config)","before=before,source_root=root,donor_config=config,expected_prior_execution=expected_prior_execution)","owned expected execution");
  out=once(out,"    with mock.patch.object(C,'FULL_PROGRESS_DONOR',f['donor_config']):\n        C.validate_full_progress(**{k:v for k,v in f.items() if k!='donor_config'})","    with mock.patch.object(C,'FULL_PROGRESS_DONOR',f['donor_config']), \\\n         mock.patch.object(C,'FULL_PROGRESS_PRIOR_EXECUTION',f['expected_prior_execution']):\n        C.validate_full_progress(**{k:v for k,v in f.items() if k not in ('donor_config','expected_prior_execution')})","actual validator with owned synthetic expected source");
  out=once(out,"lambda d:d['final-binding.json']['compiler_policy_execution'].update(mode='same-policy-build-progress')]",[
   "lambda d:d['final-binding.json']['compiler_policy_execution'].update(mode='fresh-project-cache'),",
   "          lambda d:d['final-binding.json']['compiler_policy_execution'].update(inherited_replay_acceptance=True),",
   "          lambda d:d['final-binding.json']['compiler_policy_execution'].update(source_state_sha256='0'*64),",
   "          lambda d:d['final-binding.json']['compiler_policy_execution']['donor'].update(controller_commit='0'*40),",
   "          lambda d:d['final-binding.json']['compiler_policy_execution'].update(unbound_extra=True)]"
  ].join("\n"),"complete prior contract negatives");
  const errorType=before.includes("class Final11ProgressAdmissionTests")?"RuntimeError":"ValueError";
  const oldHash="        f=fixture();f['actual']['donor/final-verification.json']+=b' '\n        with self.assertRaises("+errorType+"):check_fixture(f)";
  const newHash=oldHash+"\n"+[
   "        for mode in ('regular-count','missing-member','duplicate-member'):",
   "            f=fixture()",
   "            inv=json.loads(f['actual']['donor/member-inventory.json'])",
   "            if mode=='regular-count':inv['regular_members']-=1",
   "            elif mode=='missing-member':inv['members'].pop();inv['regular_members']-=1",
   "            else:inv['members'][-1]=copy.deepcopy(inv['members'][0])",
   "            body=encoded(inv)",
   "            f['actual']['donor/member-inventory.json']=body",
   "            f['donor_config']['files']['member-inventory.json']['identity']=C.identity(body)",
   "            with self.subTest(mode=mode),self.assertRaises("+errorType+"):check_fixture(f)"
  ].join("\n");
  out=once(out,oldHash,newHash,"inventory shape negatives after exact synthetic repinning");
  const a=methods(before),b=methods(out);
  need(eq(Object.keys(a),Object.keys(b)),"Fixture names changed");
  need(eq(Object.keys(a).filter(n=>a[n]!==b[n]).sort(),["test_failed_donor_cannot_be_relabelled_as_success_or_replay","test_original_member_body_hashes_cannot_be_replaced"].sort()),"Only two existing methods may extend");
  return out;
 }

 function assemble(i,s,np,selected,prior){
  const originals={},current={},pairs=[],registry={};
  const oldDonor=parse(s.n["donor.json"].body),donor=selected.donor;
  const inventory=parse(i.native_inputs.donor_records["member-inventory.json"].complete_utf8);
  const memberCount=inventory.members.length;
  need(memberCount===inventory.regular_members&&Number.isSafeInteger(memberCount)&&memberCount>0&&memberCount<=128,"Observed inventory count only");
  const priorExecution=prior.compiler_policy_execution,oldControls=prior.control_files;
  need(priorExecution.mode==="same-policy-build-progress"&&eq(priorExecution.donor,oldDonor)&&priorExecution.fresh_official_replays_required===7492&&priorExecution.accepted_unchanged_count_required===0&&priorExecution.inherited_replay_acceptance===false&&priorExecution.native_acceptance===false,"Exact prior complete progress contract");
  function addOriginal(name,r){need(!originals[name],"Duplicate work path");originals[name]={body:r.body,identity:pin(r.identity)};current[name]=r.body;}
  for(const [name,r]of Object.entries(s.c))if(name.startsWith("current/")&&!["current/correspondence.json","current/author-checks.json","current/native-request.template.json"].includes(name))addOriginal("consumer/"+name.slice(8),r);
  addOriginal("consumer/author/test_continuation_consumer.py",s.c["author/test_continuation_consumer.py"]);
  for(const [name,r]of Object.entries(s.f))if(name.startsWith("after/"))addOriginal("final11/"+name.slice(6),r);
  for(const [name,r]of Object.entries(s.pf))if(name.startsWith("fixture/"))addOriginal("final11/"+name.slice(8),r);
  function register(before,after,subject){
   if(eq(before,after))return;
   const k=before.git_blob;need(!registry[k]||eq(registry[k].after,after),"One old identity maps to two different afterimages");
   registry[k]={before:pin(before),after:pin(after),subject};
  }
  function assign(name,body,notes=[]){need(originals[name],"Unknown work path");current[name]=body;register(originals[name].identity,H.pin(body),name);return H.pin(body);}
  const producerPairs=[
   [P.nativeSource,i.producer_source.identity,"new reviewed producer SOURCE"],
   [s.n["source-manifest.json"].identity,selected.row("source-manifest.json").identity,"new producer manifest"],
   [s.n["contract.json"].identity,selected.row("contract.json").identity,"new producer contract"],
   [s.n["role-interface.json"].identity,selected.row("role-interface.json").identity,"same role domain/new donor tuple interface"],
   [s.n["binding-template.json"].identity,selected.row("binding-template.json").identity,"new inert execution template"],
   [s.n["donor.json"].identity,np.donor.identity,"current observed failed donor"]
  ];
  for(const [a,b,n]of producerPairs)register(a,b,n);
  for(const p of np.controls)register(s.n[p.role].identity,p.identity,"new producer control "+p.role);
  for(const [name,r]of Object.entries(oldDonor.files))register(r.identity,donor.files[name].identity,"current donor original "+name);
  register(s.c["evidence/producer-independent-review.json"].identity,i.producer_independent_review.identity,"genuine new producer peer");
  register(s.c["evidence/donor-DATA-independent-review.json"].identity,i.native_inputs.independent_data_review.identity,"genuine current DATA peer");
  register(s.c["evidence/donor-Root-adoption.json"].identity,i.native_inputs.root_data_adoption.identity,"genuine current Root DATA");
  const retiredConsumerReviews=[s.plan.native_evidence.progress_mode_boundary.current_consumer_independent_SOURCE,s.plan.native_evidence.progress_mode_boundary.current_consumer_Root_SOURCE];
  function update(v,path="",notes=[]){
   if(!v||typeof v!=="object")return v;
   if(retiredConsumerReviews.some(p=>p&&v.git_blob===p.git_blob&&v.bytes===p.bytes&&v.sha256===p.sha256)){notes.push({pointer:path,change:"Old consumer SOURCE review retained only as history; current review is null"});return null;}
   if(eq(v,oldDonor)){notes.push({pointer:path,change:"exact failed donor object"});return copy(donor);}
   const r=registry[v.git_blob];
   if(r){for(const k of ["bytes","sha256","git_blob"])if(Object.hasOwn(v,k)){need(v[k]===r.before[k],"Inconsistent old pin "+path+"/"+k);v[k]=r.after[k];}notes.push({pointer:path,subject:r.subject,before:r.before,after:r.after});}
   else if(!Array.isArray(v)&&!Object.hasOwn(v,"git_blob")&&Object.hasOwn(v,"bytes")&&Object.hasOwn(v,"sha256")){
    const matches=Object.values(registry).filter(r=>r.before.bytes===v.bytes&&r.before.sha256===v.sha256);
    if(matches.length){need(matches.every(x=>x.after.bytes===matches[0].after.bytes&&x.after.sha256===matches[0].after.sha256),"Ambiguous pair pin");v.bytes=matches[0].after.bytes;v.sha256=matches[0].after.sha256;}
   }
   for(const[k,x]of Object.entries(v)){
    if(/historical|preserved|predecessor|unavailable/.test(k))continue;
    if(k==="current_consumer_independent_SOURCE"||k==="current_consumer_Root_SOURCE"){v[k]=null;continue;}
    v[k]=update(x,path+"/"+k,notes);
   }
   return v;
  }
  function jsonFile(name,change){
   const raw=originals[name].body,notes=[],d=update(parse(raw),"",notes);if(change)change(d,notes);assign(name,encoding(raw)(d),notes);return d;
  }
  function compactPin(p){return JSON.stringify(pin(p));}
  function simpleHeaders(name,fields){let raw=originals[name].body;for(const [key,val]of Object.entries(fields))raw=namedConstant(raw,key,val);assign(name,raw);}
  const nextValidator=replaceValidator(s.validator,priorExecution,oldControls,selected.controls,memberCount);
  const consumerCore="consumer/consumer/package_native_evidence.py";
  let core=current[consumerCore];
  core=namedConstant(core,"FULL_PRODUCER_MANIFEST",selected.row("source-manifest.json").identity);
  core=namedConstant(core,"FULL_PRODUCER_CONTRACT",selected.row("contract.json").identity);
  core=namedConstant(core,"FULL_CONTROL_FILES",selected.controls);
  core=namedConstant(core,"FULL_PROGRESS_DONOR",donor);
  core=once(core,"FULL_PROGRESS_DONOR = "+py(donor)+"\n","FULL_PROGRESS_DONOR = "+py(donor)+"\nFULL_PROGRESS_PRIOR_EXECUTION = "+py(priorExecution)+"\nFULL_PROGRESS_DONOR_MEMBER_COUNT = "+memberCount+"\n","literal prior execution/count constants");
  core=once(core,s.validator,nextValidator,"shared strict progress validator");
  const helperPin=assign(consumerCore,core);
  simpleHeaders("consumer/consumer/bootstrap_native.py",{HELPER:helperPin,FULL_PRODUCER_MANIFEST:selected.row("source-manifest.json").identity,FULL_PRODUCER_CONTRACT:selected.row("contract.json").identity,FULL_PROGRESS_DONOR:donor});
  simpleHeaders("consumer/consumer/export_successful_outputs.py",{HELPER:helperPin,FULL_PROGRESS_DONOR:donor});
  const exporterPin=H.pin(current["consumer/consumer/export_successful_outputs.py"]);
  assign("consumer/consumer/preserve_outputs.py",once(current["consumer/consumer/preserve_outputs.py"],"SUCCESS_EXPORT_SHA256 = '"+s.c["current/consumer/export_successful_outputs.py"].identity.sha256+"'","SUCCESS_EXPORT_SHA256 = '"+exporterPin.sha256+"'","strict current exporter digest"));
  const bootstrapPin=H.pin(current["consumer/consumer/bootstrap_native.py"]),oldBootstrap=s.c["current/consumer/bootstrap_native.py"].identity;
  assign("consumer/consumer/workflow.yml.in",once(current["consumer/consumer/workflow.yml.in"],'expected = ("'+oldBootstrap.sha256+'", '+oldBootstrap.bytes+')','expected = ("'+bootstrapPin.sha256+'", '+bootstrapPin.bytes+')',"strict current bootstrap tuple"));
  assign("consumer/author/test_continuation_consumer.py",adaptFixture(current["consumer/author/test_continuation_consumer.py"]));
  const fixturePin=H.pin(current["consumer/author/test_continuation_consumer.py"]);
  const historicalFixture=copy(parse(s.c["current/consumer-manifest.json"].body).author_regression_fixture);
  const historicalConsumer=c=>({source:P.consumer,actual_local_synthetic_validation:copy(s.cdoc.actual_local_synthetic_validation),qualification:"Only the exact old source identities were executed. No result transfers to a changed body.",...c});
  jsonFile("consumer/consumer-manifest.json",d=>{
   d.author_task="/root/portable_final_gate_context";d.source_only=true;
   for(const [name,row]of Object.entries(d.files))Object.assign(row,H.pin(current["consumer/consumer/"+name]));
   d.producer_source=pin(i.producer_source.identity);d.producer_independent_SOURCE=pin(i.producer_independent_review.identity);
   d.historical_8531_author_regression_fixture=historicalFixture;
   d.author_regression_fixture={source:fixturePin,actual_local_receipt:null,methods:19,production_helper_execution:false,native_execution:false,controller_execution:false};
   d.donor_DATA={identity:pin(i.native_inputs.root_data_adoption.identity),native_acceptance:false,cache_restoration_acceptance:false};
   d.chained_progress_preparation={fixed_donor:TARGET,whole_prior_execution:pin(P.donorBinding),actual_member_count:memberCount,selected_producer:i.producer_selection.identity,actual_source_approval:null,actual_current_tests:null,actual_execution:null};
  });
  jsonFile("consumer/consumer-contract.json",d=>{
   d.author_task="/root/portable_final_gate_context";
   d.historical_8531_synthetic_validation=copy(parse(s.c["current/consumer-contract.json"].body).actual_python_syntax_or_tests);
   d.actual_python_syntax_or_tests={scope:"CURRENT_SOURCE_ONLY_UNEXECUTED",methods:19,receipt:null,fixture:fixturePin,production_helper_execution:false,native_execution:false};
   d.historical_8531_continuation_boundary=copy(parse(s.c["current/consumer-contract.json"].body).continuation_boundary);
   d.continuation_boundary.donor_failure="Run52441574576/1 timed out at18480 seconds. Its complete progress execution and every earlier failed donor remain historical failure; no replay/native success is inherited.";
   d.continuation_boundary.actual_byte_fit=null;d.continuation_boundary.actual_input=null;d.continuation_boundary.actual_authority=null;d.continuation_boundary.actual_outputs=null;
   need(d.fresh_full.source_binding===null&&d.fresh_full.source_binding_byte_identity===null,"Future successful binding must stay null");
  });
  jsonFile("consumer/consumer-recipe.json",d=>{
   d.author_task="/root/portable_final_gate_context";
   d.historical_8531_author_regression_execution=copy(parse(s.c["current/consumer-recipe.json"].body).author_regression_execution);
   d.author_regression_execution={...d.author_regression_execution,fixture:fixturePin,receipt:null};
   d.current_consumer_admission=copy(parse(current["consumer/consumer-contract.json"]).continuation_boundary);
   d.steps[5].details=once(d.steps[5].details,"assembly26/transport28","assembly29/transport31","current prospective policy ownership");
  });
  for(const n of ["baseline-only-native-request.template.json","helper-source-review.template.json","seed.template.json","source-review.template.json","consumer/helper-input-review.template.json","consumer/input-review.template.json"])jsonFile("consumer/"+n);
  let readme=current["consumer/README.md"];
  const paragraph=readme.split("\n\n")[2];
  need(paragraph.startsWith("The producer may retain authenticated build bytes from failed run52378968694/1."),"Exact historical README paragraph");
  readme=once(readme,paragraph,"The prospective producer may retain only authenticated build bytes from failed run52441574576/1. Its18480-second timeout remains failure. The complete741f prior execution preserves the earlier523789 failure and its exact donor identities as history. No complete build count or cache availability is inferred. The new attempt must authenticate the exact key/ref, complete marker and every cache file/mode/size/hash/directory.","truthful current donor narrative");
  const oldValidation="The19 owned local synthetic consumer methods passed under45seconds plus5seconds cleanup,1GiB address space,64MiB stack and1MiB per stream. They execute the real progress validator and extracted actual wrapper predicates on synthetic data; process/network entry points are blocked. The copied40-case admission tail is byte-exact. This is not production consumer execution, cache restoration, native verification or authority.";
  readme=once(readme,oldValidation,"The previous19-method result remains exact8531 history. The current19 methods and the current Final11 fourteen-plus-seventeen source suites require their own actual outcomes under their unchanged isolation and stream limits. The shared progress validator is identical in the current consumer and Final11; all40 producer cases remain mandatory. No current Python, consumer, cache, native or authority result is asserted.","no inherited fixture acceptance");
  for(const r of Object.values(registry))if(readme.includes(r.before.git_blob))readme=readme.split(r.before.git_blob).join(r.after.git_blob);
  assign("consumer/README.md",readme);
  jsonFile("consumer/outer-manifest.json",d=>{
   d.author_task="/root/portable_final_gate_context";d.current_producer_parent=TARGET.controller_commit;
   if(d.fences){if(Object.hasOwn(d.fences,"assembly"))d.fences.assembly=29;if(Object.hasOwn(d.fences,"transport"))d.fences.transport=31;}
   d.historical_8531=historicalConsumer({manifest:s.c["current/outer-manifest.json"].identity});
   d.status="SOURCE_ONLY_CHAINED_PROGRESS_CONSUMER_REQUIRES_CURRENT_REVIEW";d.author_evidence=null;d.correspondence=null;
  });
  jsonFile("consumer/outer-recipe.json",d=>{
   d.steps[4]="Root supplies genuine current SOURCE, INPUT, authority and then-valid assembly29/transport31 controls for the exact chained continuation. The selected failed donor controller is bae9e5842ea58076f1ebaaca102e8846daa67429. No old control, consumed grant or failed run is reused as a new attempt. Preserve all40 producer cases and every runtime/time/role/byte ceiling.";
   d.continuation_boundary=copy(parse(current["consumer/consumer-contract.json"]).continuation_boundary);
  });
  const newConsumerRecords=Object.keys(current).filter(k=>k.startsWith("consumer/")).map(k=>rec(k.slice(9),current[k]));
  const consumerPacket={schema:"p196.chained-progress.consumer-source-component.v1",status:"SOURCE_ONLY_REQUIRES_INDEPENDENT_AND_ROOT_ACCEPTANCE",author_task:"/root/portable_final_gate_context",
   predecessor:P.consumer,producer_source:i.producer_source.identity,producer_selection:i.producer_selection.identity,
   required_complete_external_records:[P.consumer,P.nativeSource,i.producer_source.identity,i.producer_selection.identity,i.producer_root_review.identity,i.producer_independent_review.identity,i.native_inputs.selection.identity,i.native_inputs.root_data_adoption.identity,i.native_inputs.independent_data_review.identity],
   donor_DATA_selection:i.native_inputs.selection.identity,historical_actual31:P.actual31,records:newConsumerRecords,
   preserved_methods:{consumer19_names:19,extended_existing_methods:2,shared_40_case_tail_literal:true},
   actual_syntax:null,actual_fixture_results:null,actual_input:null,actual_authority:null,actual_controller:null,actual_run:null,actual_native:null};
  const consumerPacketRecord=rec("consumer/SOURCE.json",canonical(consumerPacket)+"\n");
  register(P.consumer,consumerPacketRecord.identity,"current unapproved consumer SOURCE component");

  const planPath="final11/core/controls/final11-plan.json";
  const newPlan=jsonFile(planPath,d=>{
   d.author_task="/root/portable_final_gate_context";
   d.native_evidence.progress_mode_boundary.current_consumer_independent_SOURCE=null;
   d.native_evidence.progress_mode_boundary.current_consumer_Root_SOURCE=null;
   d.native_evidence.progress_mode_boundary.historical_exact31_acceptance=P.actual31;
   d.native_evidence.progress_mode_boundary.complete_prior_progress_binding=P.donorBinding;
   d.native_evidence.progress_mode_boundary.current_producer_selection=i.producer_selection.identity;
   d.native_evidence.progress_mode_boundary.current_fixture_execution=null;
  });
  for(const k of Object.keys(s.plan))if(!["author_task","native_evidence"].includes(k))need(eq(newPlan[k],s.plan[k]),"Final11 non-native plan field changed: "+k);
  need(newPlan.maintenance.test_count===1016&&eq(newPlan.maintenance,s.plan.maintenance)&&newPlan.native_evidence.source_binding===null&&Object.values(newPlan.native_evidence.source_counts).every(v=>v===null),"Discovery fixed; future native fields remain null");
  const planPin=H.pin(current[planPath]);
  const finalCorePath="final11/core/controls/final11.py";
  let finalCore=current[finalCorePath];
  finalCore=line(finalCore,"PLAN_PIN",compactPin(planPin));
  finalCore=namedConstant(finalCore,"FULL_PROGRESS_DONOR",donor);
  finalCore=once(finalCore,"FULL_PROGRESS_DONOR = "+py(donor)+"\n","FULL_PROGRESS_DONOR = "+py(donor)+"\nFULL_PROGRESS_PRIOR_EXECUTION = "+py(priorExecution)+"\nFULL_PROGRESS_DONOR_MEMBER_COUNT = "+memberCount+"\n","Final11 exact prior/count constants");
  finalCore=once(finalCore,s.validator,nextValidator,"Final11 identical shared strict progress validator");
  const corePin=assign(finalCorePath,finalCore);
  let host=current["final11/host/source/host_final11.py"];
  host=line(host,"CORE",compactPin(corePin));host=line(host,"PLAN",compactPin(planPin));
  const hostPin=assign("final11/host/source/host_final11.py",host);
  let wf=current["final11/host/workflow/final-eleven-gates.yml"];
  for(const [name,oldp,newp]of [["COMPANION",s.f["after/host/source/host_final11.py"].identity,hostPin],["CORE",s.f["after/core/controls/final11.py"].identity,corePin],["PLAN",s.f["after/core/controls/final11-plan.json"].identity,planPin]])
   wf=once(wf,name+" = "+compactPin(oldp),name+" = "+compactPin(newp),"Final11 strict rendered "+name);
  assign("final11/host/workflow/final-eleven-gates.yml",wf);
  assign("final11/source-tests/test_final11_progress_admission.py",adaptFixture(current["final11/source-tests/test_final11_progress_admission.py"]));
  assign("final11/source-tests/references/progress-consumer.py",current[consumerCore]);
  for(const name of ["binding-template.json","role-interface.json","donor.json"])assign("final11/source-tests/progress-inputs/package/"+name,selected.row(name).body);
  jsonFile("final11/source-tests/progress-inputs/before/binding-template.json",d=>{
   d.control_files=copy(oldControls);d.compiler_policy_execution=copy(priorExecution);
   d.purpose="Synthetic fixture context for the exact741f prior execution. No full source map or actual native receipt is fabricated.";
  });
  const jsonOrder=[
   "core/templates/request.json","core/templates/source_review.json","core/templates/native_input_review.json","core/templates/root_seed.json","core/templates/machine_binding.json","core/templates/invocation.json",
   "host/controller/SOURCE.json","host/templates/hosted-source-review.json","host/templates/authorization.json","host/templates/native-input-review.json","host/templates/materialization.json",
   "core/source-manifest.json","host/contracts/runtime-contract.json","contracts/binding-recipe.json"
  ];
  for(const name of jsonOrder)jsonFile("final11/"+name,(d)=>{
   if(Object.hasOwn(d,"author_task"))d.author_task="/root/portable_final_gate_context";
   if(name==="core/source-manifest.json"){
    d.native_packager.independent_source_review=null;d.native_packager.actual_root_source_review=null;
    d.historical_exact31_acceptance=P.actual31;
    d.source_only_progress_fixtures.actual_execution=null;
   }
   if(name==="host/contracts/runtime-contract.json"){
    d.historical_exact31_acceptance=P.actual31;
    d.chained_progress_source_boundary={producer_selection:i.producer_selection.identity,current_consumer_SOURCE:consumerPacketRecord.identity,source_review:null,actual31:null,actual_native:null,actual_authority:null,actual_controller:null,actual_run:null};
   }
   if(name==="contracts/binding-recipe.json"){
    d.historical_exact31_acceptance=P.actual31;
    d.chained_progress_reproduction=["Authenticate the complete reviewed producer selection and the same donor DATA used by the native preparation.","Review the current consumer and Final11 afterimages and complete inverses; old SOURCE and old31 PASS are historical only.","Execute the current14+17 source suites against these exact inputs under unchanged limits; no native or canonical credit follows.","Only after a genuinely successful new FULL and original-custody acceptance may Root bind the remaining native source/request/INPUT/authority fields. The failed donor is never selected as the new successful run."];
   }
  });
  need(current["final11/source-tests/test_final11_fresh_scope.py"]===originals["final11/source-tests/test_final11_fresh_scope.py"].body,"Fourteen method source must stay literal");
  need(functionText(current[consumerCore],"validate_full_progress")===functionText(current[finalCorePath],"validate_full_progress"),"Shared current validator differs");
  for(const name of ["validate_full_progress_metadata","validate_full_current_policy_tests"]){
   need(functionText(current[consumerCore],name)===functionText(originals[consumerCore].body,name),"Unchanged consumer helper differs");
   need(functionText(current[finalCorePath],name)===functionText(originals[finalCorePath].body,name),"Unchanged Final11 helper differs");
  }
  const funcNames=raw=>[...raw.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);
  for(const path of [consumerCore,finalCorePath]){
   const names=funcNames(originals[path].body);need(eq(names,funcNames(current[path])),"Runtime function set changed");
   const differences=names.filter(n=>functionText(originals[path].body,n)!==functionText(current[path],n));
   need(eq(differences,["validate_full_progress"]),"Runtime change escaped one strict validator");
  }
  for(const path of ["consumer/consumer/bootstrap_native.py","consumer/consumer/export_successful_outputs.py","consumer/consumer/preserve_outputs.py","final11/host/source/host_final11.py"]){
   const names=funcNames(originals[path].body);need(eq(names,funcNames(current[path]))&&names.every(n=>functionText(originals[path].body,n)===functionText(current[path],n)),"Wrapper functions must remain literal: "+path);
  }
  const request=parse(current["consumer/baseline-only-native-request.template.json"]);
  need(request.binding.full.run_id===null&&request.binding.full.source_binding===null&&request.binding.full.independent_acceptance===null&&Object.entries(request.binding.full.ci).filter(([k])=>!["attempt","mode"].includes(k)).every(([,v])=>v===null)&&request.binding.authority.fence===null&&request.binding.authority.expires_at===null&&request.binding.authority.evidence===null,"No old successful attempt, grant or authority inherited");
  for(const [name,raw]of Object.entries(current))if(raw!==originals[name].body)pairs.push(pair(name,originals[name].body,raw));
  const finalRecords=Object.keys(current).filter(k=>k.startsWith("final11/")).map(k=>rec(k.slice(8),current[k]));
  const finalPacket={schema:"p196.chained-progress.final11-source-component.v1",status:"SOURCE_ONLY_CURRENT_CONSUMER_AND_FINAL11_REVIEW_REQUIRED",author_task:"/root/portable_final_gate_context",
   predecessor:P.final11,consumer_SOURCE:consumerPacketRecord.identity,producer_selection:i.producer_selection.identity,records:finalRecords,
   required_complete_external_records:[P.final11,P.progressFixtures,P.consumer,consumerPacketRecord.identity,i.producer_source.identity,i.producer_selection.identity,P.actual31],
   historical_exact31_acceptance:P.actual31,measured_discovery:copy(s.fdoc.measured_scope),
   fixture_scope:{fresh14_source_literal:true,progress17_names_literal:true,extended_existing_methods:2,actual31:null,consumer19_actual:null},
   frozen_native_counts:COUNTS,actual_native:null,actual_authority:null,actual_controller:null,actual_run:null,actual_final_acceptance:null};
  return {schema:"p196.chained-progress.integration-generated-components.v1",status:"SOURCE_COMPONENTS_UNAPPROVED_UNEXECUTED",
   predecessor_sources:{Final11:P.final11,consumer:P.consumer,producer:P.nativeSource},producer_selection:i.producer_selection.identity,
   donor_DATA_selection:i.native_inputs.selection.identity,complete_prior_progress:P.donorBinding,observed_donor_member_count:memberCount,
   consumer_SOURCE:consumerPacketRecord,Final11_SOURCE:rec("final11/SOURCE.json",canonical(finalPacket)+"\n"),
   whole_correspondence:rec("whole-correspondence.json",canonical({schema:"p196.chained-progress.integration-whole-correspondence.v1",pairs})+"\n"),
   changed_paths:pairs.map(x=>x.path),unchanged_paths:Object.keys(current).filter(n=>current[n]===originals[n].body),
   preserved_discovery_identity:copy(s.fdoc.measured_scope),historical_actual31:P.actual31,
   required_next:["Independent and Root SOURCE reviews of the exact new consumer and Final11 components","Current14+17 actual source fixtures; historical31 is not transferred","All future native original-provider/report/replay/five-audit/custody predicates","New genuine runtime INPUT, authority, controller and run identities"],
   actual_current_fixture_results:null,actual_consumer_execution:null,actual_native:null,actual_authority:null,actual_controller:null,actual_run:null,actual_final_acceptance:null};
 }
 function bind(i){
  const s=inputs(i);
  need(i.native_inputs&&i.native_preparer_utf8,"The exact native preparation and DATA inputs are missing");
  need(eq(H.pin(i.native_preparer_utf8),P.nativePreparer),"Native preparation implementation differs");
  need(i.native_inputs.predecessor_source_utf8===i.native_source_utf8,"Different producer predecessor was supplied");
  need(eq(H.pin(i.native_inputs.current_binding_utf8),P.donorBinding),"Whole741f is mandatory");
  const native=new Function(i.native_preparer_utf8)()(H);
  const np=native.bind(i.native_inputs);
  need(np.status==="GENERATED_SOURCE_COMPONENT_REQUIRES_COMPLETE_METADATA_PROPAGATION_AND_INDEPENDENT_ROOT_REVIEW"&&np.actual_native===null&&np.actual_authority===null,"Native preparation must remain SOURCE-only");
  const selected=producerSelection(i,s,np);
  const prior=parse(i.native_inputs.current_binding_utf8);
  return assemble(i,s,np,selected,prior);
 }
 function reviewModels(i){
  const s=inputs(i),rows=[],check=(name,ok)=>{rows.push({name,passed:!!ok});need(ok,name);};
  const oldControls=copy(parse(s.n["binding-template.json"].body).control_files),nextControls=copy(oldControls);
  const policy=s.n["controls/compiler_policy_transition.py"].body;
  let revised=once(policy,'auth.get("assembly_fence") == 26','auth.get("assembly_fence") == 29',"model assembly");
  revised=once(revised,'auth.get("transport_fence") == 28','auth.get("transport_fence") == 31',"model transport");
  const policyPin=H.pin(revised);nextControls["compiler_policy_transition.py"]={bytes:policyPin.bytes,sha256:policyPin.sha256};
  const prior=parse(s.n["binding-template.json"].body).compiler_policy_execution;
  for(const count of [50,51,128]){
   const out=replaceValidator(s.validator,prior,oldControls,nextControls,count);
   check("same strict prior contract at bounded synthetic count "+count,out.includes("prior_execution == FULL_PROGRESS_PRIOR_EXECUTION")&&out.includes("FULL_PROGRESS_DONOR_MEMBER_COUNT")&&!out.includes("len(members) == 50"));
   check("zero acceptance predicates preserved "+count,out.includes('prior_execution.get("accepted_unchanged_count_required") == 0')&&out.includes('and replay.get("previous_binding_matches") is False'));
   const p=pair("synthetic-validator-"+count,s.validator,out);check("whole model inverse "+count,p.forward.length===1&&p.inverse.length===1);
  }
  for(const count of [null,0,-1,129,1.5,"58",true]){
   let rejected=false;try{replaceValidator(s.validator,prior,oldControls,nextControls,count);}catch(_){rejected=true;}
   check("invalid member-count model rejected "+String(count),rejected);
  }
  for(const [label,before]of [["consumer19",s.c["author/test_continuation_consumer.py"].body],["Final11progress17",s.pf["fixture/source-tests/test_final11_progress_admission.py"].body]]){
   const after=adaptFixture(before),a=methods(before),b=methods(after);check(label+" all names retained",eq(Object.keys(a),Object.keys(b)));
   check(label+" exactly two methods extend",Object.keys(a).filter(k=>a[k]!==b[k]).length===2);
   check(label+" strict simultaneous input model",after.includes("expected_prior_execution")&&after.includes("'missing-member','duplicate-member'")&&after.includes("unbound_extra=True"));
   const p=pair(label,before,after);check(label+" inverse exists",p.inverse.length===1);
  }

  // Exercise the complete author-side propagation on explicitly synthetic pins.
  // No generated model body is returned, selected as SOURCE, or published here.
  const modelDonor=copy(parse(s.n["donor.json"].body));
  Object.assign(modelDonor,TARGET);
  modelDonor.cache_key="p196-final-j1-progress-"+P.donorBinding.sha256+"-52441574576-1";
  modelDonor.original_data_commit="b".repeat(40);
  modelDonor.marker={bytes:1,sha256:H.sha256(H.utf8("synthetic marker; not original"))};
  const modelRecord=(path,body)=>({role:path,identity:H.pin(body),complete_utf8:body});
  const modelJSON=(path,value)=>modelRecord(path,canonical(value)+"\n");
  for(const [name,item]of Object.entries(modelDonor.files))item.identity=name==="final-binding.json"?pin(P.donorBinding):modelJSON(name,{synthetic_only:true,role:name}).identity;
  const modelControls=Object.fromEntries(s.ndoc.selection.controls.map(x=>[x.path,s.n["controls/"+x.path].body]));
  modelControls["compiler_policy_transition.py"]=revised;
  const modelManifest=copy(parse(s.n["source-manifest.json"].body));
  modelManifest.files=s.ndoc.selection.controls.map(x=>({...x,...H.pin(modelControls[x.path])}));
  modelManifest.progress_donor=copy(modelDonor);
  const modelManifestRecord=modelJSON("source-manifest.json",modelManifest),modelDonorRecord=modelJSON("donor.json",modelDonor);
  const modelRoles=copy(parse(s.n["role-interface.json"].body));
  modelRoles.existing_donor_input_roles=Object.fromEntries(Object.entries(modelDonor.files).map(([n,x])=>[n,x.identity]));
  const modelRoleRecord=modelJSON("role-interface.json",modelRoles);
  const completedModelManifest=completedProducerManifest(modelManifestRecord,modelRoleRecord.identity),completedModel=parse(completedModelManifest.complete_utf8);
  check("deterministic manifest changes only role-interface identity",eq(completedModel,{...modelManifest,original_role_interface:pin(modelRoleRecord.identity)}));
  check("stale prepared manifest is rejected",completedModelManifest.complete_utf8!==modelManifestRecord.complete_utf8);
  const changedModelBudget=copy(completedModel);changedModelBudget.synthetic_test_methods=41;
  check("other manifest field variation is rejected",canonical(changedModelBudget)+"\n"!==completedModelManifest.complete_utf8);
  const extraModelField={...completedModel,unbound:true};
  check("extra manifest field is rejected",canonical(extraModelField)+"\n"!==completedModelManifest.complete_utf8);
  const modelContract=copy(parse(s.n["contract.json"].body));
  modelContract.source_manifest=modelManifestRecord.identity;modelContract.controls.source=modelManifestRecord.identity;
  modelContract.progress_donor=copy(modelDonor);modelContract.original_role_interface=modelRoleRecord.identity;
  modelContract.authority.assembly_fence=29;modelContract.authority.transport_fence=31;
  const modelContractRecord=modelJSON("contract.json",modelContract);
  const modelTemplate=copy(parse(s.n["binding-template.json"].body));
  modelTemplate.control_files=copy(nextControls);modelTemplate.compiler_policy_execution.donor=copy(modelDonor);
  const modelTemplateRecord=modelJSON("binding-template.json",modelTemplate);
  const modelRows=Object.fromEntries([modelManifestRecord,modelDonorRecord,modelRoleRecord,modelContractRecord,modelTemplateRecord].map(r=>[r.role,{body:r.complete_utf8,identity:r.identity}]));
  const mi={...i,producer_selection:modelJSON("selection",{synthetic_only:true}),producer_source:modelJSON("producer-source",{synthetic_only:true}),producer_independent_review:modelJSON("producer-peer",{synthetic_only:true}),producer_root_review:modelJSON("producer-Root",{synthetic_only:true}),
   native_inputs:{selection:modelJSON("data-selection",{synthetic_only:true}),root_data_adoption:modelJSON("Root-DATA",{synthetic_only:true}),independent_data_review:modelJSON("peer-DATA",{synthetic_only:true}),
    donor_records:{"member-inventory.json":modelJSON("member-inventory.json",{regular_members:51,members:Array.from({length:51},(_,n)=>({path:"synthetic-"+n}))})}}};
  const mnp={controls:Object.entries(modelControls).map(([n,b])=>modelRecord("controls/"+n,b)),donor:modelDonorRecord,manifest:modelManifestRecord};
  const ms={donor:modelDonor,manifest:modelManifest,contract:modelContract,roles:modelRoles,template:modelTemplate,controls:nextControls,row:n=>{need(modelRows[n],"Synthetic role "+n);return modelRows[n];}};
  const mp={compiler_policy_execution:copy(parse(s.n["binding-template.json"].body).compiler_policy_execution),control_files:oldControls};
  const composed=assemble(mi,s,mnp,ms,mp);
  check("complete synthetic composition remains unapproved",composed.status==="SOURCE_COMPONENTS_UNAPPROVED_UNEXECUTED"&&composed.actual_native===null&&composed.actual_authority===null);
  check("complete synthetic composition preserves discovery1016",composed.preserved_discovery_identity.count===1016&&eq(composed.preserved_discovery_identity,s.fdoc.measured_scope));
  const wc=parse(composed.whole_correspondence.complete_utf8);
  check("all composed whole inverses retained",wc.pairs.length>20&&wc.pairs.every(p=>p.forward.length===1&&p.inverse.length===1));

  return {schema:"p196.chained-progress.integration-static-models.v1",status:"QUALIFIED_JS_AUTHOR_MODELS_ONLY",rows,count:rows.length,failed:0,
   qualification:"These are source-transform and synthetic JavaScript checks, not Python, original DATA validation, emitted current afterimages or acceptance.",
   generated_current_SOURCE:null,actual_python:null,actual_native:null,actual_authority:null};
 }
 return {inspect,bind,reviewModels};
};
