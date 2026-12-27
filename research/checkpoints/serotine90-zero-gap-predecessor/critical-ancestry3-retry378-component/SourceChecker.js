function verifyCriticalAncestryRetry378ComponentSource(I,U){
const checks=[],c=(p,n)=>{if(!p)throw Error(n);checks.push({label:n,status:"PASS"});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),V=I.inverse;
function rid(b){return U.rawIdentity(U.utf8Encode(b,33554432));}
for(const [k,x] of Object.entries(V.pool)){U.assertIdentity(rid(x.body),x.record,k);c(x.record.computed_git_blob===k,"pool identity "+k);}
const resolve=k=>k===null?"":V.pool[k].body,old=Object.fromEntries(I.baseline.map(r=>[r.path,r])),now=Object.fromEntries(I.runtime.map(r=>[r.path,r]));
c(I.baseline.length===15&&I.runtime.length===19,"old15/new19 complete runtime inputs");
for(const r of [...I.baseline,...I.runtime]){U.assertIdentity(rid(resolve(r.body_ref)),r.record,r.path);c(true,"runtime input "+r.path);}
let ns=0,np=0;for(const p of V.pairs){let b=resolve(p.before_ref);c((old[p.path]?.body_ref??null)===p.before_ref&&now[p.path].body_ref===p.after_ref,p.path+" exact pair");
for(const s of p.stages){ns++;c(b===resolve(s.before_ref),p.path+" predecessor");let f=b,limit=f.length+1;for(const e of s.edits.slice().sort((a,b)=>b.offset_utf16-a.offset_utf16)){np++;c(e.offset_utf16>=0&&e.offset_utf16+e.removed.length<=limit&&f.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed,p.path+" removed "+e.offset_utf16);f=f.slice(0,e.offset_utf16)+e.inserted+f.slice(e.offset_utf16+e.removed.length);limit=e.offset_utf16;}c(f===resolve(s.after_ref),p.path+" forward");
let r=f,d=0;const es=s.edits.slice().sort((a,b)=>a.offset_utf16-b.offset_utf16).map(e=>{const z={...e,at:e.offset_utf16+d};d+=e.inserted.length-e.removed.length;return z;});for(const e of es.reverse()){c(r.slice(e.at,e.at+e.inserted.length)===e.inserted,p.path+" inserted "+e.offset_utf16);r=r.slice(0,e.at)+e.removed+r.slice(e.at+e.inserted.length);}c(r===b,p.path+" reverse");b=f;}
c(b===resolve(p.after_ref),p.path+" final closure");}
c(V.counts.pairs===19&&V.counts.changed_pairs===9&&V.counts.created===4&&ns===26&&np===133,"19/9/4/26/133 exact inverse");
const get=(p,m=now)=>resolve(m[p].body_ref),S=JSON.parse(get("scope.json")),O=JSON.parse(get("scope.json",old)),B=JSON.parse(get("run-binding.inactive.json")),OB=JSON.parse(get("run-binding.inactive.json",old)),C=get("critical_ancestry3.py");
const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob??x.computed_git_blob});
c(eq(B.controller_record,pin(now["critical_ancestry3.py"].record))&&eq(B.scope_record,pin(now["scope.json"].record)),"inactive pins");c(C.includes("SPEC = "+JSON.stringify(pin(now["scope.json"].record))),"controller scope pin");
const allowed=new Set(["status","targets","fixed_input_files","source_control","prior_native_costs","retry_history","authority_files"]);for(const k of Object.keys(O))if(!allowed.has(k))c(eq(S[k],O[k]),"unchanged scope "+k);
c(eq(S.counts,O.counts)&&S.counts.native_stages===9&&S.counts.new_full_endpoints===6&&S.counts.explicit_arguments===27,"literal full3/6/27/9");
c(eq(S.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141})&&eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"exact prior and unchanged1200 caps");
c(eq(S.targets.map(x=>x.prior_native_attempts),[1,0,0])&&eq(S.source_control.selected_source_native_attempts,[0,0,0]),"logical attempt versus unattempted selected bytes");
const changedTarget=new Set(["bytes","sha256","git_blob","source","source_authority","prior_native_attempts","selected_source_native_attempts","prior_native_attempts_semantics"]);
for(let i=0;i<3;i++){const r=S.targets[i],o=O.targets[i];for(const k of Object.keys(o))if(!changedTarget.has(k))c(eq(r[k],o[k]),"unchanged target"+i+" "+k);c(r.source_native_acceptance===null,"no accepted selected source"+i);c(eq(pin(r),pin(r.source))&&eq(pin(r.source),pin(now[r.source.path].record)),"selected source pins"+i);c(eq(r.audit,o.audit)&&eq(pin(r.audit),pin(now[r.audit.path].record)),"unchanged audit"+i);
for(const t of r.full_statements)c(get(r.source.path).includes(t.public_header+" := by")&&get(r.audit.path).includes(t.full_block),"complete caller "+t.endpoint);}
c(S.targets[0].git_blob==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&S.targets[1].git_blob==="9cee5f34b621bf38ed279e395b10b9eaa441e5e6"&&eq(S.targets[2],O.targets[2]),"only two repaired sources");
const closure=new Set(["critical_ancestry3.py","scope.json","run-binding.inactive.json"]);
for(const r of [...S.helpers,...S.authority_files]){c(eq(pin(r.record),pin(now[r.path].record)),"authority/helper "+r.path);closure.add(r.path);}
for(const r of S.fixed_input_files){c(eq(pin(r),pin(now[r.path].record)),"fixed input "+r.path);closure.add(r.path);}
c(eq([...closure].sort(),Object.keys(now).sort()),"closed19 runtime path set");
const H=JSON.parse(get("authority/ancestry3-retry378-handoff.json")),OH=JSON.parse(get("authority/ancestry3-handoff.original.json"));
c(eq(H.original_handoff_record,S.source_control.historical_handoff_record)&&eq(pin(S.source_control.handoff_record),pin(now["authority/ancestry3-retry378-handoff.json"].record)),"old/new handoff authority");
for(let i=0;i<3;i++){c(H.modules[i].source.raw===get(S.targets[i].source.path),"complete selected handoff source"+i);c(H.modules[i].imported_audit.raw===get(S.targets[i].audit.path)&&eq(H.modules[i].endpoints,OH.modules[i].endpoints),"literal handoff interface"+i);if(i<2)c(eq(H.modules[i].original_source,OH.modules[i].source),"original source retained"+i);}
const hist=S.retry_history,A=JSON.parse(get(hist.authority_file)),R=JSON.parse(get(hist.root_review_file)),P=JSON.parse(get(hist.peer_review_file)),prior=S.prior_native_costs;
c(eq(A.execution,R.execution)&&eq(A.execution,P.execution)&&eq(A.execution,hist.execution)&&A.execution.terminal_outcome==="FAILURE","one genuine old execution");
c(eq(A.charged_prior_native_costs,prior)&&eq(R.recovery_prior_debits,prior)&&Object.keys(prior).every(k=>P.derived_conservative_retry_prior[k]===prior[k]),"three actual authorities agree on charge");
const ceil=s=>{c(/^\d+\.\d+$/.test(s),"original decimal lexeme "+s);const [a,b]=s.split(".");return Number(BigInt(a)+(BigInt(b)===0n?0n:1n));};
c(ceil(A.measured_cost_lexemes.wall_seconds)===154&&ceil(A.measured_cost_lexemes.measured_child_cpu_seconds)===141,"exact decimal ceilings");c(A.charged_cost_derivation.charged_integers_are_measurements===false&&eq(A.charged_cost_derivation,hist.charged_cost_derivation),"ceilings are not measurements");
c(R.fresh_objects===0&&R.fresh_endpoints===0&&R.actual_native_stages===1&&P.mathematical_admission===false,"no failed object/endpoint admission");
c(C.includes('wall = min(wall, caps["wall_seconds"] - prior["wall_seconds"]')&&C.includes('cpu = min(cpu, caps["cpu_seconds"] - prior["cpu_seconds"]'),"remaining debits prior once");
c((C.match(/- prior\["wall_seconds"\]/g)||[]).length===1&&(C.match(/- prior\["cpu_seconds"\]/g)||[]).length===1&&1200-prior.wall_seconds===1046&&1200-prior.cpu_seconds===1059,"one conservative debit and exact initial remaining bounds");
c(C.includes('"prior_wall_seconds": self.scope["prior_native_costs"]["wall_seconds"]')&&C.includes('"current_wall_seconds": time.monotonic() - self.started')&&C.includes('"current_measured_child_cpu_seconds": cpu'),"prior charge distinct from current measurements");
c((C.match(/"prior_native_history": self.scope\["retry_history"\]/g)||[]).length===2,"history in success and failure originals");
c(C.includes('binding["current_native_prior_attempts"] == 1')&&C.includes('copy["current_native_prior_attempts"] == s["prior_native_costs"]["attempts"]')&&B.current_native_prior_attempts===1,"binding/copy honest logical prior");
const call=C.indexOf("        validate_prior378(s, authorities, historical_handoff, handoff)");c(call>0&&call<C.indexOf("        self.runtime_records, runtime_raw"),"actual prior validation before runtime/native");
for(const k of Object.keys(OB))if(OB[k]===null)c(B[k]===null,"future NULL "+k);
c(B.provider_requests_by_component===0&&B.accepted_dependency_native_runs===0,"provider and accepted dependency counts remain zero");
c(S.output_contract.success_raw_members===67&&S.exporter_limits.raw_export_max_files===67&&eq(S.helpers,O.helpers)&&eq(S.runtime,O.runtime),"literal67/engine/exporter/R95");
c(Object.values(I.operations).every(v=>v===0),"no native/provider/old suite invocation");
return {schema:"p196-critical-ancestry3-retry378-component-source-checks-v1",status:"PASS_SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW",check_count:checks.length,checks,selected:{controller:now["critical_ancestry3.py"].record,scope:now["scope.json"].record,inactive:now["run-binding.inactive.json"].record},prior,counts:S.counts,inverse:V.counts,source_checker_invocations:1,native_runs:0,provider_original_requests:0,actual_verifier_invocations:0,old_source_gate_reruns:0,qualification:"Source/inverse/control checks only. No current execution, accepted object or successful repair is asserted."};
}