function reviewRecovery385Component(I,U){
const checks=[],need=(v,m)=>{if(!v)throw Error("Independent retry385 component: "+m);checks.push(m);};
const id=b=>U.rawIdentity(U.utf8Encode(b,33554432)),same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
U.assertIdentity(id(I.inverse.body),I.inverse.record,"Complete inverse original");
const inv=JSON.parse(I.inverse.body);need(inv.pair_count===22&&inv.stage_count===14&&inv.position_count===14,"Exact22/14/14 inverse");
for(const [sha,p]of Object.entries(inv.pool)){U.assertIdentity(id(p.body),p.record,"Whole pooled body");need(p.record.computed_git_blob===sha,"Pool key whole byte identity");}
const body=r=>{const p=inv.pool[r.computed_git_blob];need(p,"Whole body exists");U.assertIdentity(p.record,r,"Pooled record equality");return p.body;};
let stageCount=0,positionCount=0;
for(const pair of inv.pairs){
 let value=body(pair.before_record);
 for(const s of pair.stages){U.assertIdentity(id(value),s.before_record,"Forward stage before");need(s.positions.length===1,"One bounded exact span per stage");for(const p of s.positions){need(value.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before,"Exact original edit span");need(U.utf8Encode(value.slice(0,p.offset_utf16)).length===p.offset_utf8,"Exact UTF8 edit offset");value=value.slice(0,p.offset_utf16)+p.after+value.slice(p.offset_utf16+p.before.length);positionCount++;}U.assertIdentity(id(value),s.after_record,"Forward stage after");stageCount++;}
 need(value===body(pair.after_record),"Complete forward pair");
 for(const s of pair.stages.slice().reverse()){for(const p of s.positions.slice().reverse()){need(value.slice(p.offset_utf16,p.offset_utf16+p.after.length)===p.after,"Exact reverse edit span");value=value.slice(0,p.offset_utf16)+p.before+value.slice(p.offset_utf16+p.after.length);}U.assertIdentity(id(value),s.before_record,"Reverse stage before");}
 need(value===body(pair.before_record),"Complete reverse pair");
}
need(stageCount===14&&positionCount===14,"All stages and positions covered");
const oldScope=JSON.parse(body({bytes:47201,computed_git_blob:"2954c40d8094ef00e4cf3baa2aaef87c3f2f3039",sha256:"e3eb558543f2082ce6b94cdecbd8010644afd4153f647c69704d76abc43c0ed3"}));
const get=path=>{const p=inv.pairs.find(p=>p.path===path);need(p,"Selected pair "+path);return p;};
const sc=get("scope.json"),scope=JSON.parse(body(sc.after_record)),ctrl=get("critical_ancestry3.py"),oldCode=body(ctrl.before_record),newCode=body(ctrl.after_record);
need(ctrl.after_record.computed_git_blob==="376eda641705c9bbc5036f77544311f4a6c11a68"&&sc.after_record.computed_git_blob==="a52234ceac304b6dfc28ec571af82e3aad8d379b","Exact selected component");
for(const k of ["schema","counts","infrastructure","runtime","limits","allowed_axioms","exporter_limits","native_group_caps","foundation","foundation_context","foundation_authority","helpers","paths","dependency_closure","output_contract","future_current_execution","future_carrier_authority","future_foundation_copy"])same(scope[k],oldScope[k],"Unchanged mathematical/native interface "+k);
same(scope.retry_history,oldScope.retry_history,"Old378 history remains literal");
same(scope.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},"Cumulative finite debit");
same(scope.targets.map(t=>t.prior_native_attempts),[2,0,0],"Only genuine first-module prior attempts charged");
for(let i=0;i<3;i++){
 const a=scope.targets[i],b=oldScope.targets[i],allowed=new Set(i===0?["bytes","sha256","git_blob","source","source_authority","prior_native_attempts"]:[]);
 same(Object.keys(a).sort(),Object.keys(b).sort(),"No target interface fields added");
 for(const k of Object.keys(b))if(!allowed.has(k))same(a[k],b[k],"Unchanged full caller target"+i+" "+k);
 need(a.source_native_acceptance===null&&scope.source_control.selected_source_native_attempts[i]===0,"Selected source remains uncompiled");
}
need(scope.targets[0].source.git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3","Only reviewed private proof selected");
const h=scope.retry_history385;
same(h.execution,I.execution,"Genuine current385 history");
same(h.previous_history,oldScope.retry_history,"Distinct historical body retained");
same(h.previous_charged_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"Old charge");
same(h.current_charged_native_costs,{attempts:1,wall_seconds:17,cpu_seconds:3},"Current positive ceilings");
same(h.charged_prior_native_costs,scope.prior_native_costs,"Additive charged total");
need(h.authority_record.git_blob==="2185c8c4624c0083b922b849e1c0d425774fa139"&&h.root_review_record.git_blob==="6714be867da4263c300831265cbe31e0eeba480c"&&h.peer_review_record.git_blob==="56ffbc814138899d6b5ffed90c0c5030bbaca62d","Final Root and independent385 authority");
same(h.measured_cost_lexemes,{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"},"Exact retained385 measurements");
const fn=(s,name)=>{const a=s.indexOf("def "+name+"("),b=s.indexOf("\ndef ",a+4);need(a>=0&&b>a,"Complete Python function "+name);return s.slice(a,b);};
need(fn(newCode,"validate_prior378")===fn(oldCode,"validate_prior378"),"Historical378 validator byte-identical");
need(newCode.includes("validate_prior378(previous_scope, authorities, historical_handoff, previous_handoff)")&&newCode.includes("validate_prior385(s, authorities, previous_scope, previous_handoff, handoff)"),"Distinct old and current validation inputs");
need((newCode.match(/"current_retry_native_history": self.scope\["retry_history385"\]/g)||[]).length===2,"Attempt and acceptance both retain current385 history");
need((newCode.match(/"prior_native_history": self.scope\["retry_history"\]/g)||[]).length===2,"Attempt and acceptance preserve old378 history");
const inactive=JSON.parse(body(get("run-binding.inactive.json").after_record));need(inactive.current_native_prior_attempts===2,"Inactive binding exact prior2");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"])need(inactive[k]===null,"No invented future execution "+k);
return{schema:"p196-root179-retry385-component-independent-checks-v1",status:"PASS_SOURCE_ONLY",checks,check_count:checks.length,pool_bodies:Object.keys(inv.pool).length,pairs:22,stages:stageCount,positions:positionCount,selected_controller:ctrl.after_record,selected_scope:sc.after_record,selected_inactive:get("run-binding.inactive.json").after_record,full_endpoints:6,arguments:27,native_stages:9,strict_context:"1/2→1/8→4/11",charged_prior:scope.prior_native_costs,native_acceptance:false,source_gate_reproductions:0,actual_or_native_invocations:0,original_requests:0};
}
