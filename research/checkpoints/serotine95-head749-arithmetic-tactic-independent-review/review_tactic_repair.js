function reviewScalarRwRepair(input,U,G) {
 const checks=[];const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b,U)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pSame=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const ok=(id,p,observed)=>checks.push({id,status:p?"PASS":"FAIL",observed});
 const old=input.original_source,S=input.source,A=input.audit,OA=input.original_audit,prior=input.prior,e=input.failure;
 ok("old.source.cached.authentic.pin",pSame(pin(old),prior.source),{actual:pin(old),expected:prior.source});
 ok("old.audit.cached.authentic.pin",pSame(pin(OA),prior.audit),{actual:pin(OA),expected:prior.audit});
 ok("new.source.actual.pin",pSame(pin(S),input.source_pin),{actual:pin(S),expected:input.source_pin});
 ok("new.audit.actual.pin",pSame(pin(A),input.audit_pin),{actual:pin(A),expected:input.audit_pin});
 ok("historical.review.actual.pin",pSame(pin(input.prior_text),input.prior_pin),input.prior_pin);
 ok("original.failure.actual.pin",pSame(pin(input.failure_text),input.failure_pin),input.failure_pin);
 ok("audit.whole.unchanged",A===OA,pin(A));
 ok("source.exact.ten.bytes.removed",pin(old).bytes-pin(S).bytes===10,{old:pin(old).bytes,new:pin(S).bytes});
 const fragments=["    have hfront : (x + 1) % 10 = 0 := by rw [hx9]; rfl","    have hback : (x + b) % 10 = 0 := by rw [hx9, hb1]; rfl"];
 const patches=[];let forward=old;
 for(let k=0;k<fragments.length;k++){
  const full=fragments[k],start=forward.indexOf(full),offset=start+full.indexOf("; rfl"),beforePin=pin(forward);
  ok("patch."+k+".unique.context",start>=0&&forward.indexOf(full,start+1)<0,{line:k+45,context:full});
  ok("patch."+k+".literal",forward.slice(offset,offset+5)==="; rfl",{offset_utf16:offset,offset_utf8:U.utf8encode(forward.slice(0,offset)).length});
  const after=forward.slice(0,offset)+forward.slice(offset+5);
  patches.push({before:"; rfl",after:"",context_before:full,context_after:full.replace("; rfl",""),offset_utf16:offset,offset_utf8:U.utf8encode(forward.slice(0,offset)).length,before_pin:beforePin,after_pin:pin(after)});
  forward=after;
 }
 ok("source.whole.forward.exact",forward===S,{forward:pin(forward),actual:pin(S)});
 let inverse=S;for(let k=patches.length-1;k>=0;k--){const p=patches[k];inverse=inverse.slice(0,p.offset_utf16)+p.before+inverse.slice(p.offset_utf16);}
 ok("source.whole.inverse.exact",inverse===old,{inverse:pin(inverse),old:pin(old)});
 ok("source.no.line.count.change",S.split("\n").length===old.split("\n").length,{old:old.split("\n").length,new:S.split("\n").length});
 ok("source.old.two.new.zero.fragments",(old.match(/; rfl/g)||[]).length===2&&(S.match(/; rfl/g)||[]).length===0,{old:(old.match(/; rfl/g)||[]).length,new:(S.match(/; rfl/g)||[]).length});
 ok("source.imports.unchanged",same(S.match(/^import .+$/gm),old.match(/^import .+$/gm)),S.match(/^import .+$/gm));
 ok("source.options.unchanged",same(S.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)),S.match(/^set_option .+$/gm));
 ok("audit.options.unchanged",same(A.match(/^set_option .+$/gm),OA.match(/^set_option .+$/gm)),A.match(/^set_option .+$/gm));
 const decls=t=>[...t.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)([\s\S]*?) := by\n/gm)].map(m=>({name:m[1],type:m[2],start:m.index,header:m[0]}));
 const od=decls(old),nd=decls(S);
 ok("source.four.declarations.same.order",same(od.map(x=>x.name),nd.map(x=>x.name))&&nd.length===4,nd.map(x=>x.name));
 for(let k=0;k<nd.length;k++)ok("declaration."+nd[k].name+".full.header.exact",od[k].header===nd[k].header,{before:pin(od[k].header),after:pin(nd[k].header)});
 for(const n of ["growing_zero_profile_gap","growing_adjacent_column_bounds","nongrowth_adjacent_fifth_filter"]){
  const ob=od.find(x=>x.name===n),nb=nd.find(x=>x.name===n);
  const oi=od.indexOf(ob),ni=nd.indexOf(nb),oe=oi+1<od.length?od[oi+1].start:old.indexOf("\n#print axioms",ob.start),ne=ni+1<nd.length?nd[ni+1].start:S.indexOf("\n#print axioms",nb.start);
  ok("declaration."+n+".complete.unchanged",old.slice(ob.start,oe)===S.slice(nb.start,ne),{old:pin(old.slice(ob.start,oe)),new:pin(S.slice(nb.start,ne))});
 }
 const audits=[...A.matchAll(/\nexample([\s\S]*?) :=\n  ([^\n]+)\n    ([^\n]+)/g)],pubs=nd.filter(x=>!x.name.endsWith("_profile_gap")),types={},expanded={},raw={};
 ok("public.two.audit.two",pubs.length===2&&audits.length===2,{public:pubs.length,audit:audits.length});
 for(let k=0;k<2;k++){const d=pubs[k],ep=prior.module+"."+d.name,t=d.type,a=audits[k][1];
  ok("type."+k+".full.audit.exact",t===a,{source:pin(t),audit:pin(a)});
  ok("type."+k+".prior.review.exact",t.trim()===prior.full_public_types[ep].trim()&&a.trim()===prior.full_expanded_types[ep].trim(),pin(t.trim()));
  ok("audit."+k+".qualified.application",audits[k][2]===ep,ep);
  ok("audit."+k+".exact.arguments",audits[k][3]===["x y b t z w hx hb ht hz hw hzsmall","r w e p q hr hw he hcarry hp hq hlow hup"][k],audits[k][3]);
  types[ep]=t.trim();expanded[ep]=a.trim();raw[ep]={type:t,pin:pin(t),trimmed_pin:pin(t.trim())};
 }
 const qs=t=>(t.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14));
 ok("source.queries.unchanged",same(qs(S),qs(old))&&same(qs(S),prior.endpoints),qs(S));
 ok("audit.queries.unchanged",same(qs(A),qs(OA))&&same(qs(A),prior.endpoints),qs(A));
 ok("source.no.holes.or.new.axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")),[]);
 ok("failure.original.run",e.original_run.id===51813272164&&e.original_jobs.jobs[0].id===160182988869,{run:e.original_run.id,job:e.original_jobs.jobs[0].id,head:e.original_run.head_sha});
 ok("failure.exact.status",e.status==="FIRST_COMPILE_FAILED_REDUNDANT_RFL_NO_ACCEPTANCES",e.status);
 const errors=e.original_diagnostic.split("\n").filter(x=>x.includes("error:"));
 ok("failure.exact.two.closed.goal.errors",errors.length===2&&errors[0].includes(":45:51: error: no goals to be solved")&&errors[1].includes(":46:55: error: no goals to be solved"),errors);
 ok("failure.no.acceptance.no.object",e.accepted_modules.length===0&&e.source_objects_emitted===0&&e.completed_target_acceptances===0,{accepted_modules:e.accepted_modules,objects:e.source_objects_emitted,accepted_targets:e.completed_target_acceptances});
 ok("failure.one.native.stage",e.observed_native_stages===1&&e.original_records.filter(x=>x.kind==="STAGE").length===1,e.observed_native_stages);
 const stage=e.original_records.find(x=>x.kind==="STAGE").data;
 ok("failure.first.scalar.compile",stage.name==="01-compile"&&stage.kind==="compile"&&stage.status==="FAILED"&&stage.module===prior.module&&stage.returncode===1,{name:stage.name,status:stage.status,module:stage.module,returncode:stage.returncode});
 ok("failure.source.actual.identity",stage.source_hashes_before[prior.module]===pin(old).sha256&&stage.source_hashes_after[prior.module]===pin(old).sha256,stage.source_hashes_after[prior.module]);
 ok("failure.all.target.objects.null",Object.values(stage.object_hashes_after).every(x=>x===null),stage.object_hashes_after);
 ok("failure.Finite34.unattempted",same(e.unattempted_modules,["P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor34"]),e.unattempted_modules);
 ok("failure.proposed.paired.fix.matches",e.proposed_correction.paired_commit===input.pair&&e.proposed_correction.source_bytes===pin(S).bytes&&e.proposed_correction.source_sha256===pin(S).sha256,e.proposed_correction);
 const failed=checks.filter(x=>x.status==="FAIL");
 return{schema:"p196-independent-tactic-repair-static-checks-v1",reviewed_commit:input.pair,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,patches,full_public_types:types,full_expanded_types:expanded,raw_types:raw,source_pin:pin(S),audit_pin:pin(A),public_type_sizes:Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,v.trimmed_pin.bytes])),native_calls:0,proof_reruns:0,original_log_api_calls:0,original_validator_calls:0,artifact_payload_reads:0};
}
