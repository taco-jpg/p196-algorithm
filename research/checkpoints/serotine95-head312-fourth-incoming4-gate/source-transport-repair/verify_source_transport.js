// Static source/control verifier only; no native, payload, ref, or artifact operations.
function verifyHead749SourceTransport(input,hashText) {
  const checks=[],spans=[],scopeChanges=[];
  const canon=v=>Array.isArray(v)?"["+v.map(canon).join(",")+"]":v!==null&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canon(a)===canon(b),check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const b=JSON.parse(input.scopeBefore),s=JSON.parse(input.scopeAfter),ascii=t=>t.replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const oldHash=hashText(ascii(canon(b.targets))).sha256,newHash=hashText(ascii(canon(s.targets))).sha256;
  check("old canonical descriptor matches actual predecessor constant",oldHash===input.descriptor.before&&input.controllerBefore.includes('TARGET_DESCRIPTOR_SHA="'+oldHash+'"'));
  check("new canonical descriptor binds all exact transport fields",newHash===input.descriptor.after&&input.controllerAfter.includes('TARGET_DESCRIPTOR_SHA="'+newHash+'"'));
  let forward=input.controllerBefore;
  for(const p of input.patches){const count=forward.split(p.before).length-1;check("unique forward patch "+p.name,count===1);if(count===1)forward=forward.replace(p.before,p.after);}
  check("whole controller three-patch forward reconstruction",input.patches.length===3&&forward===input.controllerAfter);
  let inverse=input.controllerAfter;
  for(const p of input.patches.slice().reverse()){const count=inverse.split(p.after).length-1;check("unique inverse patch "+p.name,count===1);if(count===1)inverse=inverse.replace(p.after,p.before);}
  check("whole controller inverse reconstruction",inverse===input.controllerBefore);
  function blocks(text,method=false){const ms=[...text.matchAll(method?/^    def ([A-Za-z_]\w*)[^\n]*/gm:/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return ms.map((x,n)=>({name:x[1],text:text.slice(x.index,n+1<ms.length?ms[n+1].index:text.length)}));}
  const ob=blocks(input.controllerBefore),nb=blocks(input.controllerAfter);
  check("all26 original top-level declarations retained",ob.length===26&&nb.length===26&&eq(ob.map(x=>x.name),nb.map(x=>x.name)));
  for(let n=0;n<nb.length;n++){const x=nb[n],old=ob[n],same=x.text===old.text;check("top-level "+x.name+" expected change",x.name==="preflight"?!same:same,{unchanged:same,...hashText(x.text)});spans.push({name:x.name,unchanged:same,before:hashText(old.text),after:hashText(x.text)});}
  const oldNative=blocks(ob.find(x=>x.name==="NativeGate").text,true),newNative=blocks(nb.find(x=>x.name==="NativeGate").text,true);
  check("all7 NativeGate methods retained",oldNative.length===7&&newNative.length===7&&eq(oldNative.map(x=>x.name),newNative.map(x=>x.name)));
  for(let n=0;n<newNative.length;n++){check("NativeGate."+newNative[n].name+" byte-identical",newNative[n].text===oldNative[n].text,{pin:hashText(newNative[n].text)});}
  const oldPre=ob.find(x=>x.name==="preflight").text,newPre=nb.find(x=>x.name==="preflight").text;
  const tailMarker='        body=(ROOT/target["source_path"]).read_text()';
  check("all four authentic source/API parser branches retained bytewise",oldPre.slice(oldPre.indexOf(tailMarker))===newPre.slice(newPre.indexOf(tailMarker)));
  check("new transport schema and hashes fail closed",newPre.includes('if index==0:\n                transport=target[role+"_transport"]')&&newPre.includes('assert set(transport)=={"commit","path","bytes","sha256","git_blob"}')&&newPre.includes('assert transport["bytes"]==target[role+"_bytes"]')&&newPre.includes('assert transport["sha256"]==target[role+"_sha256"]')&&newPre.includes('assert transport["git_blob"]==target[role+"_git_blob"]')&&newPre.includes('assert role+"_transport" not in target'));
  check("both existing Git object and complete-byte checks retained",newPre.includes('assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]')&&newPre.includes('assert git("show",origin)==path.read_bytes()'));
  function diff(a,z,path=""){if(eq(a,z))return;if(a!==null&&z!==null&&typeof a==="object"&&typeof z==="object"&&Array.isArray(a)===Array.isArray(z)){for(const k of Object.keys(a)){const p=path+"/"+k;if(!(k in z))scopeChanges.push({path:p,operation:"remove",before:a[k]});else diff(a[k],z[k],p);}for(const k of Object.keys(z))if(!(k in a))scopeChanges.push({path:path+"/"+k,operation:"add",after:z[k]});}else scopeChanges.push({path,operation:"replace",before:a,after:z});}
  diff(b,s);
  const expected=["/status","/source_commit","/activation_base","/root_control_review","/independent_control_review","/targets/0/source_transport","/targets/0/audit_transport","/targets/1/original_source_review/commit","/targets/1/original_source_review/path"];
  check("exact nine scope differences and no other modifications",scopeChanges.length===9&&eq(scopeChanges.map(p=>p.path).sort(),expected.sort()));
  function applyScope(obj,p,reverse=false) {
    const path=p.path.split("/").slice(1);let cursor=obj;
    for(const key of path.slice(0,-1))cursor=cursor[key];
    const key=path[path.length-1],op=reverse?{add:"remove",remove:"add",replace:"replace"}[p.operation]:p.operation;
    const before=reverse?p.after:p.before,after=reverse?p.before:p.after;
    if(op==="add"){if(Object.prototype.hasOwnProperty.call(cursor,key))throw Error("scope addition already exists");cursor[key]=after;}
    else {if(!Object.prototype.hasOwnProperty.call(cursor,key)||!eq(cursor[key],before))throw Error("scope before mismatch");if(op==="remove")delete cursor[key];else cursor[key]=after;}
  }
  const sf=JSON.parse(input.scopeBefore),si=JSON.parse(input.scopeAfter);
  for(const p of scopeChanges)applyScope(sf,p);
  for(const p of scopeChanges.slice().reverse())applyScope(si,p,true);
  check("whole scope forward byte reconstruction",JSON.stringify(sf,null,2)+"\n"===input.scopeAfter);
  check("whole scope inverse byte reconstruction",JSON.stringify(si,null,2)+"\n"===input.scopeBefore);
  check("genuine UNFROZEN source base root peer fields",s.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
  check("fixed4 modules7 endpoints12 stages7 old scope",s.new_module_count===4&&s.new_endpoint_count===7&&s.new_native_stages===12&&s.old_module_count===7&&s.targets.length===4&&s.targets.flatMap(x=>x.endpoints).length===7);
  check("all historical source audit origins and pin fields untouched",s.targets.every((t,n)=>["source_origin_commit","source_origin_path","audit_origin_commit","audit_origin_path","source_bytes","source_sha256","source_git_blob","audit_bytes","audit_sha256","audit_git_blob","source_path","audit_path","module","endpoints","imports","source_axiom_commands","audit_axiom_commands","explicit_imported_types","source_or_audit_edited"].every(k=>eq(t[k],b.targets[n][k]))));
  check("target0 still reviewed at genuine be303 original",s.targets[0].source_origin_commit==="be303bedbe0bf068325dec35f616c9b4da986caa"&&s.targets[0].audit_origin_commit===s.targets[0].source_origin_commit&&eq(s.targets[0].original_source_review,b.targets[0].original_source_review));
  check("all target2 and target3 descriptors unchanged",eq(s.targets[2],b.targets[2])&&eq(s.targets[3],b.targets[3]));
  const oldT1=JSON.parse(JSON.stringify(b.targets[1])),newT1=JSON.parse(JSON.stringify(s.targets[1]));oldT1.original_source_review.commit=newT1.original_source_review.commit;oldT1.original_source_review.path=newT1.original_source_review.path;
  check("target1 changes only review transport commit and path",eq(oldT1,newT1));
  for(const role of ["source","audit"]){
    const t=s.targets[0],p=t[role+"_transport"],raw=input.transportBodies[role],h=hashText(raw.content);
    check("target0 "+role+" complete actual copy matches historical reviewed pin",h.bytes===t[role+"_bytes"]&&h.sha256===t[role+"_sha256"]&&h.git_blob_sha1===t[role+"_git_blob"]&&raw.sha===h.git_blob_sha1,{pin:h});
    check("target0 "+role+" explicit transport locator is actual base copy",p.commit===input.cfg.base&&p.path===t[role+"_path"]&&p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob===h.git_blob_sha1);
  }
  const r0=JSON.parse(input.review0.content),r1=JSON.parse(input.transportBodies.review.content);
  check("original Head312 source review still authentic and unchanged",hashText(input.review0.content).git_blob_sha1===s.targets[0].original_source_review.git_blob&&r0.reviewed_commit===s.targets[0].source_origin_commit&&r0.source.path===s.targets[0].source_origin_path&&r0.audit.path===s.targets[0].audit_origin_path);
  for(const role of ["source","audit"]){const p=r0[role],t=s.targets[0];check("Head312 original review "+role+" contract preserved",p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob_sha1===t[role+"_git_blob"]);}
  const rp=s.targets[1].original_source_review,rh=hashText(input.transportBodies.review.content);
  check("FourthIncoming review full actual copy and origin preserved",rp.commit===input.cfg.base&&rp.path===input.cfg.prefix+"/"+rp.local_file&&rp.bytes===rh.bytes&&rp.sha256===rh.sha256&&rp.git_blob===rh.git_blob_sha1&&input.transportBodies.review.sha===rh.git_blob_sha1&&r1.immutable_commit===s.targets[1].source_origin_commit);
  check("FourthIncoming genuine review schema and complete contract unaffected",r1.schema==="p196-head117-fourth-incoming-independent-source-api-review-v1"&&r1.concrete_mathematical_or_api_gaps.length===0&&r1.source_corrections_requested.length===0&&r1.public_contract.source_and_audit_premises_token_identical===true);
  const requested=new Set();for(let n=0;n<s.targets.length;n++){const t=s.targets[n];for(const role of ["source","audit"])requested.add(n===0?t[role+"_transport"].commit:t[role+"_origin_commit"]);requested.add(t.original_source_review.commit);}
  check("new source/review fetch set excludes failed be303 and includes actual71ed",!requested.has("be303bedbe0bf068325dec35f616c9b4da986caa")&&requested.has(input.cfg.base),{immutable_source_review_fetches:[...requested].sort()});
  check("historic failure is preflight-only and has no mathematical credit",input.failure.status==="ORIGINAL_PREFLIGHT_FAILURE_NO_LEAN"&&input.failure.run.id===51807932567&&input.failure.job.id===160165992872&&input.failure.failure.historical_commit==="be303bedbe0bf068325dec35f616c9b4da986caa"&&input.failure.new_lean_compiles===0&&input.failure.new_replays===0&&input.failure.new_audits===0&&input.failure.old_object_restoration_attempted===false&&input.failure.acceptance===false);
  check("zero native and old-restoration scope values unchanged",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0&&b[k]===0)&&s.target_sources_unchanged===true&&s.authentic_original_receipt_binding===true&&s.canonical_verifier_invoked===false);
  check("inherited base has no active Head749 workflow",input.workflows.filter(x=>x.name.startsWith("research-serotine95-")).every(x=>x.name==="research-serotine95-metadata.yml"));
  return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,scope_changes:scopeChanges,function_bindings:spans,old_target_descriptor:oldHash,new_target_descriptor:newHash};
}
