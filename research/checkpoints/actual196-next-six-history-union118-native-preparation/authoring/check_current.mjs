function blocks(source){const m=[...source.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)],o={};for(let n=0;n<m.length;n++)o[m[n][1]]=source.slice(m[n].index,n+1<m.length?m[n+1].index:source.length);return o;}
function methods(source){const m=[...source.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)],classEnd=source.indexOf("\ndef execute():",m[0].index);return Object.fromEntries(m.map((v,n)=>[v[1],source.slice(v.index,n+1<m.length?m[n+1].index:classEnd+1)]));}
function canonicalReceiverData(value){const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;return JSON.stringify(sort(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function checkSixCurrentSources(I,H){
 const checks=[],ck=(name,value)=>{checks.push({name,passed:!!value});if(!value)throw Error(name);},norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),ordered=(x,n)=>Array.isArray(x)?x:n.map(k=>x[k]);
 ck("exact six module and nine endpoint cohort",I.targets.length===6&&I.targets.reduce((n,t)=>n+t.endpoints.length,0)===9);
 ck("accepted width eleven excluded from new targets",I.targets.every(t=>!t.module.endsWith(".Actual196WidthElevenProfile")));
 ck("six-module schema allowlist",I.schemas.schema==="p196-next-six-source-review-schema-allowlist-v1");
 ck("full inventory cohort",I.inventory.new_module_count===6&&I.inventory.new_endpoint_count===9&&eq(I.inventory.modules.map(r=>r.module),I.targets.map(t=>t.module)));
 for(let index=0;index<I.targets.length;index++){
  const t=I.targets[index],F=I.files[t.module],body=F.source.content,audit=F.audit.content,R=JSON.parse(F.review.content),names=t.endpoints,label=t.module+".";
  for(const role of ["source","audit"]){const p=H(F[role].content);ck(label+role+" complete bytes",eq(p,{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]}));}
  ck(label+"current genuine report bytes",eq(H(F.review.content),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,t.original_source_review[k]]))));
  ck(label+"genuine selected schema",R.schema===t.source_review_schema&&R.schema===I.schemas.per_module[t.module]&&I.schemas.allowed.includes(R.schema));
  ck(label+"genuine exact subject",R.module===t.module&&eq(R.endpoints,names));
  ck(label+"source only genuine status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.checks_failed===0&&R.native_acceptance===false);
  ck(label+"selected snapshot",I.schemas.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&(t.review_snapshot_commit===null?!("reviewed_commit" in R):R.reviewed_commit===t.review_snapshot_commit));
  for(const role of ["source","audit"]){
   const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],entry=R[role],commits=aliases.filter(k=>k in R).map(k=>R[k]);if("commit" in entry)commits.push(entry.commit);
   ck(label+role+" declared origin aliases",commits.length>0&&commits.every(x=>x===t[role+"_origin_commit"]));
   ck(label+role+" declared complete file",entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"]);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>k in entry).map(k=>entry[k]);ck(label+role+" declared Git aliases",blobs.length>0&&blobs.every(x=>x===t[role+"_git_blob"]));
  }
  const publicMap={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const name=t.module+"."+m[1],end=body.indexOf(":=",m.index+m[0].length);ck(label+"public declaration "+m[1],!(name in publicMap)&&end>=0);publicMap[name]=body.slice(m.index+m[0].length,end);}
  const ex=[...audit.matchAll(/^example\b/gm)],expanded={};ck(label+"full imported example count",ex.length===names.length);for(let n=0;n<ex.length;n++){const m=ex[n],end=audit.indexOf(":=",m.index+m[0].length);ck(label+"full imported type delimiter "+n,end>=0);expanded[names[n]]=audit.slice(m.index+m[0].length,end);}
  ck(label+"exact public endpoint set",eq(Object.keys(publicMap).sort(),[...names].sort()));
  const rawPublic=names.map(n=>publicMap[n]),rawExpanded=names.map(n=>expanded[n]),fullPublic=rawPublic.map(x=>x.trim()),fullExpanded=rawExpanded.map(x=>x.trim());
  ck(label+"complete public and imported types",eq(fullPublic,fullExpanded));
  const rep=t.source_review_representation;ck(label+"selected representation",I.schemas.representation_per_module[t.module]===rep);
  if(rep==="standard-endpoint-maps-trimmed"){ck(label+"complete genuine full maps",!Array.isArray(R.full_public_types)&&!Array.isArray(R.full_expanded_types)&&eq(Object.keys(R.full_public_types).sort(),[...names].sort())&&eq(Object.keys(R.full_expanded_types).sort(),[...names].sort())&&eq(ordered(R.full_public_types,names),fullPublic)&&eq(ordered(R.full_expanded_types,names),fullExpanded));}
  else if(rep==="standard-ordered-arrays-raw"){ck(label+"complete genuine ordered raw arrays",eq(R.full_public_types,rawPublic)&&eq(R.full_expanded_types,rawExpanded));}
  else{ck(label+"exact custom full raw contract",rep==="root95-ordered-raw-arrays"&&R.schema==="p196-root95-oldest-forward-r1-genuine-review-v1"&&eq(R.raw_public_types,rawPublic)&&eq(R.raw_expanded_types,rawExpanded));}
  for(const [key,value] of [["raw_public_types",rawPublic],["raw_expanded_types",rawExpanded]])if(key in R)ck(label+"complete declared "+key,eq(ordered(R[key],names),value));
  const form=I.schemas.explicit_imported_types_representation_per_module[t.module];ck(label+"exact selected imported type representation",form==="exact-count"?Number.isInteger(R.explicit_imported_types)&&R.explicit_imported_types===names.length:form==="true-flag-with-explicit-full-count"?R.explicit_imported_types===true&&R.full_type_count===names.length:form==="absent-with-full-type-count"&&!Object.hasOwn(R,"explicit_imported_types")&&R.full_type_count===names.length);
  for(const k of ["full_type_count","full_endpoint_count"])if(k in R)ck(label+"declared "+k,R[k]===names.length);
  for(const k of ["explicit_argument_counts","argument_order"])if(k in R){const actual=ordered(R[k],names).map(x=>typeof x==="string"?x.split(/\s+/):x);ck(label+"declared "+k,eq(actual,names.map(n=>t[k][n])));}
  const row=I.inventory.modules[index];ck(label+"full inventory public maps",eq(row.full_public_types,Object.fromEntries(names.map((n,k)=>[n,fullPublic[k]])))&&eq(row.full_expanded_types,Object.fromEntries(names.map((n,k)=>[n,fullExpanded[k]]))));
  ck(label+"full inventory raw maps",eq(row.raw_public_types,publicMap)&&eq(row.raw_expanded_types,expanded));
  ck(label+"whole source direct imports",eq([...body.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));
  ck(label+"whole imported audit direct import",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[t.module]));
  ck(label+"audit all axiom command names",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names));
  ck(label+"source all axiom command names",eq([...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands));
  ck(label+"no source edits by this preparation",t.source_or_audit_edited===false);
 }
 return {schema:"p196-next-six-current-source-contract-author-checks-v1",passed:checks.length,failed:0,checks,modules:6,full_endpoints:9,complete_source_audit_review_bodies:18,native_processes:0,accepted_proof_replays:0,original_requests:0,qualification:"Complete current ordinary source/API bindings only. Genuine mathematical findings remain attributed to the selected reviewers; this check is not native acceptance."};
}


function checkWidthElevenReceivedData(I,H){
 const C=JSON.parse(I.case),D=JSON.parse(I.descriptor),B=JSON.parse(I.batch),U=JSON.parse(I.base_union),V=C.providers[0],M=V.module,F=I.ordinary_members;
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},pair=x=>({bytes:x.bytes,sha256:x.sha256});
 ck("actual verified one-provider batch",B.status==="VERIFIED"&&B.selected_module_count===1&&B.full_endpoint_count===2&&B.selected_member_count===10&&B.received_original_requests===1);
 ck("exact verified descriptor",D.status==="VERIFIED"&&D.schema==="p196-verified-original-modules-receiving-v2"&&eq(D.module_order,[M])&&D.selected_member_count===10&&D.original_stage_receipts===3);
 ck("exact receiving process boundary",D.native_processes===0&&D.accepted_proof_processes===0&&D.ref_mutations===0&&D.received_original_requests===1);
 ck("literal original group",eq(D.original,C.original)&&eq(D.original_partition,C.original_partition)&&D.purpose===C.purpose&&D.original_source_packet_commit===C.original_source_packet_commit);
 ck("whole CASE identity",eq(H(I.case),{bytes:D.case_origin.bytes,sha256:D.case_origin.sha256,git_blob:D.case_origin.git_blob}));
 ck("all complete historical117 metadata",D.historical_context_provider_count===117&&eq(D.expected_old_objects,C.expected_old_objects)&&D.dependency_context_sha256===C.dependency_context_sha256);
 ck("complete accepted record and type custody",eq(D.accepted_records,[V.accepted_record])&&eq(D.full_public_types,{[M]:V.full_type})&&eq(D.canonical_keys,{[M]:null}));
 ck("actual carrier identity",D.carrier.commit==="e84481b8f7efeae92ba0676244d1a8197c509fff"&&D.carrier.tree==="ccb2d428cd4ef78262823df6ff0d7256b2498fee"&&D.carrier.format==="immutable-git-members"&&D.case_origin.commit===D.carrier.commit);
 ck("actual descriptor identity",B.groups[0].descriptor_origin.commit==="a83b478cc913d52c5707b843df091b657a5291ac"&&eq(H(I.descriptor),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,B.groups[0].descriptor_origin[k]]))));
 ck("original native identity distinct from receiver identity",D.original.run_id===52189351223&&D.receiver.run_id===52195687753&&D.receiver.reviewed_source_commit==="8f2b7d70f69f121103d8f86e9b48d3fa7d4d803b");
 const context=JSON.parse(F.dependency_context),identity=JSON.parse(F.run_identity),art=JSON.parse(F.artifact_bindings),accepted=JSON.parse(F[M+"/accepted_record"]);
 ck("whole received accepted record",eq(accepted,V.accepted_record));
 ck("whole received original run identity",identity.source_commit===C.original.head&&identity.github_run_id===String(C.original.run_id)&&identity.github_run_attempt==="1"&&identity.full_cohort_acceptance_present===false&&identity.canonical_ledger_written===false&&identity.canonical_verifier_invoked===false);
 ck("received original117 context exact count",context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&context.old_module_count===117&&context.provider_union_count===117&&context.source_object_files===234&&Object.keys(context.dependencies).length===117&&context.provider_union_sha256===H(I.base_union).sha256);
 for(const row of U.providers){const dep=context.dependencies[row.module];ck("unchanged original117 source/object "+row.module,dep&&eq(pair(dep.source),pair(row.source))&&eq(pair(dep.object),pair(row.object)));}
 ck("original context process boundary",context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.receiver_original_requests===0&&context.ledger_written===false&&context.lake_trace_synthesized===false);
 ck("W11 direct dependencies present before append",V.imports.every(m=>U.order.includes(m)));
 for(const dep of V.imports)ck("literal W11 direct dependency "+dep,["source","object"].every(role=>eq(pair(context.dependencies[dep][role]),V.direct_dependency_pins[dep][role])));
 ck("W11 absent from existing base117",!U.order.includes(M)&&U.providers.length===117);
 ck("source and audit exact complete pins",eq(H(F[M+"/source"]),V.source)&&eq(H(F[M+"/audit"]),V.audit));
 const expectedKeys=[...Object.keys(C.shared_member_paths),...Object.keys(V.member_paths).map(role=>M+"/"+role)].sort();
 ck("exact ten carrier member roles",eq(Object.keys(D.carrier.members).sort(),expectedKeys));
 ck("exact nine ordinary received inputs",eq(Object.keys(F).sort(),expectedKeys.filter(k=>!k.endsWith("/object"))));
 for(const [role,o] of Object.entries(D.carrier.members)){
  ck("whole received role path "+role,o.commit===D.carrier.commit&&o.path===C.output_prefix+"/members/"+o.original_member&&o.original_member===(role.startsWith(M+"/")?V.member_paths[role.slice(M.length+1)]:C.shared_member_paths[role]));
  if(role.endsWith("/object"))ck("W11 accepted object metadata only",eq(pair(o),V.object)&&o.git_blob==="489ec502bad5a8adc564abe9b63b906fc64d7223");
  else ck("complete ordinary member pin "+role,eq(H(F[role]),{bytes:o.bytes,sha256:o.sha256,git_blob:o.git_blob}));
  if(role!=="artifact_bindings")ck("original artifact binding "+role,eq(pair(art.files[o.original_member]),pair(o)));
 }
 for(const role of ["compile","replay","audit"]){const raw=F[M+"/"+role+"_receipt"],saved=V.saved_stage_records.find(s=>s.kind===role);ck("complete saved original "+role+" receipt",eq(JSON.parse(raw),saved)&&JSON.parse(raw).status==="PASS"&&H(raw).sha256===V.accepted_record.stage_receipts.find(s=>s.name==="01-"+role).sha256);}
 const selected=Object.values(D.carrier.members).reduce((n,o)=>n+o.bytes,0);
 ck("unchanged restoration transport caps",selected+H(I.descriptor).bytes<=16777216&&V.object.bytes<=8388608&&Object.entries(D.carrier.members).filter(([k])=>!k.endsWith("/object")).every(([,o])=>o.bytes<=1048576));
 return {schema:"p196-width-eleven-provider118-received-metadata-checks-v1",passed:checks.length,failed:0,checks,ordinary_member_bodies:9,opaque_member_body_reads:0,selected_member_bytes:selected,descriptor_bytes:H(I.descriptor).bytes,selected_and_descriptor_bytes:selected+H(I.descriptor).bytes,native_processes:0,original_requests:0,qualification:"Complete received ordinary metadata and exact saved source-stage records only; the object body is not requested and no original parser or accepted Lean process is invoked."};
}



function checkNative118(M,B,H0){
 const memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,H0(s));return memo.get(s);};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),J=s=>JSON.parse(s);
 const C={},O={},D={},L={},RM={};
 ck("exact 91 complete reference inputs",M.references.length===91&&Object.keys(B).length===91);
 ck("ordinary versus metadata boundary",M.ordinary_blob_count===86&&M.metadata_reference_count===5);
 const names=new Set();
 for(const r of M.references){
  ck("complete reference "+r.key,!names.has(r.key)&&typeof B[r.key]==="string"&&eq(H(B[r.key]),r.pin||r.serialized_pin));names.add(r.key);
  if(r.kind==="ordinary_blob")ck("ordinary reference boundary "+r.key,!/\.(?:olean|tar|gz|zip|log)$|(?:^|\/)ORIGINAL[^/]*LOG/i.test(r.path));
  for(const[prefix,out]of [["current/",C],["baseline/",O],["bound/",D],["inherited/",L],["received/member/",RM]])if(r.key.startsWith(prefix))out[r.key.slice(prefix.length)]=B[r.key];
 }
 ck("complete serialized input byte count",Object.values(B).reduce((n,s)=>n+H(s).bytes,0)===M.complete_serialized_input_bytes);
 const dataMeta=J(B["metadata/data_commit"]),coreMeta=J(B["metadata/core_commit"]),boundMeta=J(B["metadata/binding_commit"]);
 ck("actual DATA parent and root",dataMeta.commit===M.data_core&&dataMeta.tree==="21d6993a46d9908bb30bd550aab2d448f9709943"&&eq(dataMeta.parents,["43f2a07df33148ec277571d2ea67d6c0359797ea"]));
 ck("actual current source parent and root",coreMeta.commit===M.source_core&&coreMeta.tree==="3cf6bf6b29ca818fce0dc6137ee7c5aad1049781"&&eq(coreMeta.parents,[M.data_core]));
 ck("actual documentary binding parent",boundMeta.commit===M.binding_commit&&eq(boundMeta.parents,[M.source_core]));
 const leafs=J(B["metadata/core_tree"]),dataLeafs=J(B["metadata/data_tree"]),by=Object.fromEntries(leafs.map(x=>[x.path,x])),dataBy=Object.fromEntries(dataLeafs.map(x=>[x.path,x]));
 ck("exact physical current and DATA leaf inventories",leafs.length===604&&dataLeafs.length===595&&Object.keys(by).length===604&&leafs.every(x=>x.mode==="100644"&&x.type==="blob"));
 const changes=leafs.filter(x=>!dataBy[x.path]||!eq(x,dataBy[x.path])).map(x=>x.path).sort(),readback=J(D["binding/CORE_READBACK.json"]);
 ck("exact twelve physical source changes",eq(changes,Object.keys(readback.whole_files).sort())&&changes.length===12&&dataLeafs.every(x=>by[x.path]));
 for(const n of changes)ck("actual source whole leaf "+n,H(C[n]).git_blob===by[n].sha&&H(C[n]).bytes===by[n].size&&eq(H(C[n]),pin(readback.whole_files[n])));
 const s=C["prepare_next_history_gate.py"],old=O["prepare_next_history_gate.py"],delta=J(C["CONTROL_DELTA.json"]),funs=J(C["FUNCTION_BINDINGS.json"]);
 function jsonConst(source,name){
  const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(source);if(!m)throw Error("Missing JSON constant "+name);const start=m.index+m[0].length;
  let depth=0,quoted=false,escaped=false;
  for(let n=start;n<source.length;n++){const c=source[n];if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c==="{"||c==="[")depth++;if(c==="}"||c==="]"){depth--;if(depth===0)return J(source.slice(start,n+1));}}
  throw Error("Incomplete JSON constant "+name);
 }
 function applyPositions(source,frames,inverse){
  const order=inverse?[...frames].reverse():frames;
  for(const f of order){const a=inverse?f.after:f.before,b=inverse?f.before:f.after,ps=inverse?f.after_positions:f.before_positions;
   ck("controller frame "+(inverse?"inverse ":"forward ")+f.id,ps.length===f.count&&ps.every(p=>source.slice(p,p+a.length)===a));
   for(const p of [...ps].sort((a,b)=>b-a))source=source.slice(0,p)+b+source.slice(p+a.length);
  }return source;
 }
 ck("50 complete current controller frames",delta.controller.frames.length===50);
 ck("controller complete before pin",eq(H(old),delta.controller.before));
 ck("controller complete after pin",eq(H(s),delta.controller.after));
 ck("controller forward exact",applyPositions(old,delta.controller.frames,false)===s);
 ck("controller inverse exact",applyPositions(s,delta.controller.frames,true)===old);
 function replaceFrames(before,after,frames,label){
  let v=before;
  for(const[fno,f]of frames.entries()){const n=v.split(f.before).length-1;ck(label+" forward frame "+fno,n===(f.count||1));v=v.split(f.before).join(f.after);}
  ck(label+" whole forward",v===after);v=after;
  for(const[fno,f]of [...frames].reverse().entries()){const n=v.split(f.after).length-1;ck(label+" inverse frame "+fno,n===(f.count||1));v=v.split(f.after).join(f.before);}
  ck(label+" whole inverse",v===before);
 }
 for(const[n,k]of [["research-serotine95-next-history.yml.txt","workflow"],["git_origin_cache.py","origin_cache_adapter"],["source_review_contract.py","source_review_contract"]]){
  ck(k+" complete before and after pins",eq(H(O[n]),delta[k].before)&&eq(H(C[n]),delta[k].after));replaceFrames(O[n],C[n],delta[k].frames,k);
 }
 const rd=J(C["RESTORATION_DELTA.json"]),rest=C["restore_received_width_eleven.py"],priorRest=O["restore_received_native8_three.py"];
 ck("44 complete new-restorer line frames",rd.frames.length===44&&Array.isArray(rd.bindings_pending)&&rd.bindings_pending.length===0&&eq(H(priorRest),rd.before)&&eq(H(rest),rd.after));
 function linesApply(source,frames,inverse){const a=source.split("\n");for(const f of frames){const x=inverse?f.after:f.before,y=inverse?f.before:f.after;ck("restorer "+(inverse?"inverse ":"forward ")+f.line_index,a[f.line_index]===x);a[f.line_index]=y;}return a.join("\n");}
 ck("restorer whole forward",linesApply(priorRest,rd.frames,false)===rest);ck("restorer whole inverse",linesApply(rest,rd.frames,true)===priorRest);
 ck("controller/restorer delta authority agrees",eq(delta.width_eleven_restorer.before,rd.before)&&eq(delta.width_eleven_restorer.after,rd.after)&&eq(delta.width_eleven_restorer.delta,rd));
 const oldBlocks=blocks(old),newBlocks=blocks(s),oldMethods=methods(old),newMethods=methods(s);
 ck("exact 28 top-level callable boundaries",Object.keys(oldBlocks).length===28&&eq(Object.keys(oldBlocks),Object.keys(newBlocks))&&funs.controller.length===28);
 for(const f of funs.controller)ck("whole callable binding "+f.name,eq(H(oldBlocks[f.name]),f.before)&&eq(H(newBlocks[f.name]),f.after)&&f.literal===(oldBlocks[f.name]===newBlocks[f.name]));
 ck("exact five changed controller blocks",eq(funs.controller.filter(x=>!x.literal).map(x=>x.name),["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 ck("exact seven native method boundaries",Object.keys(oldMethods).length===7&&eq(Object.keys(oldMethods),Object.keys(newMethods))&&funs.native_methods.length===7);
 for(const f of funs.native_methods)ck("whole native method "+f.name,eq(H(oldMethods[f.name]),f.before)&&eq(H(newMethods[f.name]),f.after)&&f.literal===(oldMethods[f.name]===newMethods[f.name]));
 ck("five literal native methods including stage",eq(funs.native_methods.filter(x=>x.literal).map(x=>x.name),["sources","objects","require_integrity","direct_dependencies","stage"])&&funs.literal_native_methods===5);
 ck("literal native stage 5290 bytes",newMethods.stage===oldMethods.stage&&H(newMethods.stage).bytes===5290&&H(newMethods.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 ck("strict original process flags",eq(jsonConst(s,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 ck("fixed memory and timeout",/^CAP=8\*1024\*\*3$/m.test(s)&&/^BUDGET=1200$/m.test(s)&&newBlocks.native_limits===oldBlocks.native_limits&&newBlocks.child_limits===oldBlocks.child_limits);
 const target=J(C["RUNTIME_TARGETS.json"]).targets,scope=J(C["scope.json"]),inventory=J(C["FULL_TYPE_INVENTORY.json"]),schemas=J(C["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 const ip=jsonConst(s,"INPUT_PINS"),oldip=jsonConst(old,"INPUT_PINS"),roles=jsonConst(newBlocks.bind_control_review.replace(/^    /gm,""),"expected"),controlFiles=jsonConst(s,"CONTROL_FILES"),execFiles=jsonConst(s,"EXECUTABLE_INPUT_FILES"),contract=J(D["CONTROL_REVIEW_CONTRACT.json"]);
 ck("complete current dimensions",Object.keys(ip).length===53&&Object.keys(roles).length===56&&controlFiles.length===74&&execFiles.length===65);
 ck("exact seven updated inherited pin entries",eq(Object.keys(oldip).filter(k=>!eq(oldip[k],ip[k])).sort(),["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py"].sort()));
 ck("exact four new pin entries",eq(Object.keys(ip).filter(k=>!(k in oldip)).sort(),["PROVIDER_UNION118.json","restore_received_width_eleven.py","EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json","received-width-eleven-groups/run-52189351223/CASE.json"].sort()));
 for(const[n,p]of Object.entries(ip))ck("complete physical input "+n,Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"&&p.bytes>0&&by[n]?.sha===p.git_blob&&by[n]?.size===p.bytes&&(C[n]?eq(H(C[n]),p):eq(oldip[n],p)));
 for(const[role,n]of Object.entries(roles)){const p=contract.roles[role];ck("complete physical review role "+role,p?.path===M.prefix+"/"+n&&by[n]?.sha===p.git_blob&&by[n]?.size===p.bytes&&(C[n]?eq(H(C[n]),pin(p)):true));}
 ck("all named controls and executable inputs are physical",new Set(controlFiles).size===74&&new Set(execFiles).size===65&&controlFiles.every(n=>by[n])&&execFiles.every(n=>by[n]));
 ck("runtime inputs ready while source unarmed",/^RECOVERY_INPUTS_READY=True$/m.test(s)&&scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("fixed six targets and nine full endpoints",target.length===6&&target.reduce((n,t)=>n+t.endpoints.length,0)===9&&eq(jsonConst(s,"EXPECTED_MODULES"),target.map(t=>t.module))&&eq(jsonConst(s,"EXPECTED_ENDPOINTS"),target.flatMap(t=>t.endpoints))&&eq(scope.targets,target));
 ck("current target descriptor fingerprint",H(canonicalReceiverData(target)).sha256===scope.target_descriptor_sha256||s.includes('TARGET_DESCRIPTOR_SHA="'+H(canonicalReceiverData(target)).sha256+'"'));
 ck("no W11 target or new audit",target.every(t=>!t.module.endsWith(".Actual196WidthElevenProfile"))&&scope.new_module_count===6&&scope.new_endpoint_count===9&&scope.new_native_stages===18&&scope.old_module_count===118);
 const oldTargets=J(O["RUNTIME_TARGETS.json"]).targets,oldInventory=J(O["FULL_TYPE_INVENTORY.json"]);
 for(let n=1;n<6;n++){const t=target[n],prior=oldTargets[n+1];ck("other-five literal authority "+t.module,["module","endpoints","source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","audit_bytes","audit_sha256","audit_git_blob","imports","original_source_review","review_snapshot_commit","review_snapshot_files"].every(k=>eq(t[k],prior[k])));}
 for(const row of inventory.modules){const prev=oldInventory.modules.find(x=>x.module===row.module);ck("all full and raw type inventory preserved "+row.module,!!prev&&Object.keys(row).filter(k=>/type|raw/.test(k)).every(k=>eq(row[k],prev[k])));}
 ck("current SmallFourth measured source and original audit",target[0].source_origin_commit==="350e701b0f14404b3275bed0c73ba41f12299bb6"&&target[0].audit_origin_commit==="91a31565a10614483cc172fed56048e60f19eb6e"&&target[0].original_source_review.commit==="0cb78ce3aafbcd18ea6798b8d0678f26ca41f8a2");
 const sourceFiles={};
 for(const t of target)sourceFiles[t.module]={source:{content:C[t.source_path.slice(M.prefix.length+1)]},audit:{content:C[t.audit_path.slice(M.prefix.length+1)]},review:{content:C[t.original_source_review.local_file]}};
 const sourceChecks=checkSixCurrentSources({targets:target,schemas,inventory,files:sourceFiles},H);
 ck("returned complete source/API component",sourceChecks.passed===209&&sourceChecks.failed===0);
 const caseText=C["received-width-eleven-groups/run-52189351223/CASE.json"],descText=B["received/descriptor"],desc=J(descText),receivedCase=J(caseText),batch=J(B["received/batch"]);
 ck("actual CASE identical through receiving and runtime",caseText===B["received/case"]);
 const receivedChecks=checkWidthElevenReceivedData({case:caseText,descriptor:descText,batch:B["received/batch"],base_union:O["PROVIDER_UNION117.json"],ordinary_members:RM},H);
 ck("returned received ordinary metadata component",receivedChecks.passed===170&&receivedChecks.failed===0);
 const union=J(C["PROVIDER_UNION118.json"]),baseUnion=J(O["PROVIDER_UNION117.json"]),w=union.providers[117],plan=J(C["EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json"]),group=plan.groups[0];
 ck("complete118 exact base117 preservation",union.provider_count===118&&union.source_object_files===236&&union.providers.length===118&&eq(union.providers.slice(0,117),baseUnion.providers)&&eq(union.order,baseUnion.order.concat([w.module]))&&/^EXPECTED_OLD_MODULES=EXPECTED_UNION117_MODULES\+EXPECTED_WIDTH_ELEVEN_MODULES$/m.test(s)&&eq(jsonConst(s,"EXPECTED_UNION117_MODULES").concat(jsonConst(s,"EXPECTED_WIDTH_ELEVEN_MODULES")),union.order));
 ck("actual W11 sole appended provider",w.module==="P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile"&&w.restoration==="received_width_eleven"&&w.accepted_key===null&&w.trace===null&&w.accepted_proof_replay_allowed===false&&w.object.bytes===312672&&w.object.git_blob==="489ec502bad5a8adc564abe9b63b906fc64d7223");
 ck("actual single-group plan",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.groups.length===1&&plan.provider_count_before===117&&plan.provider_count_after===118&&plan.extra_provider_count===1&&plan.source_object_files_before===234&&plan.source_object_files_added===2&&plan.source_object_files_after===236&&eq(plan.module_order,[w.module]));
 ck("complete plan/helper actual pins",eq(plan.base_union_pin,H(O["PROVIDER_UNION117.json"]))&&eq(plan.complete_union_pin,H(C["PROVIDER_UNION118.json"]))&&eq(plan.validator_pin,H(C["validate_received_originals.py"]))&&eq(jsonConst(rest,"PLAN_PIN"),H(C["EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json"]))&&eq(jsonConst(rest,"COMPLETE_UNION_PIN"),H(C["PROVIDER_UNION118.json"])));
 ck("actual descriptor and portable carrier",eq(pin(group.descriptor_origin),H(descText))&&group.descriptor_origin.commit==="a83b478cc913d52c5707b843df091b657a5291ac"&&eq(group.carrier,desc.carrier)&&eq(group.case_origin,desc.case_origin)&&eq(group.receiver_identity,desc.receiver));
 ck("exact selected member bytes and inherited caps",plan.measured_selected_and_descriptor_bytes===637067&&plan.measured_largest_object_bytes===312672&&eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 ck("plan data-only process boundary",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 const oldRestBlocks=blocks(priorRest),newRestBlocks=blocks(rest);
 ck("new restorer changes only restore among callable bodies",eq(Object.keys(oldRestBlocks),Object.keys(newRestBlocks))&&Object.keys(oldRestBlocks).filter(k=>oldRestBlocks[k]!==newRestBlocks[k]).join(",")==="restore");
 ck("new restorer no subprocess or endpoint operation",!/\b(?:subprocess|urlopen|requests|Popen|os\.system)\b/.test(rest.replace(/^\s*#.*$/gm,"").replace(/^"""[\s\S]*?"""/m,""))&&rest.includes('path.chmod(0o444)')&&rest.includes('with path.open("xb")'));
 ck("new restorer exact validator and no canonical key",rest.includes('output = validator.validate_original_members(case, members)')&&rest.includes('descriptor["canonical_keys"] == {module: None for module in modules}')&&rest.includes('require(not list(context.rglob("*.trace"))'));
 ck("controller verifies append result and old117 snapshot",newBlocks.prepare.includes('old117_snapshot=canonical_json(old)')&&newBlocks.prepare.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION117_MODULES})==old117_snapshot')&&newBlocks.prepare.includes('assert w11_result["selected_member_count"]==10')&&newMethods.__init__.includes('assert w11_result["selected_member_count"]==10'));
 ck("accepted-provider integrity preserved in native stage",newMethods.stage===oldMethods.stage&&newMethods.require_integrity===oldMethods.require_integrity&&newMethods.direct_dependencies===oldMethods.direct_dependencies);
 for(const[n,body]of Object.entries(L))ck("literal inherited117 program "+n,H(body).git_blob===by[n]?.sha&&H(body).bytes===by[n]?.size&&!body.includes("actual196-next-seven-history-union117-native-preparation"));
 ck("literal native8 three-provider installer and plan",by["restore_received_native8_three.py"].sha===H(priorRest).git_blob&&by["EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json"].sha===H(O["EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json"]).git_blob);
 const project=J(C["PROJECT_CLOSURE.json"]),oldProject=J(O["PROJECT_CLOSURE.json"]);
 ck("exact project counts and legacy graft semantics",project.old_module_count===118&&project.new_module_count===6&&project.new_endpoint_count===9&&project.new_native_stages===18&&project.legacy_module_count===6&&project.legacy_graft_count===111);
 ck("project preserves all prior117 rows",eq(project.old_modules.slice(0,117),oldProject.old_modules)&&project.old_modules.length===118);
 ck("complete prospective124 unique order",project.project_order.length===124&&new Set(project.project_order).size===124&&project.new_modules.length===6&&eq(project.new_modules.map(x=>x.module),target.map(x=>x.module)));
 const order=new Map(project.project_order.map((m,i)=>[m,i]));
 ck("all project dependency edges precede consumers",Object.entries(project.project_edges).every(([m,deps])=>order.has(m)&&deps.every(d=>order.has(d)&&order.get(d)<order.get(m))));
 const cache=J(C["GIT_ORIGIN_CACHE_MANIFEST.json"]),oldCache=J(O["GIT_ORIGIN_CACHE_MANIFEST.json"]),cacheBinding=J(C["ORIGIN_CACHE_BINDING.json"]);
 const address=e=>e.original_commit+":"+e.original_path,newBy=new Map(cache.entries.map(e=>[address(e),e])),oldBy=new Map(oldCache.entries.map(e=>[address(e),e]));
 ck("exact401 cache addresses and75 origins",cache.entries.length===401&&newBy.size===401&&Object.keys(cache.original_api_commits).length===75&&cache.scope.addresses===401&&cache.scope.original_commits===75);
 ck("exact388 inherited mappings modulo local prefix",oldCache.entries.length===388&&oldCache.entries.every(e=>{const n=newBy.get(address(e));return n&&eq({...n,cache_path:e.cache_path},e)&&n.cache_path===e.cache_path.replace(oldCache.cache_prefix,cache.cache_prefix);}));
 ck("all71 prior origin records literal",Object.keys(oldCache.original_api_commits).length===71&&Object.entries(oldCache.original_api_commits).every(([k,v])=>eq(v,cache.original_api_commits[k])));
 const added=cache.entries.filter(e=>!oldBy.has(address(e))),expectedNew=[target[0].source_origin_commit+":"+target[0].source_origin_path,target[0].original_source_review.commit+":"+target[0].original_source_review.path,group.descriptor_origin.commit+":"+group.descriptor_origin.path,...Object.values(desc.carrier.members).map(o=>o.commit+":"+o.path)];
 ck("exact13 new ordinary and received addresses",added.length===13&&eq(added.map(address).sort(),expectedNew.sort()));
 ck("exact40 opaque and16 preserved unread logs",cache.entries.filter(e=>e.content_kind!=="utf8").length===40&&cache.scope.opaque_binary_entries===40&&cache.scope.unread_saved_log_entries===16);
 ck("all401 physical cache leaves bound",cache.entries.every(e=>{const l=by[e.cache_path.slice(M.prefix.length+1)];return l&&l.sha===e.expected.git_blob_sha1&&l.size===e.expected.bytes&&l.mode===e.expected.mode;})&&leafs.filter(x=>x.path.startsWith("origin-cache/")).length===401);
 ck("complete original cache path chains",cache.entries.every(e=>{const a=e.original_path_chain;return a.length>0&&cache.original_api_commits[e.original_commit].tree.sha===e.original_root_tree&&a[0].parent_tree_sha===e.original_root_tree&&a.every((x,i)=>i===0||x.parent_tree_sha===a[i-1].sha)&&a.at(-1).sha===e.expected.git_blob_sha1&&a.map(x=>x.path).join("/")===e.original_path;}));
 const newBodies={};
 newBodies[target[0].source_origin_commit+":"+target[0].source_origin_path]=C[target[0].source_path.slice(M.prefix.length+1)];
 newBodies[target[0].original_source_review.commit+":"+target[0].original_source_review.path]=C[target[0].original_source_review.local_file];
 newBodies[group.descriptor_origin.commit+":"+group.descriptor_origin.path]=descText;
 for(const[role,body]of Object.entries(RM)){const o=desc.carrier.members[role];newBodies[o.commit+":"+o.path]=body;}
 ck("all12 new ordinary bodies complete",Object.keys(newBodies).length===12&&added.filter(e=>e.content_kind==="utf8").every(e=>eq(H(newBodies[address(e)]),{bytes:e.expected.bytes,sha256:e.expected.sha256,git_blob:e.expected.git_blob_sha1})));
 ck("DATA cache snapshot and physical binding",cacheBinding.snapshot_commit===M.data_core&&cacheBinding.snapshot_tree===dataMeta.tree&&cacheBinding.snapshot_cache_tree==="b6049a4b3f6bb244abac84c448800ae8a9eb2258"&&cacheBinding.address_count===401&&cacheBinding.original_api_commit_count===75&&cacheBinding.opaque_member_count===40);
 ck("cache manifest ordinary origin binding",eq(pin(cacheBinding.manifest_origin),H(C["GIT_ORIGIN_CACHE_MANIFEST.json"]))&&cacheBinding.manifest_origin.commit===M.data_core&&scope.actual_data_snapshot===M.data_core);
 const bd=J(D["binding/BINDING_DELTA.json"]);
 ck("only four documentary source binding fields",bd.source_core===M.source_core&&bd.files.length===2&&bd.files.reduce((n,f)=>n+f.fields.length,0)===4&&bd.runtime_body_changes===0&&bd.scope_changes===0&&bd.input_pin_changes===0&&bd.activation===false);
 for(const f of bd.files){let value=J(C[f.path]);for(const x of f.fields){ck("documentary before "+f.path+"."+x.path[0],value[x.path[0]]===x.before);value[x.path[0]]=x.after;}ck("exact documentary forward "+f.path,JSON.stringify(value,null,2)+"\n"===D[f.path]&&eq(H(C[f.path]),f.before)&&eq(H(D[f.path]),f.after));}
 ck("current reviewed source bound",contract.reviewed_commit===M.source_core&&contract.source_identity_binding_pending===false&&contract.required_report_schema==="p196-next-six-union118-control-review-v1"&&contract.new_module_count===6&&contract.new_endpoint_count===9&&contract.old_module_count===118&&contract.new_native_stages===18);
 ck("two distinct current controls remain required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&contract.current_approval===null&&contract.future_activation_base===null);
 ck("current exact source preservation assertions",contract.required_literals.base117_restoration_preserved===true&&contract.required_literals.received_width_eleven_ready===true&&contract.required_literals.native_stage_body_preserved===true&&contract.required_literals.historical_git_fetches===0);
 const ready=J(D["READINESS.json"]);
 ck("source bound readiness still inactive",ready.source_core===M.source_core&&ready.current_source_identity_bound===true&&ready.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&ready.root_control_review===null&&ready.independent_control_review===null&&ready.activation_base===null);
 return {schema:"p196-native118-current-author-checks-v1",status:"SOURCE_METADATA_CHECKS_PASS_NATIVE_PENDING",source_core:M.source_core,data_core:M.data_core,binding_commit:M.binding_commit,current_checks_passed:checks.length,current_checks_failed:0,source_contract_checks:sourceChecks,received_metadata_checks:receivedChecks,passed:checks.length+sourceChecks.passed+receivedChecks.passed,failed:0,checks,complete_reference_count:M.references.length,ordinary_blob_references:M.ordinary_blob_count,metadata_references:M.metadata_reference_count,complete_serialized_input_bytes:M.complete_serialized_input_bytes,new_modules:6,full_types:9,native_stages:18,accepted_providers:118,native_processes:0,accepted_proof_replays:0,original_requests:0,opaque_body_reads:0,ref_mutations:0,qualification:"Returned JavaScript source/metadata checks over complete pinned references. No Python or Lean process, native gate, receiver, original parser, original/log/archive endpoint, opaque body or ref mutation is executed. These author checks do not replace the two genuine current control reviews."};
}
export {checkNative118};
