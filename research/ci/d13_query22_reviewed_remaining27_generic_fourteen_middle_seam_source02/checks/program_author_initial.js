function checkRemaining27Programs(){
 const P=load("r27:PROGRAMS"),H=eval("("+load("p196_hash_utf8_function")+")"),G=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")"),checks=[];
 function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
 for(const [role,p] of Object.entries(P)){
  for(const side of ["baseline","current"]){const b=p[side],h=H(b.text);ck(role+" "+side+" whole Git/SHA/bytes",G(b.text)===b.pin.blob&&h.sha256===b.pin.sha256&&h.bytes===b.pin.bytes);}
  let raw=p.baseline.text;
  for(const [i,e]of p.delta.body.edits.entries()){ck(role+" forward region"+i,raw.slice(e.index,e.index+e.old.length)===e.old);raw=raw.slice(0,e.index)+e.new+raw.slice(e.index+e.old.length);}
  ck(role+" whole forward",raw===p.current.text);
  for(const [i,e]of [...p.delta.body.edits].reverse().entries()){ck(role+" inverse region"+i,raw.slice(e.index,e.index+e.new.length)===e.new);raw=raw.slice(0,e.index)+e.old+raw.slice(e.index+e.new.length);}
  ck(role+" whole inverse",raw===p.baseline.text);
 }
 function fn(raw,name,indent=0){const a=raw.split("\n"),re=new RegExp("^"+" ".repeat(indent)+"def "+name+"\\("),s=a.findIndex(x=>re.test(x));if(s<0)throw Error("function missing "+name);let e=s+1;while(e<a.length){if(a[e].trim()&&!a[e].trimStart().startsWith("#")&&(a[e].match(/^ */)[0].length<=indent))break;e++;}return a.slice(s,e).join("\n");}
 for(const name of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ck("literal gate "+name,fn(P.gate.baseline.text,name)===fn(P.gate.current.text,name));
 for(const name of ["digest","safe"])ck("literal wrapper "+name,fn(P.wrapper.baseline.text,name)===fn(P.wrapper.current.text,name));
 for(const name of ["public","put","hardlink","pair_tuple","unchanged"])ck("literal wrapper "+name,fn(P.wrapper.baseline.text,name,4)===fn(P.wrapper.current.text,name,4));
 for(const role of ["selected_hosted_helper","selected_adjacent_helper"])for(const name of ["digest","safe","checked_file","pair_tuple","write_new_json","validate_and_copy_original"])ck("literal "+role+" "+name,fn(P[role].baseline.text,name)===fn(P[role].current.text,name));
 for(const name of ["need","sha","hash_file","guarded","write_json","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"])ck("literal publication "+name,fn(P.publication_helper.baseline.text,name)===fn(P.publication_helper.current.text,name));
 const pub=P.publication_helper.current.text,wrap=P.wrapper.current.text,gate=P.gate.current.text,pre=P.publication_preflight.current.text,report=P.report.current.text;
 ck("publication ordinary metadata/object caps literal",pub.includes("TEXT_LIMIT = 8 * 1024**2")&&pub.includes("OBJECT_LIMIT = 32 * 1024**2"));
 ck("wrapper strict public equality literal",fn(P.wrapper.baseline.text,"public",4)===fn(wrap,"public",4));
 for(const role of ["selected_hosted_helper","selected_adjacent_helper"])ck("wrapper actual "+role+" SHA",wrap.includes(P[role].current.pin.sha256));
 ck("wrapper actual publication SHA",wrap.includes('PUBLISHER_SHA = "'+P.publication_helper.current.pin.sha256+'"'));
 ck("gate actual publication SHA",gate.includes(P.publication_helper.current.pin.sha256));
 ck("report actual publication SHA",report.includes(P.publication_helper.current.pin.sha256));
 ck("publication27 and39",pub.includes("len(order) == 27 and len(set(order)) == 27")&&pub.includes('value["endpoint_audit_count"] == 39')&&pub.includes('for n in selections) == 39'));
 ck("preflight27 and39",pre.includes("len(order) == len(set(order)) == 27")&&pre.includes('envelope["endpoint_audit_count"] == 39'));
 ck("helper/preflight exact compact order",pub.includes(load("r27:ORDER_SHA256"))&&pre.includes(load("r27:ORDER_SHA256")));
 ck("helper/preflight exact inventory",pub.includes(load("r27:SOURCE_INVENTORY_pin").blob)&&pre.includes(load("r27:SOURCE_INVENTORY_pin").blob));
 ck("new exact original28 dispatch",wrap.includes("if root == Path(REMAINING28_OUTPUT):")&&wrap.includes("remaining28_inputs_api['validate_enveloped_caller']")&&wrap.includes("f132abd94351b8f741d33e2da6a12af803a7784f"));
 ck("old helper stays original28 binder",wrap.includes("REMAINING28_INPUTS_SHA = '"+load("r27:BASE_publication_helper_pin").sha256+"'"));
 const old=load("r28s3c2:SOURCE_RECORDS").targets,rows=load("r27:SOURCE_RECORDS").targets;
 ck("exact27/39",rows.length===27&&rows.reduce((s,r)=>s+r.endpoints.length,0)===39);
 ck("source order exact old suffix",JSON.stringify(rows.map(r=>r.module))===JSON.stringify(old.slice(1).map(r=>r.module)));
 ck("only first source selected02",rows[0].source.blob==="8f049e683452bbadd36605e4fb82fbf583068847"&&rows[0].source_peer.blob==="4549d1f0002fc5a33228a4a311e9e56a82e0b1b9");
 for(let i=0;i<27;i++){const r=rows[i],b=old[i+1];ck("audit/import/endpoints literal "+i,JSON.stringify([r.audit,r.imports,r.endpoints])===JSON.stringify([b.audit,b.imports,b.endpoints]));if(i>0)ck("later source/peer literal "+i,JSON.stringify([r.source,r.source_peer])===JSON.stringify([b.source,b.source_peer]));}
 const ctx=load("r27:SELECTED427"),sf=load("r27:STAGED_FILES"),targets=load("r27:TARGETS"),expected={...ctx.files};
 for(const n of load("r27:TARGET_ORDER")){const r=targets[n];ck("new source absent accepted "+n,!Object.hasOwn(expected,r.source)&&!Object.hasOwn(ctx.modules,n));expected[r.source]={sha256:r.source_sha256,bytes:r.source_bytes};}
 ck("exact flat staged map1034+27",Object.keys(ctx.files).length===1034&&Object.keys(expected).length===1061&&JSON.stringify(expected)===JSON.stringify(sf.files));
 ck("wrapper actual427/1034/1061 constructors",wrap.includes("len(ctx['modules']) == 427")&&wrap.includes("len(ctx['files']) == 1034")&&wrap.includes("len(expected_files) == 1061"));
 const dep=load("r27:IMPORT_CLOSURE");ck("exact236/439/11",dep.accepted_project_dependencies.length===236&&dep.edges.length===439&&dep.toolchain_roots.length===11);
 ck("Root admitted selected427",load("r27:SELECTED427_pin").blob===load("r27:ROOT_ADMISSION").admitted_selected_context.blob&&ctx.status==="ACTUAL427_SELECTED_COPY_READY_ROOT_ADMITTED");
 ck("Root admitted canonical424",load("r27:CANONICAL424_pin").blob===load("r27:ROOT_ADMISSION").admitted_canonical_registry.blob);
 const group=load("r28s3c2:COPY_GROUP");
 for(const [k,p]of Object.entries(group.records))ck("new original group record pin "+k,typeof p.path==="string"&&/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes));
 for(const [i,p]of group.evidence.entries())ck("new original group evidence pin "+i,typeof p.path==="string"&&/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes));
 ck("historical28 exact selection",group.modules.length===1&&group.original_target_order.length===28&&group.inputs_requirement.exact_original_endpoint_audits===41&&group.original_publication_exit_code===0);
 return{schema:"p196.remaining27-program-author-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),results:checks,regions:Object.values(P).reduce((s,p)=>s+p.delta.body.edits.length,0),operations:{consumer_execution:0,compiler:0,replay:0,audit:0,original:0,caller_fetch:0,ref:0}};
}