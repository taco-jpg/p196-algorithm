function checkRemaining28Programs(){
 const P=load("r28:PROGRAMS"),I=load("r28:BASE_PROGRAM_INPUT"),C=load("r29z:CALLER"),S=load("r28:SELECTED426"),T=load("r28:TARGETS"),O=load("r28:ORDER"),A=load("r28:SOURCE_RECORDS").targets,G=load("r29z:COPY_GROUP"),rows=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,ok,detail)=>rows.push({id,pass:!!ok,...(detail?{detail}:{})});
 function fn(t,n){const a=t.indexOf("\ndef "+n+"(")+1;if(a<1)throw Error(n);let b=t.indexOf("\ndef ",a+1);if(b<0)b=t.indexOf("\nif __name__",a+1);return t.slice(a,b<0?t.length:b);}
 function slice(t,a,b){const x=t.indexOf(a),y=t.indexOf(b,x);if(x<0||y<0)throw Error("Slice "+a+" / "+b);return t.slice(x,y);}
 for(const [role,p]of Object.entries(P)){
  let f=p.baseline.text,b=p.current.text;
  for(const e of p.delta.edits){if(f.slice(e.index,e.index+e.old.length)!==e.old)throw Error("Forward "+role);f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}
  for(const e of [...p.delta.edits].reverse()){if(b.slice(e.index,e.index+e.new.length)!==e.new)throw Error("Inverse "+role);b=b.slice(0,e.index)+e.old+b.slice(e.index+e.new.length);}
  ck("forward_"+role,f===p.current.text);ck("inverse_"+role,b===p.baseline.text);
 }
 for(const n of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ck("gate_literal_"+n,fn(P.gate.baseline.text,n)===fn(P.gate.current.text,n));
 for(const n of ["need","sha","hash_file","guarded","write_json","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"])ck("publication_literal_"+n,fn(P.publication_helper.baseline.text,n)===fn(P.publication_helper.current.text,n));
 for(const n of ["digest","safe"])ck("wrapper_literal_"+n,fn(P.wrapper.baseline.text,n)===fn(P.wrapper.current.text,n));
 const W=P.wrapper.current.text;
 ck("strict_public_literal",slice(P.wrapper.baseline.text,"    def public(pin):","    def put(")===slice(W,"    def public(pin):","    def put("));
 const start="    for group in c['accepted_after322_groups']:\n        label =",end="    # Preserve the exact prior384-to386 selective-helper contract";
 const hostedOld=slice(P.wrapper.baseline.text,start,end),hostedNew=slice(W,start,end);
 ck("hosted_loop_literal",hostedOld===hostedNew,{characters:hostedOld.length});
 ck("exact28_order",eq(O,C.target_order.slice(1)));ck("exact41_selectors",O.reduce((a,n)=>a+T[n].endpoints.length,0)===41);
 const ready=new Set(Object.keys(S.modules));
 for(let i=0;i<O.length;i++){
  const n=O[i],t=T[n],old=C.targets[n];
  ck("target_not_accepted_"+i,!ready.has(n));
  ck("imports_ready_"+i,t.imports.every(d=>!(d.startsWith("P196.")||d.startsWith("Query22C0HighPair"))||ready.has(d)));ready.add(n);
  ck("audit_literal_"+i,eq(t.audit,old.audit)&&eq(t.endpoints,old.endpoints));ck("imports_literal_"+i,eq(t.imports,old.imports));
  ck("index_map_"+i,A[i].index===i&&A[i].prior_remaining29_index===i+1);
  if(i)ck("later_record_literal_"+i,eq(t,old));
 }
 const files={...S.files};for(const n of O)files[T[n].source]={sha256:T[n].source_sha256,bytes:T[n].source_bytes};
 ck("exact_flat1060_map",eq(files,load("r28:STAGED_MAP"))&&Object.keys(files).length===1060);
 ck("exact426_modules",Object.keys(S.modules).length===426);ck("exact1032_files",Object.keys(S.files).length===1032);
 ck("source02_identity",T[O[0]].source_blob===load("r28:REPAIR").source.blob);
 ck("dependency239",load("r28:IMPORT_PROJECTION").accepted_project_dependency_count===239);
 ck("only_added_accepted_dependency",eq(load("r28:IMPORT_PROJECTION").old_added,[C.target_order[0]])&&!load("r28:IMPORT_PROJECTION").old_removed.length);
 for(const [name,p]of Object.entries(G.records))ck("group_record_"+name,typeof p.path==="string"&&/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes));
 G.evidence.forEach((p,i)=>ck("group_evidence_"+i,typeof p.path==="string"&&/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes)));
 for(const [name,needle]of [["dual","DUAL_HELPER_SHA = '"+P.selected_hosted_helper.current.pin.sha256+"'"],["adjacent","ADJACENT_HELPER_SHA = '"+P.selected_adjacent_helper.current.pin.sha256+"'"],["publication",'PUBLISHER_SHA = "'+P.publication_helper.current.pin.sha256+'"']])ck("wrapper_helper_"+name,W.includes(needle));
 ck("gate_helper_hash",P.gate.current.text.includes("PUBLICATION_HELPER_SHA = '"+P.publication_helper.current.pin.sha256+"'"));
 ck("report_helper_hash",P.report.current.text.includes("== '"+P.publication_helper.current.pin.sha256+"'"));
 for(const role of ["publication_helper","publication_preflight"]){ck("order_"+role,P[role].current.text.includes(load("r28:ORDER_SHA")));ck("inventory_"+role,P[role].current.text.includes(load("r28:SOURCE_INVENTORY_pin").blob));}
 const H=P.publication_helper.current.text;
 ck("binder41",H.includes('value["endpoint_audit_count"] == 41'));ck("validator41",H.includes('for n in selections) == 41'));ck("publication28",H.includes("len(order) == 28 and len(set(order)) == 28")&&H.includes('"selected_count": 28'));
 ck("historical29_helper",load("r28:HISTORICAL29_DISPATCH").helper.blob===I.programs.publication_helper.current.pin.blob);
 ck("historical29_dispatch",W.includes("if root == Path(REMAINING29_OUTPUT):")&&W.includes("return ordinary_inputs(root)")&&W.includes("assert len(remaining29_groups) == 1"));
 ck("fixed_caps",H.includes("TEXT_LIMIT = 8 * 1024 * 1024")&&H.includes("OBJECT_LIMIT = 32 * 1024 * 1024"));
 ck("old_custody_closed",load("r29z:PERMANENTLY_CLOSED")===true);
 const failed=rows.filter(r=>!r.pass);
 return{schema:"p196.remaining28-program-author-checks.v1",status:failed.length?"FAIL":"PASS_SOURCE_CONTROLS_ONLY_NATIVE_PENDING",checks:rows,summary:{total:rows.length,passed:rows.length-failed.length,failed:failed.length,regions:Object.values(P).reduce((a,p)=>a+p.delta.edits.length,0)},operations:{compiler:0,replay:0,audit:0,original:0,caller_acquisition:0,helper_body_invocation:0,guard:0,ref:0}};
}