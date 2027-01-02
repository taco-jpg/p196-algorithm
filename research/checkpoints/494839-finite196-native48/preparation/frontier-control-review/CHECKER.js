function reviewNative48RetainedControls(I,H) {
 const D=I.documents, C=[], findings=[], eq=(a,b)=>H.equal(a,b);
 const add=(name,ok)=>{C.push({name,ok:!!ok});if(!ok)findings.push(name);};
 for(const [name,w] of Object.entries(D))add("whole immutable "+name,eq(H.textPin(w.raw),w.pin));
 const F=JSON.parse(D.history_inverse.raw),old=D.prior_controller.raw,cur=D.controller.raw;
 let x=old.slice(F.before_span.offset,F.before_span.end);
 add("whole retained historical span identity",eq(H.textPin(x),F.before_span.pin));
 for(const [i,r] of F.inverse_regions.entries()){add("forward history region "+i,x.slice(r.offset,r.offset+r.before.length)===r.before);x=x.slice(0,r.offset)+r.after+x.slice(r.offset+r.before.length);}
 add("complete frozen history forward",x===F.prepared_utf8);add("complete frozen history pin",eq(H.textPin(x),F.prepared_pin));
 let y=F.prepared_utf8;
 for(let i=F.inverse_regions.length-1;i>=0;i--){const r=F.inverse_regions[i];add("reverse history region "+i,y.slice(r.offset,r.offset+r.after.length)===r.after);y=y.slice(0,r.offset)+r.before+y.slice(r.offset+r.after.length);}
 add("complete historical span inverse",y===old.slice(F.before_span.offset,F.before_span.end));
 add("preload exact once",cur.split(F.preload_utf8).length===2);add("prepared history exact once",cur.split(F.prepared_utf8).length===2);
 const R=JSON.parse(D.routing_current.raw),O=JSON.parse(D.routing_initial.raw);
 for(const k of ["workflow","publisher"]){const a=O[k],b=R.rows.find(z=>z.name===k),p=D["prior_"+k],n=D[k];
  add(k+" current metadata retains complete derivative",eq(a.before,b.before)&&eq(a.after,b.after)&&a.full_before_utf8===b.full_before_utf8&&a.full_after_utf8===b.full_after_utf8);
  add(k+" full immutable predecessor",a.full_before_utf8===p.raw&&eq(H.textPin(a.full_before_utf8),a.before));
  add(k+" full immutable successor",a.full_after_utf8===n.raw&&eq(H.textPin(a.full_after_utf8),a.after));
 }
 const route=s=>s.replace(/Native47(?![0-9])/g,"Native48").replace(/native47(?![0-9])/g,"native48").replace(/NATIVE47(?![0-9])/g,"NATIVE48");
 const unroute=s=>s.replace(/Native48(?![0-9])/g,"Native47").replace(/native48(?![0-9])/g,"native47").replace(/NATIVE48(?![0-9])/g,"NATIVE47");
 add("workflow complete authorized forward route",route(D.prior_workflow.raw).replace("Copy229 exact existing objects","Copy233 exact existing objects").replace(JSON.stringify(D.prior_controller.pin),JSON.stringify(D.controller.pin))===D.workflow.raw);
 add("workflow complete authorized reverse route",unroute(D.workflow.raw.replace("Copy233 exact existing objects","Copy229 exact existing objects").replace(JSON.stringify(D.controller.pin),JSON.stringify(D.prior_controller.pin)))===D.prior_workflow.raw);
 add("publisher complete namespace forward",route(D.prior_publisher.raw)===D.publisher.raw);
 add("publisher complete namespace inverse",unroute(D.publisher.raw)===D.prior_publisher.raw);
 const fn=(s,n)=>{const a=new RegExp("^def "+n+"\\(","m").exec(s).index,b=s.indexOf("\ndef ",a+5);return s.slice(a,b<0?undefined:b);};
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])add("whole literal generic function "+n,fn(old,n)===fn(cur,n));
 return {schema:"P196_NATIVE48_DISTINCT_RETAINED_CONTROL_CHECKS_V1",subject:{controller:D.controller.pin,workflow:D.workflow.pin,publisher:D.publisher.pin},comparisons:C.length,checks:C,findings,execution:{controller:0,Python_predicates:0,native:0,source:0,type:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
