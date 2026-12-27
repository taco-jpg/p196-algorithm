function checkOlderHighInlineRootNumericDelta(I,U){
 const checks=[],id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const ok=(v,m)=>{checks.push({label:m,pass:!!v});if(!v)throw Error(m);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const auth=(w,m)=>{U.assertIdentity(id(w.body),w.record,m);ok(true,"whole "+m);};
 for(const k of ["delta","full_inverse","prior_index","prior_checks","spec","utility"])auth(I[k],k);
 for(const [k,w]of Object.entries(I.before))auth(w,"before "+k);
 for(const [k,w]of Object.entries(I.after))auth(w,"after "+k);
 const D=JSON.parse(I.delta.body),F=JSON.parse(I.full_inverse.body);
 ok(D.pairs.length===6&&D.pairs.every(p=>p.steps.length===1),"six one-span delta pairs");
 ok(Object.keys(D.pool).length===12,"twelve exact before/after bodies");
 ok(F.pairs.length===6&&F.pairs.reduce((n,p)=>n+p.steps.length,0)===17,"complete six-pair seventeen-stage history");
 ok(Object.keys(F.pool).length===23,"complete twenty-three-body pool");
 for(const [g,w]of Object.entries(D.pool)){auth(w,"delta pool");ok(w.record.computed_git_blob===g,"pool key");}
 for(const p of D.pairs){
   const before=I.before[p.role],after=I.after[p.role],s=p.steps[0];
   ok(eq(before.record,p.before_record)&&eq(after.record,p.after_record),"pair selected "+p.role);
   ok(before.body.slice(s.offset,s.offset+s.removed.length)===s.removed,"removed source "+p.role);
   ok(U.utf8Encode(before.body.slice(0,s.offset),33554432).length===s.utf8_offset,"byte offset "+p.role);
   ok(before.body.slice(0,s.offset)+s.inserted+before.body.slice(s.offset+s.removed.length)===after.body,"complete forward "+p.role);
   ok(after.body.slice(0,s.offset)+s.removed+after.body.slice(s.offset+s.inserted.length)===before.body,"complete inverse "+p.role);
   const f=F.pairs.find(x=>x.role===p.role);ok(eq(f.after_record,p.after_record)&&eq(f.steps[f.steps.length-1],s),"complete history append "+p.role);
 }
 const H=I.after.controller.body,H0=I.before.controller.body;
 const start=H.indexOf("def root_document("),end=H.indexOf("def source_preflight("),R=H.slice(start,end);
 const R0=H0.slice(H0.indexOf("def root_document("),H0.indexOf("def source_preflight("));
 const p=D.pairs.find(x=>x.role==="controller").steps[0];
 ok(p.removed==="    return original_json(raw,label),record\n","only inline parser return replaced");
 ok(p.offset>start&&p.offset<end,"one span confined to root_document");
 ok(H.slice(0,start)===H0.slice(0,H0.indexOf("def root_document(")),"all earlier parser/spec/authority functions literal");
 ok(H.slice(end)===H0.slice(H0.indexOf("def source_preflight(")),"all preflight/acquisition/archive/timing/export/main code literal");
 ok(R.slice(0,R.indexOf("    def unique("))===R0.slice(0,R0.indexOf(p.removed)),"base64 bounds/canonicalization/identity literal");
 for(const [x,m]of [
 ['len(encoded) <= 21848',"encoded bound"],['len(raw) <= 16384',"decoded bound"],
 ['base64.b64encode(raw).decode("ascii") == encoded',"canonical encoding"],
 ['record["computed_git_blob"] == pin',"whole identity"],
 ['require(key not in value,"Duplicate key in inline Root "+label)',"duplicate keys rejected"],
 ['len(token) <= 17 and re.fullmatch(r"(?:0|-?[1-9][0-9]*)",token)',"canonical integer grammar, negative zero rejected"],
 ['value = int(token)',"exact integer construction"],['abs(value) <= 9007199254740991',"exact safe integer bound"],
 ['parse_int=exact_integer,parse_float=reject_numeric,parse_constant=reject_numeric',"all numeric parser hooks bound"],
 ['raw.decode("utf-8",errors="strict")',"strict original UTF-8"],['require(type(value) is dict',"top-level object required"]])ok(R.includes(x),m);
 ok(R.indexOf('record["computed_git_blob"] == pin')<R.indexOf("    def unique("),"whole authentication precedes strict parse");
 ok(R.indexOf("len(token) <= 17")<R.indexOf("value = int(token)"),"bounded integer conversion");
 ok(R.includes('raise RuntimeError("Fractional, exponent or non-finite number in inline Root "+label)'),"noninteger forms fail closed");
 ok(!R.includes("float(")&&!R.includes("Decimal(")&&!R.includes("h.git")&&!R.includes("urllib"),"no lossy conversion or delivery fallback");
 ok(I.after.workflow.body===I.before.workflow.body.replace(I.before.controller.record.computed_git_blob,I.after.controller.record.computed_git_blob),"workflow only controller pin");
 const a=JSON.parse(I.after.inactive.body),a0=JSON.parse(I.before.inactive.body),aa={...a};
 aa.controller_git_blob=a0.controller_git_blob;aa.workflow_git_blob=a0.workflow_git_blob;ok(eq(aa,a0),"inactive only dependent pins");
 ok(a.root_document_bodies===null&&a.base_commit===null&&a.root_host_review===null&&a.fresh_carrier_clearance===null,"inactive authorities remain null");
 ok(a.controller_git_blob===I.after.controller.record.computed_git_blob&&a.workflow_git_blob===I.after.workflow.record.computed_git_blob,"inactive pins final");
 const ap=JSON.parse(I.after.approval_template.body),ap0=JSON.parse(I.before.approval_template.body),apc=JSON.parse(JSON.stringify(ap));
 apc.selected.controller=ap0.selected.controller;apc.selected.workflow=ap0.selected.workflow;ok(eq(apc,ap0),"approval only selected records");
 ok(ap.status==="SOURCE_TEMPLATE_NOT_ROOT_APPROVED","no approval manufactured");
 const c=JSON.parse(I.after.contract.body),c0=JSON.parse(I.before.contract.body),cc=JSON.parse(JSON.stringify(c));
 cc.selected=c0.selected;delete cc.activation.root_document_delivery.numeric_contract;ok(eq(cc,c0),"contract only pins and isolated numeric rule");
 const n=c.activation.root_document_delivery.numeric_contract;
 ok(n.integer_only===true&&n.safe_integer_maximum_absolute_value===9007199254740991,"explicit numeric exactness contract");
 for(const k of ["negative_zero","fractional_forms","exponent_forms","non_finite_constants","duplicate_object_keys"])ok(n[k]===false,"reject "+k);
 ok(n.historical_original_json_unchanged===true,"historical parser explicit invariant");
 const r=JSON.parse(I.after.recipe.body),r0=JSON.parse(I.before.recipe.body),rc=JSON.parse(JSON.stringify(r));
 rc.root_only_activation.approval_template=r0.root_only_activation.approval_template;rc.root_only_activation.steps[1]=r0.root_only_activation.steps[1];ok(eq(rc,r0),"recipe only approval pin and exact metadata contract");
 const S=JSON.parse(I.spec.body);
 ok(I.spec.record.computed_git_blob==="dc0db8244c75f69925eca7dbc6ccc1b0e8034561","spec unchanged");
 ok(S.source_files.length===9&&S.source_preflight_count===12,"source closure unchanged");
 ok(H.includes('read_json(workspace/safe_relative(w["activation_path"]),65536)'),"activation cap unchanged");
 const d=c.activation.root_document_delivery;
 ok(d.maximum_decoded_bytes_per_document===16384&&d.maximum_base64_characters_per_document===21848&&d.unchanged_activation_maximum_bytes===65536,"all agreed bounds unchanged");
 ok(d.metadata_http_requests===0&&d.local_git_object_database_required===false,"metadata request accounting unchanged");
 const old=JSON.parse(I.prior_checks.body);
 ok(old.check_count===282&&old.status==="PASS_SOURCE_ONLY_INLINE_ROOT_DOCUMENT_DELIVERY_PENDING_ROOT_REVIEW","closed282 retained as history");
 ok(I.prior_index.record.computed_git_blob==="ad33a1d4bc18c303290bc48774815806ba8c2949","exact prior packet");
 ok(I.current_execution===null&&I.current_approval===null&&I.current_clearance===null,"current data remains unbound");
 return {schema:"p196-older-high-inline-root-json-numeric-delta-checks-v1",
  status:"PASS_SOURCE_ONLY_STRICT_INLINE_ROOT_JSON_PENDING_INDEPENDENT_REVIEW",
  selected:Object.fromEntries(Object.entries(I.after).map(([k,w])=>[k,w.record])),spec:I.spec.record,
  delta:I.delta.record,full_inverse:I.full_inverse.record,prior_checks:I.prior_checks.record,
  invocation:{new_source_checker:1,old282_replays:0,python:0,native:0,actual:0,decoder:0,fixture:0,original_requests:0,ref_changes:0},
  checks,check_count:checks.length};
}