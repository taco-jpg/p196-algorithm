function inspect(d,H,U){
 const checks=[];
 function check(name,ok,details){checks.push({name,pass:!!ok,details:details??null});if(!ok)throw Error(name);}
 const old=d.original_source,s=d.selected_source,a=d.audit,b=d.repair_builder;
 check("Original source pin",H.textPin(old).git_blob===d.repair_check.original.git_blob);
 check("Selected source pin",H.textPin(s).git_blob===d.repair_check.selected.git_blob);
 check("Audit pin and both native bindings",H.textPin(a).git_blob===d.repair_check.audit.git_blob&&H.textPin(a).sha256===d.original_result.selected.audit.sha256&&H.textPin(a).sha256===d.selected_result.selected.audit.sha256);
 const starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
 check("Exactly two imported examples",starts.length===2);
 const contracts=[];
 for(let i=0;i<d.public_names.length;i++){
  const name=d.public_names[i],os=U.signature(old,name),ns=U.signature(s,name);
  const auditType=a.slice(starts[i]+7,a.indexOf(":=",starts[i])).trim();
  check(name+": original selected public type",os.source_type===ns.source_type);
  check(name+": full public declaration preserved",U.decl(old,name)===U.decl(s,name));
  check(name+": exact imported audit type",auditType===ns.source_type);
  check(name+": full arity",ns.names.length===d.expected_arities[i]);
  const end=i+1<starts.length?starts[i+1]:a.indexOf("#print",starts[i]);
  const proof=a.slice(a.indexOf(":=",starts[i])+2,end).trim();
  check(name+": direct full application",proof===name+" "+ns.names.join(" "));
  contracts.push({name,arity:ns.names.length,binders:ns.names,type_pin:H.textPin(ns.source_type)});
 }
 check("Only direct imported proof terms",!/\b(?:omega|decide|native_decide|simp|simpa|by)\b/.test(a));
 check("Exactly two axiom queries",(a.match(/^#print axioms /gm)||[]).length===2);
 check("No evaluation/reduction commands",!/^#(?:eval|reduce|synth|check)\b/m.test(a));
 const hm=b.match(/helpers="""([\s\S]*?)"""/);
 check("Literal repair helper block exists",!!hm);
 const helpers=hm[1],v={};
 for(const n of ["old1","new1","old2","new2","new3","old4","new4"]){
  const m=b.match(new RegExp("^"+n+'=("(?:[^"\\\\]|\\\\.)*")$',"m"));
  check("Literal repair field "+n,!!m);v[n]=JSON.parse(m[1]);
 }
 const count=(x,y)=>x.split(y).length-1;
 check("Exactly four inserted private helpers",(helpers.match(/^private theorem /gm)||[]).length===4);
 check("Unique inserted helper block",count(s,helpers)===1&&count(old,helpers)===0);
 let forward=old.replace("private theorem growing_third_profile",helpers+"private theorem growing_third_profile");
 forward=forward.replace(v.old1,v.new1).replace(v.old2,v.new2).replace(v.old2,v.new3).replace(v.old4,v.new4);
 check("Exact forward four-site repair",forward===s);
 const inverse=s.replace(helpers,"").replace(v.new1,v.old1).replace(v.new2,v.old2).replace(v.new3,v.old2).replace(v.new4,v.old4);
 check("Exact inverse restores original source",inverse===old);
 const r0=d.original_result,r1=d.selected_result;
 check("Original failure retained",r0.status==="FAILED_COMPILE"&&r0.stages.length===1&&r0.stages[0].status==="FAIL");
 check("Selected compile and default checker pass",r1.stages[0].status==="PASS"&&r1.stages[1].status==="PASS"&&r1.stages[1].same_object_unchanged===true);
 check("Selected audit timeout retained",r1.status==="FAILED_CUMULATIVE_LIMIT"&&r1.stages[2].timed_out===true&&r1.stages[2].status==="FAIL");
 check("Selected audit logs empty",r1.stages[2].stdout.bytes===0&&r1.stages[2].stderr.bytes===0);
 check("Same checked object identity",r1.stages[1].same_object_before.olean.sha256===r1.outputs.olean.sha256&&r1.stages[1].same_object_after.olean.sha256===r1.outputs.olean.sha256);
 const family=r0.active_seconds+r1.active_seconds;
 check("All historical charges retained",family===300.03638339300235);
 return {
  schema:"p196-387-MHigh-static-audit-report-v1",
  status:"STATIC_TYPES_MATCH_NATIVE_AUDIT_INCOMPLETE",
  passed_checks:checks.length,failed_checks:0,checks,contracts,
  exact_inverse:{original:H.textPin(old),selected:H.textPin(s),audit:H.textPin(a),remove_block:helpers,replace_in_order:[{from:v.new1,to:v.old1},{from:v.new2,to:v.old2},{from:v.new3,to:v.old2},{from:v.new4,to:v.old4}],roundtrip_exact:true},
  findings:[
   "Both public types and complete public declaration bodies are literal between original and selected sources.",
   "The full5 and full12 audit types and all direct application operands match the selected exports exactly.",
   "The audit contains no arithmetic tactic, finite computation, table evaluation, or proof reconstruction.",
   "Selected compilation and default same-object checking passed; imported audit timed out at its remaining cumulative allowance.",
   "The empty stdout/stderr provide no flushed declaration boundary, so no specific elaboration or axiom-query bottleneck is established.",
   "The selected source compile log's standard axioms do not substitute for the incomplete imported full audit.",
   "An unchanged audit-only continuation on the same checked object is the prepared scope; allocation and execution remain absent.",
   "The offline environment interrupted object-byte capture; local output identities must not be presented as remotely recovered binary bodies."
  ],
  native_status:"COMPILE_KERNEL_PASS_AUDIT_TIMEOUT_NOT_THREEPASS",
  original_active_seconds:r0.active_seconds,selected_active_seconds:r1.active_seconds,
  family_active_seconds:family,family_cleanup_seconds:r0.cleanup_seconds+r1.cleanup_seconds,
  native_calls_this_inspection:0,source_audit_changes:0,repair_builder_executions:0,
  reader_failures:d.reader_history
 };
}