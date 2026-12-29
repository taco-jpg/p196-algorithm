"use strict";
function check(input) {
  const checks=[];
  function ok(name,condition,evidence){checks.push({name,pass:!!condition,evidence});if(!condition)throw Object.assign(new Error(name),{checks});}
  const json=n=>JSON.parse(input.bodies[n].body);
  const I=json("Input"),P=json("Plan"),R=json("Result"),S=json("CorrectSupplierResult"),O=json("OtherSupplierResult");
  const target="P196.Direct196Nongrowth.LFourFourEightNineEighteenObstruction";
  const proper="P196.Direct196Nongrowth.LEightPrefixesGrowingMParents";
  const other="P196.Direct196Nongrowth.LFourFourEightNineEighteenGrowing";
  const key="direct-threepass:"+input.bodies.CorrectSupplierResult.git_blob;
  const oldKey="direct-threepass:"+input.bodies.OtherSupplierResult.git_blob;
  const identity=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const same=(a,b)=>JSON.stringify(identity(a))===JSON.stringify(identity(b));
  const utf8=s=>{let n=0;for(const c of s){const x=c.codePointAt(0);n+=x<=127?1:x<=2047?2:x<=65535?3:4;}return n;};
  ok("target module agrees in all three frozen records",[I,P,R].every(x=>x.module===target),target);
  ok("input records the precise wrong primary module",I.dependency.module===other,I.dependency.module);
  ok("all three primary acceptance slots retain the reported wrong key",I.dependency.acceptedKey===oldKey&&P.accepted_dependency.accepted_key===oldKey&&R.accepted_dependency.accepted_key===oldKey,oldKey);
  ok("correct supplier result identifies LEight module",S.module===proper,S.module);
  ok("other supplier result independently identifies LFour module",O.module===other,O.module);
  ok("primary source bytes identify the correct supplier",same(P.accepted_dependency.source,S.selected.source)&&same(R.accepted_dependency.source,S.selected.source),identity(S.selected.source));
  ok("primary object bytes identify the correct supplier",same(P.accepted_dependency.object,S.outputs.olean)&&same(R.accepted_dependency.object,S.outputs.olean),identity(S.outputs.olean));
  ok("input source digest agrees with correct supplier",I.dependency.sourceSHA256===S.selected.source.sha256,I.dependency.sourceSHA256);
  ok("input object digest agrees with correct supplier",I.dependency.objectSHA256===S.outputs.olean.sha256,I.dependency.objectSHA256);
  ok("input primary source and object paths name LEight",I.dependency.source.endsWith("/LEightPrefixesGrowingMParents.lean")&&I.dependency.object.endsWith("/LEightPrefixesGrowingMParents.olean"),{source:I.dependency.source,object:I.dependency.object});
  const closures=[["Input",I.closure.rows],["Plan",P.accepted_closure],["Result",R.accepted_closure_after]];
  for(const [name,rows]of closures){
    const a=rows.filter(x=>x.module===proper),b=rows.filter(x=>x.module===other);
    ok(name+" closure retains both modules exactly once",a.length===1&&b.length===1,{proper:a.length,other:b.length});
    ok(name+" LEight row matches result467798",same(a[0].source,S.selected.source)&&same(a[0].object,S.outputs.olean),identity(a[0].object));
    ok(name+" LFour row legitimately matches result23fb",same(b[0].source,O.selected.source)&&same(b[0].object,O.outputs.olean),identity(b[0].object));
  }
  ok("the two providers have different source and object identities",S.selected.source.git_blob!==O.selected.source.git_blob&&S.outputs.olean.git_blob!==O.outputs.olean.git_blob,{proper:[S.selected.source.git_blob,S.outputs.olean.git_blob],other:[O.selected.source.git_blob,O.outputs.olean.git_blob]});
  ok("target source imports both exact modules",input.bodies.TargetSource.body.startsWith("import "+other+"\nimport "+proper+"\n"),"literal first two imports");
  ok("target source calls both preserved supplier APIs",input.bodies.TargetSource.body.includes(other+".no_nongrowing_l_448918")&&input.bodies.TargetSource.body.includes(proper+".growing_l_4489_fifth_le_eleven")&&input.bodies.TargetSource.body.includes(other+".l_448918_forces_growing_predecessor"),"three named calls");
  for(const [label,x]of [["Target",R],["CorrectSupplier",S],["OtherSupplier",O]]){
    ok(label+" source full bytes and blob pin retained",utf8(input.bodies[label+"Source"].body)===x.selected.source.bytes&&input.bodies[label+"Source"].git_blob===x.selected.source.git_blob,identity(x.selected.source));
    ok(label+" audit full bytes and blob pin retained",utf8(input.bodies[label+"Audit"].body)===x.selected.audit.bytes&&input.bodies[label+"Audit"].git_blob===x.selected.audit.git_blob,identity(x.selected.audit));
    ok(label+" historical three-stage pass remains unchanged",x.status==="THREEPASS_EXACT_SELECTED_TARGET"&&x.stages.length===3&&x.stages.every(s=>s.status==="PASS"&&s.exit_code===0&&!s.timed_out),x.stages.map(s=>({name:s.name,active_seconds:s.active_seconds})));
    ok(label+" historical same object checks and full audit retained",x.stages[1].same_object_unchanged===true&&x.stages[2].same_object_unchanged===true&&x.stages[2].all_axiom_queries_present===true&&x.stages[2].sorryAx_present===false,identity(x.outputs.olean));
    ok(label+" original unchanged-source/dependency result retained",x.selected_and_dependency_unchanged===true&&same(x.selected_source_after,x.selected.source)&&same(x.selected_audit_after,x.selected.audit),x.selected_and_dependency_unchanged);
  }
  ok("target source and audit agree between input plan and result",same(I.sourcePin,P.selected.source)&&same(P.selected.source,R.selected.source)&&same(I.auditPin,P.selected.audit)&&same(P.selected.audit,R.selected.audit),{source:R.selected.source.git_blob,audit:R.selected.audit.git_blob});
  const documents={Input:I,Plan:P,Result:R};
  const views=JSON.parse(JSON.stringify(documents));
  const original=JSON.stringify(documents);
  function parentAt(doc,pointer){const path=pointer.slice(1).split("/");let p=doc;for(const k of path.slice(0,-1))p=p[k];return [p,path[path.length-1]];}
  for(const op of input.overlay){const[p,k]=parentAt(views[op.document],op.pointer);ok("overlay before "+op.document+op.pointer,p[k]===op.before,op.before);p[k]=op.after;}
  ok("overlay has exactly four metadata paths",input.overlay.length===4&&new Set(input.overlay.map(x=>x.document+x.pointer)).size===4,input.overlay.map(x=>x.document+x.pointer));
  ok("corrected virtual primary slots bind exact467798",views.Input.dependency.module===proper&&views.Input.dependency.acceptedKey===key&&views.Plan.accepted_dependency.accepted_key===key&&views.Result.accepted_dependency.accepted_key===key,key);
  ok("virtual overlay leaves all physical closure records unchanged",JSON.stringify(views.Input.closure)===JSON.stringify(I.closure)&&JSON.stringify(views.Plan.accepted_closure)===JSON.stringify(P.accepted_closure)&&JSON.stringify(views.Result.accepted_closure_after)===JSON.stringify(R.accepted_closure_after),"all original four-node closure rows");
  for(const op of [...input.overlay].reverse()){const[p,k]=parentAt(views[op.document],op.pointer);if(p[k]!==op.after)throw Error("inverse mismatch");p[k]=op.before;}
  ok("inverse view reproduces original parsed metadata",JSON.stringify(views)===original,"no frozen-body replacement");
  ok("frozen input objects were not mutated",JSON.stringify(documents)===original,"original parsed values retained");
  ok("original native charges preserved individually",R.active_seconds===6.599706385008176&&S.active_seconds===13.560188046991243&&O.active_seconds===5.3403206809889525,{target:R.active_seconds,LEight:S.active_seconds,LFour:O.active_seconds});
  ok("no new native or mathematical edits in this task",input.original_native_executions_replayed===0&&input.new_native_calls===0&&input.mathematical_source_edits===0,0);
  return {schema:"direct386-L448918-crosswalk-check-v1",status:"PASS_ADDITIVE_METADATA_CROSSWALK",checks_passed:checks.length,checks,conclusion:"Correct four metadata paths only. Both supplier identities, original native observations, costs, source and audit bytes remain unchanged.",native_calls:0,proof_replays:0};
}
if(typeof module!=="undefined")module.exports={check};
