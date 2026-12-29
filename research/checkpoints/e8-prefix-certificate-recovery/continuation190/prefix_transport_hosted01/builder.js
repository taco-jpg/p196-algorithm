(function buildPrefixTransportControls(I,U){
 const C=x=>JSON.stringify(U.canon(x)),checks=[];
 const Q=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const P=(text,p)=>{const q=U.textPin(text);return q.git_blob===(p.git_blob||p.git_blob_sha)&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 for(const [k,a] of Object.entries(I.inputs))Q("input identity "+k,P(a.text,a.pin));
 const B=JSON.parse(I.inputs.plan.text),S=JSON.parse(I.inputs.sources.text),R=JSON.parse(I.inputs.restore.text);
 Q("exact minimal accepted counts",R.module_count===99&&R.file_count===198&&R.total_bytes===47155999&&R.files.length===198);
 Q("no raw or packed transport",R.files.every(x=>!x.raw_parts&&!x.packed_transport));
 const accepted=new Set(R.files.map(x=>x.module)),available=new Set(accepted),rows=[],edges=[];
 Q("complete unique accepted pairs",accepted.size===99&&new Set(R.files.map(x=>x.module+"|"+x.kind)).size===198);
 const E=[
  ["P196.NeutralNineCap.EightBulkPrefixWindow","844082527968b23c681ce52f64f3e96ef26496b2",5],
  ["P196.NeutralNineCap.EightBulkActualWindowPrefix","67af7bebe5e506a77072d5bcb3ee39541a48d87f",2],
  ["P196.NeutralNineCap.EightBulkActualWindowClosure","032a8a26c5eaa9c56760b0bbb6b38e7788465916",2]
 ];
 Q("three frozen sources",S.sources.length===3);
 for(let i=0;i<3;i++){
  const s=S.sources[i],p=U.textPin(s.source),e=E[i];
  Q("module order "+i,s.module===e[0]);Q("source identity "+i,p.git_blob===e[1]&&P(s.source,s.pin));
  Q("new module "+i,!available.has(s.module));
  Q("canonical module path "+i,s.relative===s.module.replaceAll(".","/")+".lean");
  Q("no proof placeholders "+i,!/\b(?:sorry|admit)\b|^(?:axiom|opaque)\s/m.test(s.source));
  const names=[...s.source.matchAll(/^theorem ([A-Za-z0-9_]+)[\s\S]*?(?= := by)/gm)].map(x=>s.module.slice(5)+"."+x[1]);
  Q("exact public endpoint list "+i,names.length===e[2]&&C(names)===C(s.endpoints));
  const imports=[...s.source.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  for(const dep of imports){Q("closed import "+s.module+" -> "+dep,available.has(dep));edges.push({from:s.module,to:dep,kind:accepted.has(dep)?"accepted":"earlier_new"});}
  Q("import arity "+i,imports.length===(i===2?2:1));
  rows.push({module:s.module,short:s.module.split(".").at(-1),relative:s.relative,source_pin:p,endpoints:s.endpoints});
  available.add(s.module);
 }
 Q("nine unique endpoints",new Set(rows.flatMap(x=>x.endpoints)).size===9);
 Q("source-only preflight counts",I.preflight.source_count===3&&I.preflight.endpoint_count===9&&I.preflight.source_bytes===rows.reduce((n,x)=>n+x.source_pin.bytes,0));
 Q("no native or finite credit",I.preflight.new_theorem_credit===0&&I.preflight.new_finite_index_credit===0&&I.preflight.old_compile===0&&I.preflight.old_replay===0);
 Q("four import edges",edges.length===4&&edges.filter(x=>x.kind==="accepted").length===2);
 const plan=JSON.parse(JSON.stringify(B)),rp=I.inputs.restore.pin;
 Object.assign(plan,{source_checkpoint:"c27638344d8b0e8db13a4a51094b1d0e7549da74",
  restore_plan:{git_blob_sha:rp.git_blob,bytes:rp.bytes,sha256:rp.sha256},
  restored_modules:99,restored_files:198,restored_bytes:47155999,
  groups:{prefixtransport01:rows},activation_preflight:I.preflight});
 const allowed=["source_checkpoint","restore_plan","restored_modules","restored_files","restored_bytes","groups","activation_preflight"];
 const changed=Object.keys(B).filter(k=>C(B[k])!==C(plan[k]));
 Q("exact seven field delta",C([...changed].sort())===C([...allowed].sort()));
 for(const k of Object.keys(B).filter(k=>!allowed.includes(k)))Q("unchanged plan field "+k,C(B[k])===C(plan[k]));
 const pi=JSON.parse(JSON.stringify(plan));for(const k of changed)pi[k]=B[k];
 Q("whole plan field inverse",C(pi)===C(B));
 const planText=JSON.stringify(plan,null,2)+"\n",planPin=U.textPin(planText);
 const oldBoot=I.inputs.bootstrap.text,m=oldBoot.match(/^CONTROL_PINS_JSON=r'''(.*)'''$/m);
 Q("one bootstrap pin literal",!!m&&oldBoot.split(m[1]).length===2);
 const pins=JSON.parse(m[1]),priorPins=JSON.parse(m[1]);
 Q("baseline control bindings",pins["plan.json"].git_blob_sha===I.inputs.plan.pin.git_blob&&pins["controller.py"].git_blob_sha===B.controller.git_blob_sha&&pins["gate.py"].git_blob_sha===B.gate.git_blob_sha);
 pins["plan.json"]={git_blob_sha:planPin.git_blob,bytes:planPin.bytes,sha256:planPin.sha256};
 const literal=JSON.stringify(pins),bootstrapText=oldBoot.replace(m[1],literal);
 Q("whole bootstrap inverse",bootstrapText.replace(literal,m[1])===oldBoot);
 Q("unchanged controller and gate pins",C(pins["controller.py"])===C(priorPins["controller.py"])&&C(pins["gate.py"])===C(priorPins["gate.py"]));
 const indent=s=>{Q("bootstrap terminal LF",s.endsWith("\n"));return s.slice(0,-1).split("\n").map(l=>"          "+l).join("\n");};
 const edits=[
  {name:"concurrency",before:"  group: e8-root190-d4-repair123072-exclusive",after:"  group: e8-root190-prefixtransport01-exclusive"},
  {name:"cohort",before:"        cohort: [repair123072]",after:"        cohort: [prefixtransport01]"},
  {name:"plan digest",before:"      P196_PLAN_SHA256: '"+I.inputs.plan.pin.sha256+"'",after:"      P196_PLAN_SHA256: '"+planPin.sha256+"'"},
  {name:"embedded bootstrap",before:indent(oldBoot),after:indent(bootstrapText)}
 ];
 let workflowText=I.inputs.workflow.text;
 for(const e of edits){Q("unique workflow edit "+e.name,workflowText.split(e.before).length===2);workflowText=workflowText.replace(e.before,e.after);}
 let wi=workflowText;for(const e of [...edits].reverse()){Q("unique workflow inverse "+e.name,wi.split(e.after).length===2);wi=wi.replace(e.after,e.before);}
 Q("whole workflow inverse",wi===I.inputs.workflow.text);
 Q("embedded exact bootstrap",workflowText.includes(indent(bootstrapText)));
 Q("one independent noncancelling job",workflowText.includes("cancel-in-progress: false")&&workflowText.includes("max-parallel: 1")&&Object.keys(plan.groups).length===1);
 Q("unchanged runtime and proof caps",C(plan.runtime)===C(B.runtime)&&C(plan.limits)===C(B.limits)&&C(plan.allowed_axioms)===C(B.allowed_axioms));
 Q("unchanged infrastructure limits",[65,75,90,5,3,245].every(n=>workflowText.includes("timeout-minutes: "+n)));
 Q("small control byte cap",planPin.bytes<524288);
 Q("explicit execution-ownership condition",I.preflight.execution_ownership.owner==="Root"&&I.preflight.execution_ownership.existing_request_comment===8195255228);
 return {plan,planText,planPin,bootstrapText,bootstrapPin:U.textPin(bootstrapText),workflowText,workflowPin:U.textPin(workflowText),
  checks,imports:edges,targets:rows,
  plan_inverse:{changed_fields:changed,changes:changed.map(k=>({field:k,before:B[k],after:plan[k]})),whole_inverse:true},
  bootstrap_inverse:{before:m[1],after:literal,whole_inverse:true},
  workflow_inverse:{edits,whole_inverse:true},native_invocations:0,ref_mutations:0,source_changes:0};
})
