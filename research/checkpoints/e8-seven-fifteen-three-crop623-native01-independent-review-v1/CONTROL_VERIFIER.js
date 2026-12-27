(I,G)=>{
 const checks=[];const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const check=(id,ok,detail)=>{checks.push({check:id,result:ok?"PASS":"FAIL",detail});if(!ok)throw Object.assign(Error(id),{checks});};
 const pin=t=>G.textPin(t),samePin=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const B=sha=>{if(typeof I.bodies[sha]!=="string")throw Error("missing ordinary text "+sha);return I.bodies[sha];};
 const p=I.packet, inv=I.inverse,api=I.api,outer=I.outer,old=I.baseline_outer;
 const bound=(name,t,b)=>check(name,samePin(pin(t),b),{expected:b,observed:pin(t)});
 for(const row of I.manifest.primary_payloads)bound("full ordinary author payload: "+row.path,B(row.pin.git_blob),row.pin);
 check("complete primary path count",I.manifest.primary_payloads.length===69&&I.manifest.primary_path_count===69,69);
 const distinct=[...new Map(I.manifest.primary_payloads.map(r=>[r.pin.git_blob,r])).values()];
 check("complete distinct payloads and bytes",distinct.length===68&&distinct.reduce((a,r)=>a+r.pin.bytes,0)===13070252,{count:distinct.length,bytes:distinct.reduce((a,r)=>a+r.pin.bytes,0)});
 const occurrences=(t,x)=>{const a=[];let start=0,at;while((at=t.indexOf(x,start))>=0){a.push(at);start=at+x.length;}return a;};
 const derivatives=[];
 for(const [kind,baseline,current] of [["wrapper",I.baseline_wrapper,I.wrapper],["workflow",I.baseline_workflow,I.workflow]]){
  const unit=inv[kind];bound(kind+" original pin",baseline,unit.original_pin);bound(kind+" current pin",current,unit.current_pin);
  let t=baseline;const states=[];
  for(const g of unit.groups){
   check(kind+" "+g.id+" exact forward offsets",eq(occurrences(t,g.before),g.offsets_utf16_in_current_before_group),{occurrences:g.occurrences,offsets:g.offsets_utf16_in_current_before_group});
   check(kind+" "+g.id+" forward count",occurrences(t,g.before).length===g.occurrences,g.occurrences);
   bound(kind+" "+g.id+" before whole",t,g.before_whole);
   const previous=t;t=t.split(g.before).join(g.after);bound(kind+" "+g.id+" after whole",t,g.after_whole);
   check(kind+" "+g.id+" exact individual inverse",t.split(g.after).join(g.before)===previous,{before:g.before,after:g.after});
   states.push({id:g.id,before:pin(previous),after:pin(t),occurrences:g.occurrences});
  }
  check(kind+" full forward reconstruction",t===current,pin(t));
  for(const g of [...unit.groups].reverse())t=t.split(g.after).join(g.before);
  check(kind+" full reverse reconstruction",t===baseline,pin(t));derivatives.push({kind,states});
 }
 check("wrapper exactly four literal groups",inv.wrapper.groups.length===4,inv.wrapper.groups.map(g=>g.id));
 check("workflow exactly nine groups and forty-four occurrences",inv.workflow.groups.length===9&&inv.workflow.groups.reduce((a,g)=>a+g.occurrences,0)===44,inv.workflow.groups.map(g=>({id:g.id,occurrences:g.occurrences})));
 const j=JSON.parse(JSON.stringify(old));
 for(const g of inv.outer_json.groups){check("outer root "+g.root+" old exact",eq(j[g.root],g.before),{root:g.root});j[g.root]=g.after;}
 check("outer eight-root complete forward",inv.outer_json.groups.length===8&&eq(j,outer),inv.outer_json.groups.map(g=>g.root));
 check("outer forward serialized bytes exact",JSON.stringify(j,null,2)+"\n"===I.outer_text,pin(I.outer_text));
 for(const g of [...inv.outer_json.groups].reverse()){check("outer root "+g.root+" current exact",eq(j[g.root],g.after),{root:g.root});j[g.root]=g.before;}
 check("outer complete inverse bytes exact",JSON.stringify(j,null,2)+"\n"===I.baseline_outer_text,pin(I.baseline_outer_text));
 const unchangedRoots=Object.keys(old).filter(k=>!inv.outer_json.groups.some(g=>g.root===k));
 for(const k of unchangedRoots)check("unchanged outer root "+k,eq(old[k],outer[k]),{root:k});
 function spans(t){const hits=[...t.matchAll(/^def (\w+)\([^\n]*/gm)];return hits.map((h,i)=>({name:h[1],start_utf16:h.index,end_utf16:hits[i+1]?.index??t.length,text:t.slice(h.index,hits[i+1]?.index??t.length)}));}
 const functions=[];let total=0,unchanged=0;
 for(const file of ["wrapper","packer","assembler","restore","diagnostic"]){
  const before=file==="wrapper"?I.baseline_wrapper:I[file],after=I[file],a=spans(before),b=spans(after),claimed=api.function_api.complete_baseline_and_current_spans.filter(x=>x.file===file);
  check(file+" complete function count and order",eq(a.map(x=>x.name),b.map(x=>x.name))&&eq(b.map(x=>x.name),claimed.map(x=>x.name)),b.map(x=>x.name));
  for(let n=0;n<b.length;n++){
   const x=claimed[n];total++;const same=a[n].text===b[n].text;if(same)unchanged++;
   for(const side of ["baseline","current"]){const actual=side==="baseline"?a[n]:b[n],r=x[side];check(file+"."+x.name+" "+side+" full span",actual.text===r.text&&actual.start_utf16===r.start_utf16&&actual.end_utf16===r.end_utf16,{start:actual.start_utf16,end:actual.end_utf16});bound(file+"."+x.name+" "+side+" span digest",actual.text,r.pin);}
   check(file+"."+x.name+" unchanged classification",same===x.unchanged&&(!same?file==="wrapper"&&x.name==="common":true),{unchanged:same});
   check(file+"."+x.name+" signature unchanged",a[n].text.split("\n")[0]===b[n].text.split("\n")[0],a[n].text.split("\n")[0]);
   if(!same){
    const schema=inv.wrapper.groups.find(g=>g.id==="schema"),count=inv.wrapper.groups.find(g=>g.id==="target_count");
    check("wrapper.common exact two-literal body derivation",a[n].text.replace(schema.before,schema.after).replace(count.before,count.after)===b[n].text,{schema,count});
   }
   functions.push({file,name:x.name,baseline:pin(a[n].text),current:pin(b[n].text),unchanged:same});
  }
 }
 check("all sixty-five functions reviewed, sixty-four unchanged",total===65&&unchanged===64,{total,unchanged});
 for(const [name,row] of Object.entries(inv.helper_whole_identity)){bound("whole unchanged helper "+name,B(row.current.git_blob),row.current);check("whole helper exact baseline "+name,samePin(row.baseline,row.current)&&row.byte_exact===true,row.current);}
 check("exact eleven helper identities",Object.keys(inv.helper_whole_identity).length===11,Object.keys(inv.helper_whole_identity));
 bound("actual source plan unchanged",I.source_plan_text,inv.source_plan.current);check("source plan actual admission distinct from executed native baseline",samePin(inv.source_plan.baseline,inv.source_plan.current)&&samePin(inv.source_plan.admission,p.actual_source_admission),{source_plan:inv.source_plan.current,admission:inv.source_plan.admission});
 const order=["P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion","P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"];
 check("exact target order across wrapper/outer/plan/admission",eq(JSON.parse(I.wrapper.match(/TARGET_ORDER = (\[[\s\S]*?\n\])/)[1]),order)&&eq(outer.proof.target_order,order)&&eq(I.source_plan.target_order,order)&&eq(I.admission.target_order,order),order);
 check("scope exactly three sources and five endpoints",outer.proof.target_count===3&&outer.proof.endpoint_count===5&&eq(outer.proof.endpoint_counts,[1,2,2])&&I.freeze.target_count===3&&I.freeze.printed_endpoints===5,{count:3,endpoints:[1,2,2]});
 check("full resource limits identical to executed baseline",eq(outer.limits,old.limits)&&eq(I.source_plan.limits,old.limits.original_proof_stage_limits),outer.limits);
 check("exact accepted Crop623 input unchanged",eq(outer.accepted_input,old.accepted_input)&&eq(outer.accepted_input,I.freeze.actual_input)&&outer.accepted_input.pairs===623,outer.accepted_input);
 check("exact original runtime artifact unchanged",eq(outer.runtime_artifact,old.runtime_artifact)&&outer.runtime_artifact.id===17787232837,outer.runtime_artifact);
 check("strict controller, utility, validator, compiler and checker unchanged",["controller_sha256","utility_sha256","intake_sha256","compiler_sha256","checker_sha256","checker_source_commit","base_commit"].every(k=>outer.proof[k]===old.proof[k]),Object.fromEntries(["controller_sha256","utility_sha256","intake_sha256","compiler_sha256","checker_sha256","checker_source_commit","base_commit"].map(k=>[k,outer.proof[k]])));
 check("bundle and frozen-source exact admitted identities",outer.proof.source_commit===I.admission.actual.source_commit&&outer.proof.source_tree===I.admission.actual.source_tree&&outer.proof.source_bundle.sha256===I.admission.actual.bundle.sha256&&outer.proof.source_bundle.bytes===I.admission.actual.bundle.bytes&&outer.proof.plan_sha256===I.admission.actual.frozen_plan.sha256&&outer.proof.plan_bytes===I.admission.actual.frozen_plan.bytes,{source:outer.proof.source_commit,tree:outer.proof.source_tree,bundle:I.admission.actual.bundle.git_blob,plan:I.admission.actual.frozen_plan.git_blob});
 check("first native source stays uncompiled",I.freeze.all_new_targets_uncompiled===true&&outer.scope.new_gate_invoked===false&&outer.scope.new_mathematical_acceptance===false&&I.admission.new_accepted_modules===0,{current_native_result:api.current_runtime_result});
 check("exact runtime descriptor contract correctly described",api.call_contracts.pinned.exact_key_set_is_a_function_invariant===false&&api.call_contracts.pinned.required_keys.join(",")==="path,sha256,bytes",{body:api.call_contracts.pinned.complete_body.pin});
 return {schema:"p196.seven-fifteen-three-native01-independent-exact-control-checks.v1",status:"PASS",checks,check_count:checks.length,failures:[],exact_derivations:derivatives,function_inventory:functions,unchanged_outer_roots:unchangedRoots};
}