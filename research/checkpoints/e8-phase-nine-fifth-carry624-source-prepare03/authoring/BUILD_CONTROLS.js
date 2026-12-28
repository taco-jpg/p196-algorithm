function buildFifthSource03Controls(c,G){
 const base=c.baseline_driver,ids=c.ids,b=c.baseline_constants,inp=c.inputs;
 if(typeof c.source_schema_guard!=="string"||!c.source_schema_guard.includes("need("))throw Error("Exact reviewed current source schema guard is required");
 let s=base;const groups=[];
 function replace(label,old,now,count=1){
  if(old===now)return;
  const positions=[];let at=0;while((at=s.indexOf(old,at))>=0){positions.push(at);at+=old.length;}
  if(positions.length!==count)throw Error(label+": expected "+count+" observed "+positions.length);
  const new_positions=positions.map((v,i)=>v+i*(now.length-old.length));
  groups.push({label,old_text:old,new_text:now,count,old_offsets_utf16:positions,new_offsets_utf16:new_positions});
  s=s.split(old).join(now);
 }
 function py(v,level=0){
  if(v===null)return"None";if(v===true)return"True";if(v===false)return"False";
  if(typeof v==="number")return String(v);if(typeof v==="string")return JSON.stringify(v);
  const pad="    ".repeat(level),next=pad+"    ";
  if(Array.isArray(v))return v.length?"[\n"+v.map(x=>next+py(x,level+1)).join(",\n")+"\n"+pad+"]":"[]";
  return Object.keys(v).length?"{\n"+Object.entries(v).map(([k,x])=>next+JSON.stringify(k)+": "+py(x,level+1)).join(",\n")+"\n"+pad+"}":"{}";
 }
 const globals={BRANCH:ids.branch,WORKFLOW:ids.workflow,C11:ids.CI,STATIC_INPUTS:inp.staging.static_inputs,INPUT_CHECKPOINT:ids.CP,STAGING:inp.staging,BUNDLE_BINDINGS:inp.bundle_bindings,
   NEW_PLAN:ids.new_plan,SOURCE_PREFIX:ids.source_prefix,EVIDENCE_PREFIX:ids.evidence_prefix,LOCAL_BRANCH:ids.local_branch,COHORT_ID:ids.cohort,TARGET_BINDINGS:{[ids.module]:inp.target}};
 for(const[k,v]of Object.entries(globals)){const old=k+" = "+c.constant_spans[k].text;replace("fixed current "+k,old,k+" = "+py(v));}
 replace("fixed source03 nested checkout",JSON.stringify("e8-phase-nine-fifth-carry62402-checkout"),JSON.stringify(ids.checkout));
 replace("current exact repair source-review schemas",c.baseline_source_schema_guard,c.source_schema_guard);
 for(const g of c.extra_source_schema_replacements||[])replace(g.label,g.old_text,g.new_text,g.count||1);
 const driverText=s,driverPin=G.textPin(s);
 const outer=JSON.parse(JSON.stringify(c.baseline_outer));
 Object.assign(outer,{branch:ids.branch,workflow_path:ids.workflow,runner:{path:ids.CI+"/hosted_primitive_two_prepare.py",sha256:driverPin.sha256,bytes:driverPin.bytes},staging:inp.staging});
 const outerText=JSON.stringify(outer,null,2)+"\n",outerPin=G.textPin(outerText);
 let w=c.baseline_workflow;const wg=[];
 function wr(label,old,now){
  if(old===now)return;
  const positions=[];let at=0;while((at=w.indexOf(old,at))>=0){positions.push(at);at+=old.length;}
  if(!positions.length)throw Error("Missing workflow group "+label);
  wg.push({label,old_text:old,new_text:now,count:positions.length,old_offsets_utf16:positions,new_offsets_utf16:positions.map((v,i)=>v+i*(now.length-old.length))});
  w=w.split(old).join(now);
 }
 wr("FIRST source03 control directory",b.C11,ids.CI);
 wr("FIRST source03 branch workflow artifacts and working root","e8-phase-nine-fifth-carry624-source-prepare02","e8-phase-nine-fifth-carry624-source-prepare03");
 wr("preserved failed source evidence basename","FIFTH_FAILED_SOURCE01.lean","FIFTH_FAILED_SOURCE02.lean");
 wr("current nested checkout","e8-phase-nine-fifth-carry62402-checkout",ids.checkout);
 wr("current frozen plan and evidence folder","phase_nine_fifth_carry62402",ids.cohort);
 wr("current versioned source upload path",b.TARGET_BINDINGS[ids.module].path,ids.source_path);
 wr("source03 workflow display version","source preparation 02","source preparation 03");
 wr("current outer-plan digest",c.baseline_outer_pin.sha256,outerPin.sha256);
 return {driver_text:driverText,driver_pin:driverPin,driver_groups:groups,outer,outer_text:outerText,outer_pin:outerPin,
   workflow_text:w,workflow_pin:G.textPin(w),workflow_groups:wg};
}
