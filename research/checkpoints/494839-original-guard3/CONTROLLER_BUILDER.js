function buildOriginalGuard3Controller(ctx,H){
  const prior=ctx.parent_controller;let current=prior;const operations=[];
  function edit(label,before,after){
    const start=current.indexOf(before);
    if(start<0||current.indexOf(before,start+1)>=0)throw Error("Unique controller edit: "+label);
    operations.push({label,start_utf16:start,before,after});
    current=current.slice(0,start)+after+current.slice(start+before.length);
  }
  function replaceAssignment(name,value){
    const m=current.match(new RegExp("^"+name+"=(.*)$","m"));
    if(!m)throw Error("Assignment "+name);
    edit(name,m[0],name+"="+JSON.stringify(value));
  }
  function oldFunction(name){
    const p=current.indexOf("def "+name+"("),q=current.indexOf("\ndef ",p+1);
    if(p<0)throw Error("Function "+name);
    return current.slice(p,q<0?current.length:q);
  }
  edit("scope title",'"""Restore seven exact fresh objects and verify eight original-guard followup sources."""',
       '"""Restore nine exact original objects and verify six measured original-guard successors."""');
  replaceAssignment("TASK","root494839-original-guard3");
  replaceAssignment("WORKFLOW_PATH",".github/workflows/research-494839-original-guard3-once.yml");
  replaceAssignment("CHECKPOINT_ROOT","research/checkpoints/494839-original-guard3");
  replaceAssignment("PLAN_STATUS","DISABLED_PENDING_ROOT_FREEZE");
  replaceAssignment("MANIFEST_PIN",ctx.manifest_pin);
  replaceAssignment("AUTHORITY_PIN",ctx.authority_pin);
  edit("new output directory",'"p196-original-guard2-"','"p196-original-guard3-"');
  edit("new input directory","p196-original-guard2-inputs-","p196-original-guard3-inputs-");
  edit("new activation filename","original-guard2-ACTIVATE.json","original-guard3-ACTIVATE.json");
  edit("current six-source input validation",oldFunction("validate_inputs"),ctx.validate_source);
  const p=current.indexOf("def main():"),e=current.indexOf('\nif __name__=="__main__":',p);
  edit("nine-object six-source main",current.slice(p,e),ctx.restore2_source+"\n"+ctx.main_source);
  let inverse=current;
  for(const op of [...operations].reverse()){
    if(inverse.slice(op.start_utf16,op.start_utf16+op.after.length)!==op.after)throw Error("Reverse "+op.label);
    inverse=inverse.slice(0,op.start_utf16)+op.before+inverse.slice(op.start_utf16+op.after.length);
  }
  if(inverse!==prior)throw Error("Whole inverse");
  return{source:current,inverse:{schema:"P196_ORIGINAL_GUARD3_COMPLETE_CONTROLLER_INVERSE_V1",
    parent:ctx.parent_pin,current:H.textPin(current),operations,full_before:prior,full_after:current,
    whole_forward_and_reverse_exact:true,source_execution_performed:false}};
}