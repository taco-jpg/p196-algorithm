function checkFinal2ReceiptCorrection(input, utilities) {
  const checks=[];
  const check=(name,condition)=>{checks.push({check:name,pass:!!condition});if(!condition)throw Error(name);};
  const hash=x=>utilities.sha256(utilities.utf8encode(x));
  const before='"old_source_object_files_unchanged":16';
  const after='"old_source_object_files_unchanged":14';
  check("Exactly one inherited receipt literal",input.old_controller.split(before).length===2);
  check("Complete old controller identity",hash(input.old_controller)==="5dd45b6fa02302c21be0003222af53ad426340a93be5183e23f4e86e7bfd19e9");
  check("Complete source replacement exact",input.new_controller===input.old_controller.replace(before,after));
  check("Complete inverse exact",input.new_controller.replace(after,before)===input.old_controller);
  check("New controller byte length unchanged",utilities.utf8encode(input.new_controller).length===76432);
  check("Prepare already records fourteen files",input.old_controller.includes('"source_object_files":14,'));
  check("Seven selected old modules",input.scope.old_module_count===7&&input.scope.selected_old_modules.length===7);
  check("Two source/object files per old module",input.scope.old_module_count*2===14);
  check("Scope remains two modules/two endpoints/six stages",input.scope.new_module_count===2&&input.scope.new_endpoint_count===2&&input.scope.new_native_stage_count===6);
  check("Source snapshot unchanged",input.scope.source_snapshot_commit==="8f70e56493f7bc6705bdbfbf07b3a74cb2dc33e7");
  check("Activation fields genuinely null",input.scope.status==="UNFROZEN"&&input.scope.activation_base===null&&input.scope.root_control_review===null);
  check("Zero old native calls",input.scope.old_builds===0&&input.scope.old_replays===0&&input.scope.original_dependency_native_calls===0);
  check("Original delta contains22 edits",input.old_delta.controller_patches.length===22&&input.old_delta.controller_patch_count===22);
  check("Corrected delta contains23 edits",input.new_delta.controller_patches.length===23&&input.new_delta.controller_patch_count===23);
  check("First22 delta entries unchanged",JSON.stringify(input.new_delta.controller_patches.slice(0,22))===JSON.stringify(input.old_delta.controller_patches));
  check("Workflow delta unchanged",JSON.stringify(input.new_delta.workflow_patches)===JSON.stringify(input.old_delta.workflow_patches)&&input.new_delta.workflow_patch_count===6);
  let s=input.baseline;
  for(let k=0;k<input.new_delta.controller_patches.length;k++){
    const p=input.new_delta.controller_patches[k];
    check("Forward patch "+(k+1)+" count",s.split(p.before).length-1===p.count);
    s=s.split(p.before).join(p.after);
  }
  check("Complete23-edit forward reconstruction",s===input.new_controller);
  for(let k=input.new_delta.controller_patches.length-1;k>=0;k--){
    const p=input.new_delta.controller_patches[k];
    check("Inverse patch "+(k+1)+" count",s.split(p.after).length-1===p.count);
    s=s.split(p.after).join(p.before);
  }
  check("Complete23-edit inverse reconstruction",s===input.baseline);
  const blocks=t=>{const r={};const re=/^(?:def|class)\s+([A-Za-z_]\w*)/gm;const found=[...t.matchAll(re)];for(let k=0;k<found.length;k++)r[found[k][1]]=t.slice(found[k].index,k+1<found.length?found[k+1].index:t.length);return r;};
  const a=blocks(input.old_controller),b=blocks(input.new_controller);
  check("Same32 top-level blocks",Object.keys(a).length===32&&JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
  const preservation=[];
  for(const name of Object.keys(a)){
    const same=a[name]===b[name];
    check("Block preservation "+name,name==="NativeGate"?!same:same);
    preservation.push({name,unchanged:same,before_sha256:hash(a[name]),after_sha256:hash(b[name])});
  }
  check("NativeGate differs only in receipt count",b.NativeGate===a.NativeGate.replace(before,after));
  check("Strict limits unchanged",input.new_controller.includes("CAP=8*1024**3")&&input.new_controller.includes("BUDGET=1200"));
  return {status:"PASS",checks_passed:checks.length,checks_failed:0,checks,top_level_blocks:preservation,sole_executable_change:{before,after,count:1},native_calls:0,original_validator_invocations:0,payload_downloads:0,source_audit_changes:0,workflow_changes:0};
}
