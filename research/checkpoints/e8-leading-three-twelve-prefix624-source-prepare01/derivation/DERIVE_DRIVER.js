function deriveLeading312(i) {
  const py=v=>v===null?"None":typeof v==="boolean"?(v?"True":"False"):typeof v==="string"?JSON.stringify(v):Array.isArray(v)?"["+v.map(py).join(", ")+"]":typeof v==="object"?"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}":String(v);
  const split=t=>{const matches=[...t.matchAll(/^def (\w+)\(/gm)],functions={};for(let k=0;k<matches.length;k++){let end=matches[k+1]?.index??t.indexOf('\nif __name__',matches[k].index);if(end<0)end=t.length;functions[matches[k][1]]=t.slice(matches[k].index,end);}const tailStart=t.indexOf('\nif __name__');return{preamble:t.slice(0,matches[0].index),functions,tail:tailStart<0?"":t.slice(tailStart)};};
  const once=(t,a,b)=>{if(t.split(a).length!==2)throw Error("Expected exactly one source region: "+a);return t.replace(a,b);};
  const p=split(i.donor), names=Object.keys(p.functions);
  const substitutions=[
    ["e8-postseven-late-foundation624-source-prepare02",i.config.slug],
    ["e8_postseven_late_foundation624_source_prepare02_v1",i.config.dir.split("/").at(-1)],
    ["e8-postseven-late-foundation624-checkout",i.config.checkout],
    ["postseven_late_foundation62402", "leading_three_twelve_prefix62401"],
    ["postseven_late_foundation624", "leading_three_twelve_prefix624"],
    ["POSTSEVEN_LATE_FOUNDATION624", "LEADING_THREE_TWELVE_PREFIX624"],
    ["e8-postseven-late-foundation624", "e8-leading-three-twelve-prefix624"],
    ["PostSeven then Late","Leading3/12"],
    ["PostSeven and Late","Leading3/12"],
    ["ordered pending pair","one exact pending target"],
    ["accepted_foundation","accepted_prefix"],
    ["Foundation624","Prefix624"],["foundation624","prefix624"],["FOUNDATION624","PREFIX624"],
    ["accepted Foundation","accepted Prefix"],["accepted_Foundation","accepted_Prefix"]
  ];
  const replaceScope=t=>{for(const[a,b]of substitutions)t=t.split(a).join(b);return t;};
  let preamble=replaceScope(p.preamble);
  preamble=once(preamble,'"""Bound source-only preparation for Leading3/12 over admitted Prefix624.\nRestores the exact original623 plus accepted Prefix input without any proof replay.\nNo intake main, compiler/checker, predicate, query, data generation or accepted-source replay.\n"""',
  '"""Bound source-only preparation for Leading3/12 over admitted Prefix624.\nRestores the exact original623 plus accepted Prefix input without any proof replay.\nNo intake main, compiler/checker, predicate, query, data generation or accepted-source replay.\n"""');
  const marks=[...preamble.matchAll(/^([A-Z][A-Z0-9_]*)\s*=/gm)], edits=[];
  for(let k=0;k<marks.length;k++){const n=marks[k][1];if(Object.hasOwn(i.globals,n))edits.push({name:n,start:marks[k].index,end:marks[k+1]?.index??preamble.length,text:n+" = "+py(i.globals[n])+"\n"});}
  if(edits.length!==Object.keys(i.globals).length)throw Error("Missing global binding");
  for(const e of [...edits].reverse())preamble=preamble.slice(0,e.start)+e.text+preamble.slice(e.end);
  const f={};for(const n of names)f[n]=replaceScope(p.functions[n]);
  f.intake_plan=once(f.intake_plan,'"ORIGINAL_FOUNDATION_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN"','"ORIGINAL_PREFIX_CLOCK_PASSED_NATIVE_BATCH_INPUT_PLAN"');
  f.accepted_metadata=once(f.accepted_metadata,'receipt["parent_master_status"] == "failed"','receipt["parent_master_status"] == "passed"');
  f.validate_static=once(f.validate_static,'len(manifest["bundle_files"]) == 21','len(manifest["bundle_files"]) == 17');
  f.build_actual_specification=once(f.build_actual_specification,'"Exact 21-input copy readback differs"','"Exact 17-input copy readback differs"');
  let initial=f.validate_primitive_plan.slice(0,f.validate_primitive_plan.indexOf("    def bound"));
  initial=once(initial,'[{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]}]','[]');
  initial=once(initial,'stage["endpoint_counts"] == [2, 2]','stage["endpoint_counts"] == [1]');
  f.validate_primitive_plan=initial+i.profileAdapter+"\n";
  f.prepare=once(f.prepare,'len({name for name, _ in prepared}) == 24','len({name for name, _ in prepared}) == 20');
  f.prepare=once(f.prepare,'STAGING["fresh_write_count"] == 32','STAGING["fresh_write_count"] == 28');
  f.prepare=once(f.prepare,'"selected_target_count": 2, "selected_endpoint_count": 4','"selected_target_count": 1, "selected_endpoint_count": 1');
  f.prepare=once(f.prepare,'"target_count": 2, "printed_endpoints": 4','"target_count": 1, "printed_endpoints": 1');
  f.checked_staging=once(f.checked_staging,'record["selected_target_count"] == 2 and record["selected_endpoint_count"] == 4','record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 1');
  f.freeze=once(f.freeze,'"target_count": 2, "printed_endpoints": 4, "literal_modules": 0, "proof_modules": 2','"target_count": 1, "printed_endpoints": 1, "literal_modules": 0, "proof_modules": 1');
  const source=preamble+"\n"+names.map(n=>f[n]).join("")+p.tail;
  if(/postseven|foundation/i.test(source))throw Error("Unexpected prior fixed-profile residual");
  if(names.length!==42)throw Error("Fixed function count");
  return{source,global_override_names:edits.map(e=>e.name),scope_substitutions:substitutions,function_names:names};
}
