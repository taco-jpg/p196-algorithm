function verifyLastColumnSuffixSlice(input,H,extract,generate) {
  const checks=[];const ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw new Error(label);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const imports=t=>Array.from(t.matchAll(/^import\s+([^\n]+)$/gm),m=>m[1].trim()).flatMap(x=>x.split(/\s+/));
  const prints=t=>Array.from(t.matchAll(/^#print axioms [^\n]+/gm),m=>m[0]);
  const fullMap=new Map([...input.before,...input.after,...input.references].map(r=>[r.path,r]));
  ck("whole_source_map_53",fullMap.size===53);
  for(const r of fullMap.values()) ck("whole_source_pin:"+r.path,eq(H.pin(r.text),r.pin));
  ck("api_map_count",input.api.source_map.length===53);
  for(const r of input.api.source_map) {
    const whole=fullMap.get(r.path);
    ck("api_map_source:"+r.path,!!whole&&eq(whole.pin,r.pin)&&whole.module===r.module);
  }
  const declared={before:[],after:[],called:[]};
  for(const r of input.before) declared.before.push(...extract(r.text,r.module,r.path,ck));
  for(const r of input.after) declared.after.push(...extract(r.text,r.module,r.path,ck).map(d=>({...d,role:r.kind})));
  for(const r of input.references) declared.called.push(...extract(r.text,r.module,r.path,ck).map(d=>({...d,role:r.role})));
  ck("before_106",declared.before.length===106);ck("after_106",declared.after.length===106);ck("called_175",declared.called.length===175);
  ck("before_api_exact",eq(declared.before,input.api.own_before));
  ck("after_api_exact",eq(declared.after,input.api.own_after));
  ck("called_api_exact",eq(declared.called,input.api.called_retained));
  const beforeMap=new Map(declared.before.map(r=>[r.qualified_name,r]));
  const afterMap=new Map(declared.after.map(r=>[r.qualified_name,r]));
  ck("unique_original_names",beforeMap.size===106);ck("unique_current_names",afterMap.size===106);
  for(const [name,b] of beforeMap) {
    const a=afterMap.get(name);ck("same_kernel_name:"+name,!!a);
    for(const field of ["full","type","separator","body","full_pin","type_pin","body_pin","kind","private"])
      ck("same_"+field+":"+name,eq(a[field],b[field]));
  }
  const newModule=input.after.find(r=>r.kind==="NEW_DECLARATION_SLICE");
  const compat=input.after.find(r=>r.kind==="COMPATIBILITY_MODULE");
  const moved=declared.after.filter(r=>r.module===newModule.module);
  ck("moved_27",moved.length===27);
  ck("moved_expected_names",eq(moved.map(r=>r.name),Array.from({length:9},(_,i)=>36+i).flatMap(s=>["partition"+s,"newStep"+s,"step"+s])));
  ck("moved_namespace_unchanged",moved.every(r=>r.namespace==="W20ScalarT240.Terminal22TenOneFiveEighteenColumn"));
  ck("new_module_no_prints",prints(newModule.text).length===0);
  const oldCompat=input.before.find(r=>r.module===compat.module);
  ck("compat_all_70_prints",prints(oldCompat.text).length===70&&eq(prints(oldCompat.text),prints(compat.text)));
  const expectedImports=[];for(let s=36;s<=44;s++)expectedImports.push("P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnStep"+s,"P196.W20ScalarT240.Terminal22PersistentColumnFiveCutStep"+s,"P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnParts"+s);
  ck("new_module_exact_27_imports",eq(imports(newModule.text),expectedImports));
  const aggregateNames=["P196.W20ScalarT240.Terminal22TenOneFiveEighteenColumnFinite","P196.W20ScalarT240.Terminal22PersistentColumnFiveCutFinite","P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnFinite"];
  ck("new_module_no_aggregate_import",imports(newModule.text).every(m=>!aggregateNames.includes(m)));
  for(const r of input.after.filter(r=>r.kind==="IMPORT_ONLY")) {
    const b=input.before.find(x=>x.module===r.module);
    ck("exact_one_import_delta:"+r.module,b.text.replace("import "+compat.module+"\n","import "+newModule.module+"\n")===r.text);
    ck("complete_namespace_body_unchanged:"+r.module,b.text.slice(b.text.indexOf("namespace "))===r.text.slice(r.text.indexOf("namespace ")));
    ck("four_original_prints:"+r.module,prints(b.text).length===4&&eq(prints(b.text),prints(r.text)));
  }
  for(const r of input.after) ck("no_new_escape:"+r.module,!/\b(?:sorry|admit|unsafe|native_decide|axiom)\b/.test(r.text));
  const generated=generate(input.generator_input,H,extract);
  ck("generator_eleven_files",generated.rows.length===11);
  for(const g of generated.rows){const a=input.after.find(r=>r.module===g.module);ck("generator_exact_text:"+g.module,!!a&&a.text===g.text&&eq(a.pin,g.pin));}
  ck("eleven_whole_inverse_operations",input.inverse.operations.length===11);
  ck("thirtyeight_edit_atoms",input.inverse.edit_atoms.length===38);
  for(const op of input.inverse.operations) {
    const a=input.after.find(r=>r.module===op.module);
    ck("inverse_after:"+op.module,!!a&&op.after.text===a.text&&eq(op.after.pin,a.pin));
    const b=input.before.find(r=>r.module===op.module);
    ck("inverse_before:"+op.module,b?op.before!==null&&op.before.text===b.text&&eq(op.before.pin,b.pin):op.before===null);
  }
  const restored=new Map(input.after.map(r=>[r.module,r.text]));
  for(const op of input.inverse.operations) {if(op.before===null)restored.delete(op.module);else restored.set(op.module,op.before.text);}
  ck("whole_inverse_recovers_ten_originals",restored.size===10&&input.before.every(r=>restored.get(r.module)===r.text));
  for(const r of input.after) ck("native33_unchanged:"+r.module,!input.native33_modules.includes(r.module));
  return {schema:"p196-last-column-suffix-slice-author-comparison-v1",status:"PASS_SOURCE_ONLY_NOT_INVOKED",counts:{checks:checks.length,whole_sources:53,own_before:106,own_after:106,retained_called:175,moved:27,whole_operations:11,edit_atoms:38,current_sources:11,retained_print_commands:106},checks,
    qualification:"Only text assembly, full byte hashing, declaration extraction, import-header comparison and whole-file inverse operations were performed. No Lean/compiler, proof term evaluator, finite predicate, saved transition recurrence, old extraction or native controller was invoked."};
}
