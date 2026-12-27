function auditNative65BindingAndAPI(input,H) {
  const checks=[];
  const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
  const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  function check(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error(id);}
  const inv=input.inventory,res=input.result,texts=new Map(input.texts.map(f=>[f.pin.git_blob,f]));
  check("inventory.result_whole_pin",same(inv.result,input.result_pin));
  check("inventory.original_head",res.activation.commit===inv.head_sha);
  check("inventory.original_run",String(res.activation.run_id)===String(inv.run_id));
  check("inventory.original_attempt",res.activation.run_attempt===inv.attempt);
  for(const f of inv.failed){
    const p=input.prior_index.files.find(x=>x.module===f.source.module),q=input.overlay_index.files.find(x=>x.module===f.source.module),t=texts.get(f.source.source.git_blob).text;
    check(f.source.module+".original_index_pin",p.git_blob===f.source.source.git_blob&&p.bytes===f.source.source.bytes&&p.sha256===f.source.source.sha256);
    check(f.source.module+".original_index_path",p.path===f.source.stored_source&&q.path===p.path);
    const imports=[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    check(f.source.module+".original_imports_full",same(imports,f.source.imports)&&same(imports,p.imports)&&same(imports,q.imports));
  }
  const refs=new Map(input.references.map(f=>[f.path,f]));
  for(const d of input.api.called){
    const f=refs.get(d.source_path),name=d.qualified_name;
    check(name+".whole_source_pin",!!f&&same(H.pin(f.text),d.source));
    check(name+".complete_declaration",f.text.split(d.full).length===2&&same(H.pin(d.full),d.full_pin));
    if("type" in d)check(name+".whole_split",d.type+d.separator+d.body===d.full);
  }
  for(const d of input.api.own){
    const f=texts.get(d.source.git_blob);
    check(d.module+".whole_current_group_API",f.text.includes(d.full)&&same(H.pin(d.full),d.full_pin));
    check(d.module+".group_API_type_body_split",d.type+d.separator+d.body===d.full&&d.type_unchanged===true);
  }
  check("stdlib.assoc_direction",input.api.called.find(d=>d.qualified_name==="and_assoc").full.startsWith("theorem and_assoc : (a ∧ b) ∧ c ↔ a ∧ (b ∧ c) :="));
  return {schema:"p196-native65-diagnosed33-binding-api-checks-v1",checks,source_or_native_invocations:0};
}
