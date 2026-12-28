function checkSevenFourthDelta(H, oldText, newText, oldApi, api, inv, oldSI, si, amendment) {
  const checks=[];
  const add=(name, ok, detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(s,p)=>eq(H.pin(s),p);
  add("baseline.whole_pin",pin(oldText,inv.baseline));
  add("current.whole_pin",pin(newText,inv.current));
  add("source.net_68_bytes",H.utf8(newText).length-H.utf8(oldText).length===68);
  add("inverse.one_operation",inv.operations.length===1);
  const op=inv.operations[0];
  add("inverse.baseline_interval",oldText.slice(op.offset,op.offset+op.before.length)===op.before);
  add("inverse.forward_whole",oldText.slice(0,op.offset)+op.after+oldText.slice(op.offset+op.before.length)===newText);
  add("inverse.current_interval",newText.slice(op.offset,op.offset+op.after.length)===op.after);
  add("inverse.reverse_whole",newText.slice(0,op.offset)+op.before+newText.slice(op.offset+op.after.length)===oldText);
  add("source.exact_associativity_fact",op.after==="  have hsum : t%10+(7+(t+c)/10) = t%10+7+(t+c)/10 := by omega\n  rw [h7, hd, hsum]\n");
  for(const [label,re] of [
    ["imports",/^import .+$/gm],["opens",/^open .+$/gm],
    ["namespaces",/^(?:namespace|end)\b.*$/gm],["options",/^set_option .+$/gm],
    ["prints",/^#print axioms .+$/gm]]) {
      add("source.unchanged_"+label,eq(oldText.match(re),newText.match(re)));
  }
  add("qualification.not_observed",inv.observed_compiler_diagnostic===false && inv.native_invocations===0);
  add("api.nine_own",api.own.length===9);
  add("api.called_unchanged",eq(api.called,oldApi.called));
  add("api.prints_unchanged",eq(api.prints,oldApi.prints));
  add("api.standard_library_unchanged",eq(api.standard_library_calls,oldApi.standard_library_calls));
  add("api.qualifications_unchanged",eq(api.qualifications,oldApi.qualifications));
  const whole=new Map(api.whole_sources.map(x=>[x.module,x]));
  const oldWhole=new Map(oldApi.whole_sources.map(x=>[x.module,x]));
  add("api.twenty_three_sources",whole.size===23 && oldWhole.size===23);
  const getText=x=>x.source_text??x.text;
  for(const s of api.whole_sources) {
    const t=getText(s), old=oldWhole.get(s.module);
    add("whole.pin:"+s.module,typeof t==="string" && pin(t,s.pin));
    if(s.module!=="P196.W20ScalarT240.Terminal76SevenFourth")
      add("whole.unchanged:"+s.module,eq(s,old));
    else add("whole.current_source_exact",t===newText);
  }
  let changedOwn=0;
  for(const r of [...api.own,...api.called]) {
    const key=r.qualified_name??r.name, w=whole.get(r.module), t=getText(w);
    const bs=r.span.byte_start??r.span.start_byte, be=r.span.byte_end??r.span.end_byte;
    const hasChar=Number.isInteger(r.span.char_start)&&Number.isInteger(r.span.char_end);
    const cs=hasChar?r.span.char_start:t.indexOf(r.full), ce=hasChar?r.span.char_end:cs+r.full.length;
    const bytes=H.utf8(t), fullBytes=H.utf8(r.full);
    add("record.source:"+key,eq(r.source,w.pin));
    add("record.reconstruct:"+key,r.type+r.separator+r.body===r.full);
    add("record.interval:"+key,t.slice(cs,ce)===r.full && be-bs===fullBytes.length && fullBytes.every((b,i)=>bytes[bs+i]===b));
    add("record.byte_start:"+key,H.utf8(t.slice(0,cs)).length===bs);
    add("record.byte_end:"+key,H.utf8(t.slice(0,ce)).length===be);
    add("record.full_pin:"+key,pin(r.full,r.full_pin));
    add("record.type_pin:"+key,pin(r.type,r.type_pin));
    add("record.body_pin:"+key,pin(r.body,r.body_pin));
  }
  for(const r of api.own) {
    const old=oldApi.own.find(x=>x.qualified_name===r.qualified_name);
    add("own.type_unchanged:"+r.qualified_name,r.type===old.type && eq(r.type_pin,old.type_pin));
    add("own.separator_unchanged:"+r.qualified_name,r.separator===old.separator);
    if(r.name==="step76_seven_fourth") {
      changedOwn++;
      add("own.only_expected_body_delta",old.full.replace(op.before.trimEnd(),op.after.trimEnd())===r.full);
    } else add("own.full_unchanged:"+r.qualified_name,r.full===old.full && eq(r.full_pin,old.full_pin));
  }
  add("own.one_changed_proof",changedOwn===1);
  add("index.original_pin",pin(JSON.stringify(oldSI,null,2)+"\n",amendment.original));
  add("index.current_pin",pin(JSON.stringify(si,null,2)+"\n",amendment.current));
  const back=JSON.parse(JSON.stringify(si));
  back.sources[1].imports[0].source=amendment.before;
  add("index.whole_reverse",eq(back,oldSI));
  const forward=JSON.parse(JSON.stringify(oldSI));
  forward.sources[1].imports[0].source=amendment.after;
  add("index.whole_forward",eq(forward,si));
  add("index.single_metadata_location",amendment.changed_path==="sources[1].imports[0].source" && amendment.source_changes===0);
  for(const s of si.sources) {
    const w=whole.get(s.module);
    add("index.source_pin:"+s.module,eq(s.source,w.pin));
    for(const imp of s.imports)
      add("index.current_import:"+s.module+"=>"+imp.module,eq(imp.source,whole.get(imp.module)?.pin));
    const t=getText(w);
    add("index.physical_imports:"+s.module,eq(s.imports.map(x=>x.module),(t.match(/^import .+$/gm)??[]).map(x=>x.slice(7))));
    for(const d of s.declarations) {
      const r=api.own.find(x=>x.module===s.module&&x.name===d.name);
      add("index.type:"+s.module+"."+d.name,d.type===r?.type);
      add("index.full_pin:"+s.module+"."+d.name,eq(d.full_pin,r?.full_pin));
    }
  }
  return {schema:"p196-seven-fourth-independent-delta-comparison-v1",
    status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,
    summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
      own:api.own.length,called:api.called.length,whole_sources:api.whole_sources.length},
    source_native_status:"NOT_INVOKED",physical_evaluations:0,native_invocations:0};
}