function reviewNative195Parser(before,after,delta,priorController,currentController,H){
  const checks=[]; const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("baseline full pin",eq(H.pin(before),delta.before));
  check("successor full pin",eq(H.pin(after),delta.after));
  check("one protocol anchor",before.split(delta.anchor).length===2);
  check("one added entry",after.split(delta.added_entry).length===2);
  check("exact forward whole source",before.replace(delta.anchor,delta.anchor+delta.added_entry)===after);
  check("exact inverse whole source",after.replace(delta.added_entry,"")===before);
  check("exact 118 bytes",H.pin(delta.added_entry).bytes===118&&delta.added_bytes===118);
  check("exact new protocol",delta.added_entry==='    native195: {prefix: "P196_FIVE_ROOTS_NEXT_COLUMN", schema: "p196-five-roots-next-column-retained-text-parts-v1"},\n');
  function blocks(t){const starts=[...t.matchAll(/^  function ([A-Za-z0-9_]+)\(/gm)].map(m=>({name:m[1],at:m.index}));return starts.map((r,i)=>({name:r.name,full:t.slice(r.at,i+1<starts.length?starts[i+1].at:t.indexOf("  return {protocols",r.at))}));}
  const a=blocks(before),b=blocks(after);
  check("nine complete inherited functions",a.length===9&&b.length===9);
  const functions=a.map((x,i)=>{check("whole function "+x.name,x.name===b[i].name&&x.full===b[i].full);return {name:x.name,full:x.full,pin:H.pin(x.full),unchanged:true};});
  const protocols=t=>t.slice(t.indexOf("  const protocols"),t.indexOf("  function require"));
  check("all seven prior protocols exact",protocols(before)===protocols(after).replace(delta.added_entry,""));
  function emit(t){const at=t.indexOf("def emit_retained_text("),end=t.indexOf("\ndef main():",at);check("complete emitter boundaries",at>=0&&end>at);return t.slice(at,end);}
  const oldEmit=emit(priorController),newEmit=emit(currentController);
  check("complete current emitter unchanged",oldEmit===newEmit);
  check("current schema matches parser",newEmit.includes('"p196-five-roots-next-column-retained-text-parts-v1"'));
  for(const suffix of ["RETAINED_BEGIN_BASE64=","RETAINED_PART_BASE64=","RETAINED_END_BASE64="])check("emitter marker "+suffix,newEmit.includes('"P196_FIVE_ROOTS_NEXT_COLUMN_'+suffix+'"'));
  check("complete current final marker",currentController.includes('"P196_FIVE_ROOTS_NEXT_COLUMN_SOURCE_RESULT_BASE64="'));
  check("scanner exact final suffix",after.includes('["RESULT", "SOURCE_RESULT_BASE64="]'));
  check("single optional BOM retained",after.includes('(?:\\uFEFF)?\\d{4}-\\d{2}-\\d{2}T'));
  check("exact physical-line validation retained",after.includes('const before = log.slice(lineStart, at);'));
  check("bounded complete group and chunk checks retained",functions.find(x=>x.name==="groups").full.includes('header.whole.bytes <= limit')&&functions.find(x=>x.name==="materialize").full.includes('pinEqual(pin, header.whole)'));
  check("fixed producer part bytes",newEmit.includes('index * 262144:(index + 1) * 262144'));
  check("retained emitter size limits",newEmit.includes('byte_limit in (2 * 1024 * 1024, 8 * 1024 * 1024)'));
  check("current controller pin",H.pin(currentController).git_blob==="21fd87d22d0647fafb5a09c85b393a0c933878bc");
  return {schema:"p196-native195-parser-independent-comparison-v1",checks,failed:0,functions,full_protocol_map:protocols(after),emitter:{full:newEmit,pin:H.pin(newEmit)},before:H.pin(before),after:H.pin(after),delta:H.pin(JSON.stringify(delta,null,2)+"\n"),controller:H.pin(currentController),parser_factory_invocations:0,parser_function_invocations:0,evidence_reads:0,qualification:"Static full-source and whole-inverse comparison only; no parser factory or function was invoked."};
}