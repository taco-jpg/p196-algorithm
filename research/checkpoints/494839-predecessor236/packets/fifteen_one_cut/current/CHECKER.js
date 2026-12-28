function auditOneCut(P,H) {
 const checks=[]; const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});};
 const a=P.api; const byModule=new Map(a.whole_sources.map(s=>[s.module,s]));
 const bytes=new Map();
 check("owned declaration count",a.own.length===8);
 check("called complete record count",a.called.length===295);
 check("whole source count",a.whole_sources.length===47);
 check("audit count",a.prints.length===7);
 for(const s of a.whole_sources){
  const p=H.pin(s.source_text); bytes.set(s.module,H.utf8(s.source_text));
  check("whole source identity "+s.module,JSON.stringify(p)===JSON.stringify(s.pin));
  check("whole source path "+s.module,s.path===((P.currentModules.includes(s.module)?"source/":"reference/")+s.module.replaceAll(".","/")+".lean.txt"));
 }
 for(const [i,r] of [...a.own,...a.called].entries()){
  const s=byModule.get(r.module),span=r.span,lo=span.byte_start??span.start_byte,hi=span.byte_end??span.end_byte;
  const fullBytes=H.utf8(r.full),sourceBytes=bytes.get(r.module);
  check("record source "+i,!!s&&r.source.git_blob===s.pin.git_blob&&r.source_file===s.path);
  check("record byte interval "+i,Number.isInteger(lo)&&Number.isInteger(hi)&&hi-lo===fullBytes.length&&fullBytes.every((v,j)=>sourceBytes[lo+j]===v));
  check("record complete reconstruction "+i,r.type+r.separator+r.body===r.full);
  check("record full pin "+i,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  check("record type pin "+i,JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  check("record body pin "+i,JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
 }
 for(const r of P.priorOwn){
  const n=a.own.find(x=>x.name===r.name);
  check("old whole declaration retained "+r.name,!!n&&n.full===r.full);
  check("old type retained "+r.name,!!n&&n.type===r.type);
  check("old body retained "+r.name,!!n&&n.body===r.body);
 }
 const inv=P.inverse;let forward=inv.whole_original;
 for(const o of [...inv.operations].sort((x,y)=>y.start-x.start)){
  check("forward inverse old span "+o.start,forward.slice(o.start,o.end)===o.old_text);
  forward=forward.slice(0,o.start)+o.new_text+forward.slice(o.end);
 }
 check("whole forward inverse",forward===inv.whole_current);
 let reverse=inv.whole_current;
 for(const o of [...inv.operations].sort((x,y)=>x.start-y.start)){
  check("reverse inverse new span "+o.start,reverse.slice(o.start,o.start+o.new_text.length)===o.new_text);
  reverse=reverse.slice(0,o.start)+o.old_text+reverse.slice(o.start+o.new_text.length);
 }
 check("whole reverse inverse",reverse===inv.whole_original);
 check("original identity",JSON.stringify(H.pin(inv.whole_original))===JSON.stringify(inv.original));
 check("current identity",JSON.stringify(H.pin(inv.whole_current))===JSON.stringify(inv.current));
 check("core identity",JSON.stringify(H.pin(inv.whole_core))===JSON.stringify(inv.core));
 const oldPrints=[...inv.whole_original.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 const newPrints=[...inv.whole_current.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("four old wrapper audits retained in order",JSON.stringify(newPrints.slice(0,4))===JSON.stringify(oldPrints));
 check("two additive wrapper audits",newPrints.length===6);
 for(const m of P.currentModules){
  const s=byModule.get(m).source_text;
  check("no proof placeholders "+m,!/\b(sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(s));
  check("same heartbeat option "+m,s.includes("set_option maxHeartbeats 8000000"));
  check("same recursion option "+m,s.includes("set_option maxRecDepth 10000"));
  check("implicit option "+m,s.includes("set_option autoImplicit false"));
  check("async option "+m,s.includes("set_option Elab.async false"));
 }
 const core=inv.whole_core;
 check("minimal core single direct import",JSON.stringify([...core.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal73WholeSuffixDefs"]));
 check("core exact generic Run relocation",a.own.find(r=>r.module.endsWith("Core")).full===P.priorOwn.find(r=>r.name==="run_one_zero_fifth_cover").full);
 const src=inv.whole_current;
 check("same actual phase77 generic width",src.includes("(hw : 4≤width)\n    (h77 : (rows.getD (b+77) []).take 3=[3,2,3])"));
 check("same actual phase76 generic width",src.includes("(hw : 5≤width)\n    (h76 : (rows.getD (b+76) []).take 4=[1,2,0,3])"));
 check("fifth source coefficient bound derived",src.includes("List.all_eq_true.mp sourceBound.1.1.1.1.2 d dm"));
 check("exact actual omitted suffix used",src.includes("((rows.getD (b+76) []).drop 5).reverse"));
 check("quotient alternatives explicit",src.includes("have dq : d/10=0 ∨ d/10=1")&&src.includes("have dcq : (d+c)/10=0 ∨ (d+c)/10=1"));
 check("all eight owned full bodies are present",a.own.every(r=>byModule.get(r.module).source_text.includes(r.full)));
 check("native/query counts zero",Object.values(a.invocations).every(x=>x===0));
 return {schema:"source-byte-api-relocation-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,not_performed:["Lean elaboration","Native compilation","Physical predicate evaluation","Numerical query","Original endpoint acquisition"]};
}
