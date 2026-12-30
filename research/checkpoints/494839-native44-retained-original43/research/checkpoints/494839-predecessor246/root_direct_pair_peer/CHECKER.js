function(api,index,inverse,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(id,ok,details)=>checks.push({id,pass:!!ok,...(details===undefined?{}:{details})});
 const sources=new Map(api.whole_sources.map(s=>[s.module,s]));
 add("counts",eq(api.counts,{own:18,called:24,whole_sources:17,prints:5}));
 add("source.modules.unique",sources.size===17);
 add("generic.current.pin",api.whole_sources[0].pin.git_blob==="12e57a7c258110c8db4002162ca10ed101045acc");
 add("consumer.current.pin",api.whole_sources[1].pin.git_blob==="1c6e55825df347a5d49db7e651363a9476c90283");
 for(const s of api.whole_sources){
  add(s.module+".whole.pin",eq(H.pin(s.source_text),s.pin));
  const ir=index.sources.find(r=>r.module===s.module);
  add(s.module+".index.pin",!!ir&&eq(ir.source,s.pin));
  add(s.module+".index.imports",!!ir&&eq(ir.imports,Array.from(s.source_text.matchAll(/^import (.+)$/gm),m=>m[1])));
 }
 for(const r of [...api.own,...api.called]){
  const s=sources.get(r.module),label=r.qualified_name;
  add(label+".source",!!s&&eq(r.source,s.pin));
  add(label+".path",!!s&&r.source_file===s.path);
  add(label+".full.pin",eq(H.pin(r.full),r.full_pin));
  add(label+".type.pin",eq(H.pin(r.type),r.type_pin));
  add(label+".body.pin",eq(H.pin(r.body),r.body_pin));
  add(label+".recombine",r.full===r.type+r.separator+r.body);
  add(label+".char.interval",!!s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  add(label+".utf8.interval",!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
 }
 for(const s of api.whole_sources.slice(0,2)){
  const allDecls=Array.from(s.source_text.matchAll(/^(?:private )?(?:def|theorem) ([^\s(:]+)/gm),m=>m[1]);
  add(s.module+".complete.own",eq(allDecls,api.own.filter(r=>r.module===s.module).map(r=>r.name)));
  add(s.module+".no.holes",!/\b(?:sorry|admit|sorryAx)\b/.test(s.source_text));
  add(s.module+".no.new.axioms",!/^\s*(?:axiom|opaque|unsafe|noncomputable axiom)\b/m.test(s.source_text));
  add(s.module+".maxHeartbeats",s.source_text.includes("set_option maxHeartbeats 8000000\n"));
  add(s.module+".maxRecDepth",s.source_text.includes("set_option maxRecDepth 10000\n"));
  const actualPrints=Array.from(s.source_text.matchAll(/^#print axioms (.+)$/gm),m=>({module:s.module,name:m[1],command:m[0]}));
  add(s.module+".complete.prints",eq(actualPrints,api.prints.filter(p=>p.module===s.module)));
 }
 add("inverse.whole.before",eq(H.pin(inverse.whole_predecessor),inverse.predecessor));
 add("inverse.whole.after",eq(H.pin(inverse.whole_current),inverse.current));
 const e=inverse.edit;
 add("inverse.forward",inverse.whole_predecessor.slice(0,e.char_start)+e.new_text+inverse.whole_predecessor.slice(e.char_start)===inverse.whole_current);
 add("inverse.backward",inverse.whole_current.slice(0,e.char_start)+inverse.whole_current.slice(e.char_start+e.new_text.length)===inverse.whole_predecessor);
 add("inverse.exact.header",e.old_text===""&&e.new_text==="set_option profiler true\nset_option profiler.threshold 100\n");
 add("inverse.exact.predecessor",inverse.predecessor.git_blob==="21e5be33b364b0fdba3165bc545a10217b6f4b11");
 for(const r of api.own.filter(r=>r.module.endsWith("Terminal77FourEightFifth"))){
  add(r.name+".unchanged.full",inverse.whole_predecessor.includes(r.full));
 }
 const own=new Map(api.own.map(r=>[r.name,r]));
 const contains=(name,tokens)=>tokens.forEach((t,i)=>add(name+".binding."+i,own.get(name).full.includes(t),t));
 contains("caps_phase77_3248_fifth_selected",["(hw : 5≤width)","(ht : 3≤t)","(rows.getD (base+77) []).take 5=[3,2,4,8,t]","cuts.1,col77","cuts.2.1,col79","return_gate t b c e u v ht f77.1 f78.1 eb qt rfl rfl qv","caps_phase77_32485_excluded"]);
 contains("caps_phase77_3248_sixth_lower",["(hw : 6≤width)",": 11≤z","(scalarCarry (base+77)) 6","have rec77 : 1=(z+d)/10","hw 0 (by decide) entry9 selected.2","hw 1 (by decide) entry10 selected.2"]);
 contains("seven_excluded",["(hw : 7≤width)","(hp : p=4 ∨ p=13)","take 7=[1,2,0,4,p,w,z]","(scalarCarry (base+76)) 6","(scalarCarry (base+76)) 7","have rec76 : a6=(z+a7)/10","(rec76.symm.trans aone)","zero_bound z a7 zb f7.1"]);
 contains("caps_phase76_1204_four_thirteen_excluded",["(hw : 7≤width)","(hp : p=4 ∨ p=13)","getD 5 0","getD 6 0","take_succ_getD","exact seven_excluded width rows hc base hb hw p w z hp entry7"]);
 contains("caps_phase76_12044_excluded",["(hw : 7≤width)","[1,2,0,4,4]","hw 4 (Or.inl rfl) hentry"]);
 contains("caps_phase76_120413_excluded",["(hw : 7≤width)","[1,2,0,4,13]","hw 13 (Or.inr rfl) hentry"]);
 add("no.execution",api.qualification.native_invocations===0&&api.qualification.physical_evaluations===0&&api.qualification.full_transitive_native_cone_claimed===false);
 return {schema:"p196-root-late-generic-independent-comparison-v1",status:checks.every(c=>c.pass)?"CLOSED":"FAILED",checks,counts:{passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,total:checks.length}};
}
