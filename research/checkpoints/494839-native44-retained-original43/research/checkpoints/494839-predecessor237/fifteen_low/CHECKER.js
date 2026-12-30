function auditLow(P,H){
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok});
 const a=P.api,source=P.source;
 const map=new Map(a.whole_sources.map(s=>[s.module+"@"+s.pin.git_blob,s]));
 const bytes=new Map(a.whole_sources.map(s=>[s.module+"@"+s.pin.git_blob,H.utf8(s.source_text)]));
 check("five owned declarations",a.own.length===5);
 check("88 complete direct called declarations",a.called.length===88);
 check("12 complete source texts",a.whole_sources.length===12);
 check("four exact audit selectors",a.prints.length===4);
 for(const s of a.whole_sources)
   check("whole source identity "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const [i,r]of [...a.own,...a.called].entries()){
  const key=r.module+"@"+r.source.git_blob,s=map.get(key),sp=r.span;
  const lo=sp.byte_start??sp.start_byte,hi=sp.byte_end??sp.end_byte;
  const fb=H.utf8(r.full),sb=bytes.get(key);
  check("full source and path "+i,!!s&&s.path===r.source_file);
  check("exact source byte interval "+i,!!sb&&hi-lo===fb.length&&fb.every((v,j)=>sb[lo+j]===v));
  check("type separator body reconstruction "+i,r.type+r.separator+r.body===r.full);
  check("complete declaration pin "+i,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  check("complete type pin "+i,JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  check("complete body pin "+i,JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
 }
 for(const r of a.own){
  check("owned complete source binding "+r.name,r.source.git_blob===source.pin.git_blob&&r.module===source.module);
  check("owned statement nonempty "+r.name,r.type.length>10&&r.body.length>10);
 }
 const text=source.text;
 check("exact source identity",JSON.stringify(H.pin(text))===JSON.stringify(source.pin));
 check("two exact imports",JSON.stringify([...text.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal73FifteenFifth","P196.W20ScalarT240.Terminal77FourFourthClosed"]));
 check("all audit selectors bound",JSON.stringify([...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(a.prints.map(x=>x.selector)));
 check("no bypass",!/(^|\s)(sorry|admit|native_decide|by_contra)(\s|$)|^axiom\s/m.test(text));
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"])
   check("bounded source option "+line,text.includes(line));
 check("actual same-row fifth profile retained",text.includes("caps_third15_fifth_profile width rows hc base hb hw hz"));
 check("exact one-cut late entry",text.includes("width rows hc base hb (by omega) hz).2.2.2.2.2"));
 check("exact late argument context",text.includes("width rows hc base hb (by omega) entry"));
 check("explicit actual run",text.includes("Terminal73WholeSuffix.actualState base A B C D")&&text.includes("Terminal73WholeSuffix.caps_run width rows hc base hb (by omega)"));
 check("binary actual HA5 supplied",text.includes("5≤1 := bound5.2.1"));
 check("binary actual HC5 supplied",text.includes("5≤1 := bound5.2.2.2.2.2.1"));
 check("exact late next-base projection",text.includes("refine ⟨?_,late.2.2.2.1⟩"));
 check("exact late fifth projection",text.includes("hh hl prior late.2.2.2.2.2.1"));
 check("true modulo240 target",text.includes("(rows.getD ((base+80)%240) []).take 3=[17,3,6]"));
 check("width6 for all three actual declarations",a.own.filter(r=>r.name.startsWith("caps_")).every(r=>r.type.includes("(hw : 6≤width)")));
 check("same caps actual input throughout",a.own.filter(r=>r.name.startsWith("caps_")).every(r=>r.type.includes("(hc : capsB width rows=true)")&&r.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")));
 check("six historical alternatives retained in implication",text.includes("rcases hp with p | p | p | p | p | p"));
 check("explicit h and l binary splitting",text.includes("have hbit : h=0 ∨ h=1 := by omega")&&text.includes("have lbit : l=0 ∨ l=1 := by omega"));
 const required=["FifthProfile","caps_third15_fifth_profile","caps_third15_one_cut_refined","caps_phase76_zero_four_fifth_refined","Run","State","actualState","caps_run","highCarryAt"];
 for(const name of required)check("direct called interface "+name,a.called.some(r=>r.name===name));
 check("latest unchanged incoming supplier pin",a.called.some(r=>r.name==="incoming_run_fifteen_thirteen_fifth_band"&&r.source.git_blob==="b6abf227df530a97944bfee561df07df4cd0148c"));
 check("complete transitive original API retained",a.retained_transitive_bases.some(p=>p.git_blob==="fc348d23d1afd839c7daa1ef96b9b428999d90f8"));
 check("complete late followup API retained",a.retained_transitive_bases.some(p=>p.git_blob==="db979f0075d3b6c863fbaf9aaf0029fa302dbf1e"));
 check("zero/native original invocations",Object.values(a.invocations).every(x=>x===0));
 return {schema:"third15-low-fifth-static-source-api-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,not_performed:["Physical evaluation","Numerical query","Old graph replay","Native invocation"]};
}
