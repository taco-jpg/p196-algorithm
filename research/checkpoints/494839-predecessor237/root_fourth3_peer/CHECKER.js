function auditRootFourth3(P,H){
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const a=P.api,m=new Map(a.whole_sources.map(s=>[s.module+"@"+s.pin.git_blob,s])),bs=new Map(a.whole_sources.map(s=>[s.module+"@"+s.pin.git_blob,H.utf8(s.source_text)]));
 check("six frozen subjects",P.subjects.length===6);
 check("twenty current owned declarations",a.own.length===20);
 check("107 complete called records",a.called.length===107);
 check("19 complete source texts",a.whole_sources.length===19);
 check("eleven exact audit selectors",a.prints.length===11);
 for(const s of a.whole_sources)check("source identity "+s.module,eq(H.pin(s.source_text),s.pin));
 for(const [i,r]of [...a.own,...a.called].entries()){
  const key=r.module+"@"+r.source.git_blob,s=m.get(key),b=bs.get(key),sp=r.span,lo=sp.byte_start??sp.start_byte,hi=sp.byte_end??sp.end_byte,fb=H.utf8(r.full);
  check("record source/path "+i,!!s&&s.path===r.source_file);
  check("record whole UTF8 span "+i,!!b&&hi-lo===fb.length&&fb.every((v,j)=>b[lo+j]===v));
  check("type/body reconstruction "+i,r.type+r.separator+r.body===r.full);
  check("full declaration pin "+i,eq(H.pin(r.full),r.full_pin));
  check("full type pin "+i,eq(H.pin(r.type),r.type_pin));
  check("full body pin "+i,eq(H.pin(r.body),r.body_pin));
 }
 for(const s of P.subjects){
  check("remote full readback "+s.module,P.readbacks.some(r=>r.module===s.module&&r.pin.git_blob===s.pin.git_blob&&r.pass));
  check("no bypass "+s.module,!/(^|\s)(sorry|admit|native_decide|by_contra)(\s|$)|^axiom\s/m.test(s.text));
  check("autoImplicit false "+s.module,s.text.includes("set_option autoImplicit false"));
  check("async false "+s.module,s.text.includes("set_option Elab.async false"));
  check("bounded heartbeat "+s.module,s.text.includes("set_option maxHeartbeats 8000000"));
  check("bounded recursion "+s.module,s.text.includes("set_option maxRecDepth 10000"));
  const ps=[...s.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("audit selector bytes "+s.module,eq(ps,a.prints.filter(p=>p.module===s.module).map(p=>p.selector)));
  for(const imp of [...s.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]))check("direct physical import retained "+s.module+"->"+imp,imp==="Std"||a.whole_sources.some(t=>t.module===imp));
 }
 const get=name=>a.own.find(r=>r.name===name),call=(mod,name)=>a.called.find(r=>r.module.endsWith(mod)&&r.name===name);
 const join=get("joined_runs_three_impossible"),closed=get("caps_third11_fourth_three_false"),refined=get("caps_third11_three_eight_fifth"),incoming=get("incoming_run_three_fifth_upper"),out=get("run_three_eight_fifth");
 check("same shared A in both Runs",join.type.includes("Run base width U V A si")&&join.type.includes("Run base width A B C D so"));
 check("joined width6",join.type.includes("(hw : 6≤width)"));
 check("incoming width6",incoming.type.includes("(hw : 6≤width)"));
 check("outgoing width5",out.type.includes("(hw : 5≤width)"));
 check("actual exclusion width6",closed.type.includes("(hw : 6≤width)"));
 check("actual fifth refinement width5",refined.type.includes("(hw : 5≤width)"));
 check("retained return-type lets",refined.type.includes("let A :=")&&refined.type.includes("let s := actualState")&&refined.body.trimStart().startsWith("by"));
 check("same coefficient lower upper",join.body.includes("11≤A.getD 4 0")&&join.body.includes("base width U V A si hin hw predecessor four"));
 check("incoming col5 normalized interface",incoming.body.includes("Column (s 5) (s 6)")&&incoming.body.includes("(C.getD 4 0)"));
 check("outgoing col4 normalized interface",out.body.includes("Column (s 4) (s 5)"));
 check("direct actual incoming trace",closed.body.includes("Terminal73WholeIncoming.actualState b U V A")&&closed.body.includes("Terminal73WholeIncoming.caps_run width rows hc b hb"));
 check("direct actual outgoing trace",closed.body.includes("Terminal73WholeSuffix.actualState b A B C D")&&closed.body.includes("Terminal73WholeSuffix.caps_run width rows hc b hb"));
 check("exact same late entry",closed.body.includes("width rows hc b hb (by omega) cut.2"));
 check("predecessor actual phase72 relation",closed.body.includes("V.getD 3 0+8=A.getD 2 0")&&closed.body.includes("V.getD 3 0=A.getD 2 0+1"));
 check("exact actual third11 specialization",closed.body.includes("have z : A.getD 2 0=11 := hz"));
 check("only fourth3 removed",get("caps_third11_fourth_reduced").type.includes("getD 3 0=4 ∨")&&get("caps_third11_fourth_reduced").type.includes("getD 3 0=8 ∨")&&get("caps_third11_fourth_reduced").type.includes("getD 3 0=9"));
 const low=call("Terminal77FourFourthClosed","caps_phase76_zero_four_fifth_low_cover");
 check("unchanged low-return supplier pin",low?.source.git_blob==="0dc49023e094711d7e391b5bf6a09c56eb06b547");
 check("low-return exact phase76 entry",low?.type.includes("take 4=[1,2,0,4]"));
 const eight=call("Terminal73ElevenIncomingFifth","incoming_run_eight_fifth_positive");
 check("separate width5 endpoint proof",eight?.type.includes("(hw : 5≤width)")&&eight.body.includes("have w5 : width=5")&&eight.body.includes("terminal.2.2.1"));
 check("scalar endpoint is same phase73",eight?.body.includes("C.getD 4 0=scalar (base+73)")&&eight.body.includes("rcases hb with rfl | rfl | rfl"));
 check("actual refinement uses exact width5 supplier",refined.body.includes("incoming hb hw predecessor y8"));
 check("source edits zero",a.source_changes===0);
 check("native and physical invocation zero",a.native_invocations===0&&a.physical_evaluations===0);
 const delta=P.delta,oldEq=P.priorSubjects.find(s=>s.module.endsWith("Terminal73ElevenOneCutFifthEquations")),curEq=P.subjects.find(s=>s.module===oldEq.module);
 check("current2c equation pin",curEq.pin.git_blob==="2c1c99950461d2ec75ff23d1c05c2c86df63490f");
 check("old7f timeout source retained",oldEq.pin.git_blob==="7f495094e38e15b99ae2fdc7a0c95225d2cf130d"&&delta.old_full_source===oldEq.text);
 check("current full source retained",delta.current_full_source===curEq.text);
 check("public run type exact",delta.old_public.type===delta.current_public.type);
 check("eight private helpers only",delta.new_private.length===8&&delta.new_private.every(r=>r.visibility==="private"));
 for(const r of P.priorApi.own){
  const q=a.own.find(q=>q.module===r.module&&q.name===r.name);
  check("old public type preserved "+r.qualified_name,!!q&&q.type===r.type);
  if(r.name!=="run_three_eight_fifth")check("other complete owned declaration unchanged "+r.qualified_name,q.full===r.full);
 }
 for(const s of P.priorSubjects)if(s.module!==oldEq.module)check("other subject bytes unchanged "+s.module,P.subjects.some(t=>t.module===s.module&&t.text===s.text));
 for(const regex of [/^import (.+)$/gm,/^set_option (.+)$/gm,/^#print axioms (.+)$/gm])check("equation scope retained "+regex.source,eq([...oldEq.text.matchAll(regex)].map(x=>x[0]),[...curEq.text.matchAll(regex)].map(x=>x[0])));
 const header=oldEq.text.slice(0,delta.old_public.span.char_start),tail=oldEq.text.slice(delta.old_public.span.char_end),added=curEq.text.slice(delta.new_private[0].span.char_start,delta.current_public.span.char_start);
 check("header unchanged",header===curEq.text.slice(0,delta.new_private[0].span.char_start));
 check("tail unchanged",tail===curEq.text.slice(delta.current_public.span.char_end));
 check("whole forward reconstruction",header+added+delta.current_public.full+tail===curEq.text);
 check("whole reverse reconstruction",header+delta.old_public.full+tail===oldEq.text);
 return {schema:"root-fourth3-independent-static-source-api-comparison-v2",status:checks.every(x=>x.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,not_performed:["Original numerical query","Physical predicate evaluation","Lean/native invocation","Accepted-source rebuild"]};
}
