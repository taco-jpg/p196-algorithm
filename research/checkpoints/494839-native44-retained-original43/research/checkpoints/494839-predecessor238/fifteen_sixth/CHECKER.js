function checkFifteenSixth(api,extract,H,draft,coreOrder){
 const checks=[];const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail?{detail}:{})});};
 const sources=new Map(api.whole_sources.map(s=>[s.module,s]));
 const ownModules=[...new Set(api.own.map(r=>r.module))];
 check("counts/own",api.own.length===14);check("counts/called",api.called.length===176);
 check("counts/whole",api.whole_sources.length===30);check("counts/prints",api.prints.length===8);
 check("sources/unique",sources.size===api.whole_sources.length);
 for(const s of api.whole_sources){
  const p=H.pin(s.source_text);check("source/"+s.module+"/identity",JSON.stringify(p)===JSON.stringify(s.pin));
  check("source/"+s.module+"/path",typeof s.path==="string"&&s.path.endsWith(".lean.txt"));
 }
 for(const r of [...api.own,...api.called]){
  const s=sources.get(r.module),id=r.module+"."+r.name;
  check(id+"/supplier",!!s&&r.source.git_blob===s.pin.git_blob&&r.source_file===s.path);
  check(id+"/reconstruction",r.type+r.separator+r.body===r.full);
  check(id+"/full-pin",JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  check(id+"/type-pin",JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  check(id+"/body-pin",JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
  if(s){const q=r.span,start=q.byte_start??q.start_byte,end=q.byte_end??q.end_byte;
   check(id+"/utf8-span",Array.from(H.utf8(s.source_text).slice(start,end)).join(",")===Array.from(H.utf8(r.full)).join(","));
   check(id+"/char-span",s.source_text.slice(q.char_start,q.char_end)===r.full);
  }
 }
 for(const mod of ownModules){
  const s=sources.get(mod),records=extract(s.source_text,s.module,s.pin,s.path,H);
  const expected=api.own.filter(r=>r.module===mod);
  check(mod+"/declarations",JSON.stringify(records)===JSON.stringify(expected));
  check(mod+"/clean",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(s.source_text));
  check(mod+"/options",s.source_text.includes("set_option autoImplicit false")&&s.source_text.includes("set_option Elab.async false"));
  const actual=[...s.source_text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const listed=api.prints.filter(p=>p.module===mod).map(p=>p.selector);
  check(mod+"/prints",JSON.stringify(actual)===JSON.stringify(listed));
 }
 const own=n=>api.own.find(r=>r.name===n),called=(m,n)=>api.called.find(r=>r.module.endsWith("."+m)&&r.name===n);
 check("width/incoming7",own("incoming_run_thirteen_fifteen_sixth_lower").type.includes("(hw : 7≤width)"));
 check("width/outgoing6",own("outgoing_run_fifth15_zero_sixth").type.includes("(hw : 6≤width)"));
 check("width/late6",own("caps_phase76_12041_sixth_excluded").type.includes("(hw : 6≤width)"));
 check("width/actual7",own("caps_third15_fifth15_inlet_one").type.includes("(hw : 7≤width)"));
 check("same-word/actual-runs",own("caps_third15_fifth15_inlet_one").body.includes("Run base width U V A si")&&own("caps_third15_fifth15_inlet_one").body.includes("Run base width A B C D so"));
 check("same-word/sixth",own("caps_third15_fifth15_inlet_one").body.includes("have lower : 8≤A.getD 5 0"));
 check("same-carry/cut5",own("caps_third15_fifth15_inlet_one").type.includes("highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 5=1"));
 check("incoming/column6",own("incoming_run_thirteen_fifteen_sixth_lower").body.includes("Column (s 6) (s 7)")&&own("incoming_run_thirteen_fifteen_sixth_lower").body.includes("(C.getD 5 0)"));
 check("incoming/accessor",own("incoming_run_thirteen_fifteen_sixth_lower").body.includes("have columns := hr.2.2.2.2.2.2.2.2.2\n"));
 check("outgoing/dual-cut6",own("outgoing_run_fifth15_zero_sixth").body.includes("base width A B C D s hr 6"));
 check("outgoing/exact-three-values",own("outgoing_run_fifth15_zero_sixth").type.includes("D.getD 5 0=4 ∨ D.getD 5 0=5 ∨ D.getD 5 0=6"));
 check("late/entry",own("caps_phase76_12041_sixth_excluded").type.includes("take 6=[1,2,0,4,1,w]"));
 check("late/crop76",own("caps_phase76_12041_sixth_excluded").body.includes("take 5=\n      step 76"));
 check("late/three-steps",[76,77,78].every(t=>own("caps_phase76_12041_sixth_excluded").body.includes("one_sixth_step"+t)));
 check("late/final-prefix",own("caps_phase76_12041_sixth_excluded").body.includes("take 5=[8,11,12,9,2*w-6+c77]"));
 check("late/actual-required",own("caps_phase76_12041_sixth_excluded").body.includes("(scalarCarry (base+79)) 3=1 := late.2.2.1"));
 check("late/no-shared-free-carry",["let c76 := actualInlet rows base 76 6","let c77 := actualInlet rows base 77 5","let c78 := actualInlet rows base 78 5","let c79 := actualInlet rows base 79 5"].every(x=>own("caps_phase76_12041_sixth_excluded").body.includes(x)));
 check("called/incoming-run",!!called("Terminal73WholeIncomingDefs","Run"));
 check("called/outgoing-run",!!called("Terminal73WholeSuffixDefs","Run"));
 check("called/actual-incoming",!!called("Terminal73WholeIncomingActual","caps_run"));
 check("called/actual-outgoing",!!called("Terminal73WholeSuffixActual","caps_run"));
 check("called/dual-trap",!!called("Terminal73OutgoingDualTrap","outgoing_run_no_dual_trap"));
 check("called/current-six-late",called("Terminal77FourReturnRefined","caps_phase76_zero_four_fifth_six_cover")?.source.git_blob==="95d4c6527978215c6d5a98864b41b69f5c8384c4");
 check("called/required-low-return",called("Terminal77FourFourthClosed","caps_phase76_zero_four_fifth_refined")?.source.git_blob==="0dc49023e094711d7e391b5bf6a09c56eb06b547");
 check("current/core93b",sources.get("P196.W20ScalarT240.Terminal73FifteenFifthCore")?.pin.git_blob==="93b86d5a495fd8c4793d4d3f244521c3e7e51230");
 check("current/dual8c2ca",sources.get("P196.W20ScalarT240.Terminal73IncomingDualTrap")?.pin.git_blob==="8c2ca55826102efcba55537fe36fb6c85c85d5cb");
 check("core-cone/counts",coreOrder.length===8&&coreOrder.filter(x=>x.subject).length===1);
 check("core-cone/no-actual",coreOrder.every(x=>!x.module.endsWith("Actual")));
 check("draft/old-pin",H.pin(draft.old_full_source).git_blob===draft.old.git_blob);
 check("draft/current-pin",H.pin(draft.current_full_source).git_blob===draft.current.git_blob);
 const oldLine="  have columns := hr.2.2.2.2.2.2.2.2.2.2\n",newLine="  have columns := hr.2.2.2.2.2.2.2.2.2\n";
 check("draft/forward",draft.old_full_source.replace(oldLine,newLine)===draft.current_full_source);
 check("draft/reverse",draft.current_full_source.replace(newLine,oldLine)===draft.old_full_source);
 return {schema:"fifteen-sixth-static-comparison-v1",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Source/API/byte/direct-caller checks only; no arithmetic predicate, graph, query or native invocation."};
}