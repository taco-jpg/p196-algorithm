function checkFifteenZero(H,source,api,map,previous,inverse,draft) {
 const checks=[];
 const add=(id,ok,details)=>{checks.push({id,pass:!!ok,details});if(!ok)throw Error(id);};
 const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 add("subject.pin",pinEq(H.pin(source.text),source.pin));
 add("own.count",api.own.length===18);
 add("called.count",api.called.length===204);
 add("whole.count",api.whole_sources.length===35);
 add("prints.count",api.prints.length===14);
 for(const s of api.whole_sources){
  const src=map[s.module]; const t=src?.text??src?.source_text;
  add("source.present:"+s.module,typeof t==="string");
  add("source.pin:"+s.module,pinEq(H.pin(t),s.pin));
 }
 for(const r of [...api.own,...api.called]){
  const src=map[r.module],t=src.text??src.source_text,b=H.utf8(t);
  const start=r.span.byte_start??r.span.start_byte,end=r.span.byte_end??r.span.end_byte;
  const expected=H.utf8(r.full),span=b.slice(start,end);
  const id=r.module+"."+r.name;
  add("decl.interval:"+id,span.length===expected.length&&span.every((v,i)=>v===expected[i]));
  add("decl.source:"+id,pinEq(H.pin(t),r.source));
  add("decl.full:"+id,pinEq(H.pin(r.full),r.full_pin));
  add("decl.type:"+id,pinEq(H.pin(r.type),r.type_pin));
  add("decl.body:"+id,pinEq(H.pin(r.body),r.body_pin));
  add("decl.reconstruction:"+id,r.type+r.separator+r.body===r.full);
 }
 const prior=[...previous.own,...previous.called];
 api.called.forEach((r,i)=>add("inherited.record.exact:"+i,JSON.stringify(r)===JSON.stringify(prior[i])));
 const names=api.own.map(x=>x.name);
 for(const p of api.prints)add("print.owned:"+p.name,names.includes(p.name.split(".").at(-1))&&source.text.includes(p.command));
 add("import.exact",source.text.match(/^import .+$/gm).join("\n")==="import P196.W20ScalarT240.Terminal73FifteenSurvivorsClosed");
 add("no.untrusted.proof",!/^\s*(?:axiom|sorry|admit|unsafe)\b/m.test(source.text)&&!source.text.includes("native_decide"));
 add("projection.where",api.own[0].separator===" where\n"&&!api.own[0].type.includes("loA :="));
 add("projection.seven.fields",["loA","hiA","loB","hiB","loC","hiC","prevB"].every(f=>api.own[0].body.includes(f+" := s."+f)));
 add("trap.exact.local.reuse",api.own.find(r=>r.name==="outgoing_run_no_nine_trap").body.includes("Terminal73IncomingTrap.column_trap"));
 add("trap.same.terminal",api.own.find(r=>r.name==="outgoing_run_no_nine_trap").body.includes("rcases terminal with ⟨_laEnd,_haEnd,lbEnd,hbEnd,_rest⟩"));
 add("actual.width6",api.direct_contract.includes("(hw : 6≤width)"));
 add("actual.same.carry",api.direct_contract.includes("highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 5"));
 add("actual.reversed.carry75",api.direct_contract.includes("highCarryAt (rows.getD (b+75) []) (scalarCarry (b+75)) 5=0"));
 add("actual.incoming.ordinary.cell",api.own.find(r=>r.name==="incoming_run_fifteen_thirteen_fifth_band").body.includes("columns 5 (by decide) (by omega)"));
 add("actual.modulo240",api.own.find(r=>r.name==="caps_phase76_1202_inlets").body.includes("(rows.getD ((b+80)%240) []).take 2"));
 add("actual.inlet.77.79",api.own.find(r=>r.name==="caps_phase76_1202_inlets").type.includes("b+77")&&api.own.find(r=>r.name==="caps_phase76_1202_inlets").type.includes("b+79"));
 add("fifth.symbolic.range",api.own.find(r=>r.name==="two_fifth_arithmetic").type.includes("(d=7 ∨ d=9 ∨ d=16)"));
 add("no.finite.graph.input",!source.text.includes("Certificate")&&!source.text.includes("forestStepClaim"));
 let f=draft.text;
 for(const op of inverse.operations){add("inverse.old.region",f.slice(op.old_char_start,op.old_char_start+op.old_text.length)===op.old_text);f=f.slice(0,op.old_char_start)+op.new_text+f.slice(op.old_char_start+op.old_text.length);}
 add("inverse.forward.whole",f===source.text);
 let r=source.text;
 for(const op of inverse.operations.slice().reverse()){add("inverse.new.region",r.slice(op.new_char_start,op.new_char_start+op.new_text.length)===op.new_text);r=r.slice(0,op.new_char_start)+op.old_text+r.slice(op.new_char_start+op.new_text.length);}
 add("inverse.reverse.whole",r===draft.text);
 return {schema:"p196-fifteen-zero-author-static-comparison-v1",status:"PASS",passed:checks.length,failed:0,checks,
 scope:"Source identities, complete declaration/type/body spans, exact inherited record preservation, interface guards and source-only bookkeeping. No Lean, finite proposition, physical predicate, query or native execution."};
}