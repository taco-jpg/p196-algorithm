function verifyFifteenReturnMetadata(){
 const sha=eval("("+load("hashSource")+")"),git=eval("("+load("gitBlobTextSource")+")");
 const canonical=eval("("+load("canonicalJsonSource")+")"),parse=eval("("+load("parseNewLeanTextSource")+")");
 const checks=[],check=(name,ok)=>{checks.push({name,ok:Boolean(ok)});if(!ok)throw Error(name);};
 const subjects=load("p9_fifteen_return_subjects"),own=load("p9_fifteen_return_own");
 const rows=load("p9_fifteen_return_rows"),whole=load("p9_fifteen_return_whole"),order=load("p9_fifteen_return_order");
 const direct=load("p9_fifteen_return_direct"),inherited=load("p9_fifteen_return_inherited");
 const accepted=load("p9_fifteen_return_accepted"),pending=load("p9_fifteen_return_pending"),bindings=load("p9_fifteen_return_bindings");
 const reg=load("registry987_object"),consumed=new Set(load("ledger621_object").consumed_source_ids);
 const rm=new Map(rows.map(x=>[x.module,x])),wm=new Map(whole.map(x=>[x.module,x])),am=new Map(reg.map(x=>[x.module,x]));
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 check("registry.count987",reg.length===987);check("ledger.count621",consumed.size===621);
 check("closure.unique",new Set(rows.map(x=>x.module)).size===rows.length);
 for(const r of rows){
  check("module.order:"+r.module,order.includes(r.module));
  for(const i of r.imports??[]){
   if(i.startsWith("P196.")){
    check("import.available:"+r.module+":"+i,rm.has(i));
    check("import.topological:"+r.module+":"+i,order.indexOf(i)<order.indexOf(r.module));
   }else check("sdk.explicit:"+r.module+":"+i,["Std","Lean"].includes(i));
  }
 }
 for(const r of whole){
  check("whole.bytes:"+r.module,bytes(r.full_source)===r.source.bytes);
  check("whole.sha256:"+r.module,sha(r.full_source)===r.source.sha256);
  check("whole.gitblob:"+r.module,git(r.full_source)===r.source.git_blob);
  check("whole.cone:"+r.module,canonical(r.source)===canonical(rm.get(r.module)?.source));
  check("whole.imports:"+r.module,canonical([...r.full_source.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)))===canonical(r.imports));
 }
 for(const r of accepted){
  const a=am.get(r.module);check("authority.present:"+r.module,!!a);
  for(const k of ["source","object","provider","destination","imports"])
   check("authority."+k+":"+r.module,canonical(r[k])===canonical(a[k]));
 }
 for(const r of pending){
  check("pending.unaccepted:"+r.module,!am.has(r.module));
  check("pending.unconsumed:"+r.module,!consumed.has(r.source.git_blob));
  check("pending.whole:"+r.module,wm.has(r.module));
  check("pending.source:"+r.module,canonical(wm.get(r.module)?.source)===canonical(r.source));
 }
 for(const d of [...own,...inherited]){
  const src=wm.get(d.module);check("contract.whole:"+d.module+":"+d.name,!!src);
  check("contract.source:"+d.module+":"+d.name,canonical(d.source)===canonical(src.source));
  check("contract.body:"+d.module+":"+d.name,src.full_source.includes(d.full_declaration.trimEnd()));
  check("contract.type:"+d.module+":"+d.name,d.full_declaration.startsWith(d.full_type));
  const id=d.declaration_identity;
  check("contract.bytes:"+d.module+":"+d.name,bytes(d.full_declaration)===id.bytes);
  check("contract.sha256:"+d.module+":"+d.name,sha(d.full_declaration)===id.sha256);
  check("contract.gitblob:"+d.module+":"+d.name,git(d.full_declaration)===id.git_blob);
 }
 for(const d of direct){
  check("direct.body:"+d.module+":"+d.name,wm.get(d.module)?.full_source.includes(d.full_declaration.trimEnd()));
  check("direct.retained:"+d.module+":"+d.name,inherited.some(x=>x.module===d.module&&x.name===d.name&&x.full_declaration===d.full_declaration));
  check("direct.source:"+d.module+":"+d.name,canonical(d.source)===canonical(rm.get(d.module)?.source));
 }
 for(const b of bindings){
  check("alias.binding:"+b.alias,wm.get(b.binding_module)?.full_source.includes(b.full_binding));
  check("alias.binding_pin:"+b.alias,canonical(b.binding_source)===canonical(rm.get(b.binding_module)?.source));
  check("alias.target:"+b.alias,wm.get(b.target_module)?.full_source.includes(b.target.full_declaration.trimEnd()));
  check("alias.target_pin:"+b.alias,canonical(b.target.source)===canonical(rm.get(b.target_module)?.source));
  check("alias.qualified:"+b.alias,b.target.qualified_name===b.target_qualified_name);
 }
 for(const s of subjects){
  const ds=own.filter(x=>x.module===s.module);
  check("subject.whole:"+s.module,wm.get(s.module).full_source===s.full_source);
  check("subject.headers:"+s.module,canonical(parse(s.full_source,s.module,s.source))===canonical(ds));
  check("subject.audits:"+s.module,canonical([...s.full_source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]))===canonical(s.literal_ordered_audits));
  for(const q of s.audits)check("audit.own:"+q,ds.some(d=>d.qualified_name===q));
  check("subject.no_proof_holes:"+s.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.full_source));
 }
 const names=load("p9_fifteen_return_names"),raw=subjects[1].full_source,pure=subjects[0].full_source;
 const oldBits=names.oldBits.split(" "),newBits=names.newBits.split(" ");
 check("witness.old53",oldBits.length===53&&new Set(oldBits).size===53);
 check("witness.new7",newBits.length===7&&new Set(newBits).size===7);
 check("witness.total60",new Set([...oldBits,...newBits]).size===60);
 check("witness.full_prior53",raw.includes(names.prior+".ActualProfile width rows base "+names.oldArgs));
 check("witness.full_current60",raw.includes("("+names.oldBits+" "+names.newBits+" : Fin 2)"));
 check("width.internal_prior9",raw.includes("have hw6 : 6≤width := by have hw:=full.width_nine; omega"));
 check("crop.actual11",raw.includes("width rows hc base hb 11 (by decide) 6 (by decide) hw6 6 (by decide)"));
 check("crop.actual12",raw.includes("width rows hc base hb 12 (by decide) 6 (by decide) hw6 5 (by decide)"));
 check("same.old11_fresh_read_join",raw.includes("new11cut.trans full.prior.late.kcut.symm"));
 check("same12.take5_then6",raw.includes("good.source_case")&&raw.includes("take_succ_getD _ 5 (by rw [len12]; omega)"));
 check("same12.own_cut_link",raw.includes("highCarryAt (Q rows base 12) (scalarCarry (base+12)) 5=(U+M12.val)/10"));
 check("same13.own_cut_link",raw.includes("link13 : K13.val=(V13.val+A13.val)/10"));
 check("accepted13.full_profile",raw.includes("Terminal13LowFifth.caps_phase13_low_fifth_profile")&&raw.includes("future := future"));
 check("accepted13.unchanged_caller",raw.includes("width rows hc base hb hw5 (1 : Fin 2) q11three"));
 for(const [bit,phase,depth] of [["M12",12,6],["K13",13,4],["A13",13,5],["B14",14,5],["C15",15,5],["D16",16,5],["E17",17,4]]){
  check("actual.cut:"+bit,raw.includes(bit+"cut : "+bit+".val=highCarryAt (Q rows base "+phase+") (scalarCarry (base+"+phase+")) "+depth));
 }
 check("full.future_rows14_17",raw.includes("((Q rows base 14).take 5) ((Q rows base 15).take 5)")&&raw.includes("((Q rows base 16).take 5) ((Q rows base 17).take 4)"));
 check("scope.no_new_classifier",!/#eval|native_decide|decide \+kernel|set_option maxRecDepth 100000/.test(pure+raw));
 check("scope.no_new_runtime",!/[#]eval|IO\.|System\.cmd/.test(pure+raw));
 check("tail.three_cases",pure.includes("(b=0 ∧ c=1 ∧ z=10+i)")&&pure.includes("(b=1 ∧ c=0 ∧ z=12+i)")&&pure.includes("(b=1 ∧ c=1 ∧ z=14+i)"));
 check("ports.correlated_middle",pure.includes("z=14 ∧ u=9 ∧ K=1 ∧ V=12+m ∧ A+m=1"));
 check("ports.high13_conditional",raw.includes("(high13 : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4=1)"));
 check("audits.count14",subjects.reduce((n,s)=>n+s.audits.length,0)===14);
 const previous=load("p9_fifteen_eighth_api_object");
 for(const w of previous.whole_sources){
  check("parent.whole_preserved:"+w.module,wm.get(w.module).full_source===w.full_source);
  check("parent.identity_preserved:"+w.module,canonical(wm.get(w.module).source)===canonical(w.source));
 }
 return checks;
}
