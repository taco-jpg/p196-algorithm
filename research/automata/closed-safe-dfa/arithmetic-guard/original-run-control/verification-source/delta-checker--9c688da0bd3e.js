function reviewRunControlMeasuredDelta(i,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b));
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 for(const[k,v]of Object.entries(i.raw_inputs))eq("Whole identity "+k,H.textPin(v.raw),pin(v.pin));
 const V=JSON.parse(i.raw_inputs.inverse.raw);
 for(const k of ["source","driver"]){const v=V[k],old=i.raw_inputs["old_"+k].raw,cur=i.raw_inputs[k].raw;
 eq(k+" parent",v.before_utf8,old);eq(k+" current",v.after_utf8,cur);let s=old;
 for(const[j,r]of v.operations.entries()){ok(k+" region before "+j,s.slice(r.start,r.start+r.before.length)===r.before);s=s.slice(0,r.start)+r.after+s.slice(r.start+r.before.length);}
 eq(k+" whole forward",s,cur);for(let j=v.operations.length-1;j>=0;j--){const r=v.operations[j];ok(k+" region after "+j,s.slice(r.start,r.start+r.after.length)===r.after);s=s.slice(0,r.start)+r.before+s.slice(r.start+r.after.length);}eq(k+" whole reverse",s,old);}
 ok("Three source regions",V.source.operations.length===3);ok("One driver qualification",V.driver.operations.length===1);
 const declarations=s=>{const ms=[...s.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,j)=>{const text=s.slice(m.index,ms[j+1]?.index??s.indexOf("#print axioms",m.index));return{name:m[3],private:!!m[1],header:text.slice(0,text.indexOf(":=")).trim(),text};});};
 const old=declarations(i.raw_inputs.old_source.raw),cur=declarations(i.raw_inputs.source.raw);eq("All declaration names",cur.map(x=>x.name),old.map(x=>x.name));ok("Sixteen declarations",cur.length===16);
 for(const d of cur){const a=old.find(x=>x.name===d.name);eq("Header "+d.name,d.header,a.header.replace(/: Word$/u,": Agent107.FoldedTransducer.Word"));if(!["completeOutput","positive_expand_nil_iff","original_terminal_control"].includes(d.name))eq("Untouched whole declaration "+d.name,d.text,a.text);}
 const lines=s=>s.split("\n").filter(x=>/^(import |open |set_option |#print axioms)/.test(x));eq("Imports opens options audits literal",lines(i.raw_inputs.source.raw),lines(i.raw_inputs.old_source.raw));
 eq("Driver sole intended Word replacement",i.raw_inputs.driver.raw,i.raw_inputs.old_driver.raw.replace("   Word) :=\n  @N152CarrySeparation.CarrySwitchRunControl.completeOutput","   Agent107.FoldedTransducer.Word) :=\n  @N152CarrySeparation.CarrySwitchRunControl.completeOutput"));
 ok("Eight public types",cur.filter(x=>!x.private).length===8&&[...i.raw_inputs.driver.raw.matchAll(/^example :/gm)].length===8);
 ok("Three ordered audits",[...i.raw_inputs.source.raw.matchAll(/^#print axioms /gm)].length===3&&[...i.raw_inputs.driver.raw.matchAll(/^#print axioms /gm)].length===3);
 for(const[k,r]of [["Word","structure Word where\n  pairs : List Nat\n  center : Option Nat"],["terminalExtra","def terminalExtra (s : State) (c : Option Nat) : Option Nat :=\n  if s.overflow = 0 then none\n  else c.map (fun v => (v + s.low) % 10 + s.delay.toNat)"],["terminalCenter","def terminalCenter (s : State) (c : Option Nat) : Option Nat :=\n  if s.overflow = 0 then c.map (fun v => 2 * ((v + s.low) % 10))\n  else match c with\n    | none => some (2 * s.delay.toNat)\n    | some _ => none"]])ok("Exact qualified supplier "+k,i.raw_inputs.folded_defs.raw.includes(r));
 ok("Exact empty and cons expansion",i.raw_inputs.run_count.raw.includes("def expand : List Run → List Nat\n  | [] => []\n  | (a,m)::rs => List.replicate m a ++ expand rs"));
 ok("No new proof placeholders",!/(\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b)/u.test(i.raw_inputs.source.raw));
 const q=JSON.parse(i.raw_inputs.accepted_pairing.raw);ok("Actual source0 qualified",q.status==="PASS"&&q.usable_fresh_object===true&&q.original.status==="PASS"&&q.imported_type_audit.status==="PASS"&&q.imported_type_audit.public_type_count===10);
 return{schema:"P196_GUARD26_RUNCONTROL_DISTINCT_DELTA_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_or_provider_execution:0,original_endpoint_actions:0};
}
