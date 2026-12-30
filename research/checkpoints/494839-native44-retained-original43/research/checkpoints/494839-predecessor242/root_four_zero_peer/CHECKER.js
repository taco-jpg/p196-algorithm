function checkRootFifthFourZero(input,H){
 const checks=[];const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const api=input.api, sources=api.whole_sources;
 const byPin=new Map(sources.map(s=>[s.pin.git_blob,s]));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const s of sources){
  ck("source-pin:"+s.module,eq(H.pin(s.source_text),s.pin));
  ck("source-path:"+s.module,s.path.endsWith(s.module.replaceAll(".","/")+".lean.txt"));
 }
 for(const [role,rs] of [["own",api.own],["called",api.called]])for(const r of rs){
   const id=role+":"+r.module+":"+r.name,s=byPin.get(r.source.git_blob);
   ck(id+":source",!!s&&eq(s.pin,r.source));ck(id+":path",!!s&&r.source_file===s.path);
   ck(id+":reconstruct",r.type+r.separator+r.body===r.full);
   for(const f of ["full","type","body"])ck(id+":"+f+"-pin",eq(H.pin(r[f]),r[f+"_pin"]));
   const sp=r.span,bs=sp.byte_start??sp.start_byte,be=sp.byte_end??sp.end_byte;
   const bytes=H.utf8(s.source_text);
   ck(id+":span-range",Number.isInteger(bs)&&Number.isInteger(be)&&0<=bs&&bs<be&&be<=bytes.length);
   ck(id+":span-bytes",eq(Array.from(bytes.slice(bs,be)),Array.from(H.utf8(r.full))));
   if(sp.char_start!==undefined)ck(id+":span-chars",s.source_text.slice(sp.char_start,sp.char_end)===r.full);
   ck(id+":name",new RegExp("\\b(?:theorem|def|structure|inductive)\\s+"+r.name+"\\b").test(r.full));
 }
 for(const [k,n] of [["own",12],["called",25],["whole_sources",13],["prints",10]])ck("counts:"+k,api[k].length===n&&api.counts[k]===n);
 const algebra=byPin.get("8a336e3b7efea6ded14945a37d859e57dc1651b4").source_text;
 const transport=byPin.get("d6e47584bb97421dbcefe195ae0e0584a7d41352").source_text;
 const actual=byPin.get("cd1673b96f7ff283d0666976ece62e3cb138a5d9").source_text;
 for(const [name,t] of [["algebra",algebra],["transport",transport],["actual",actual]]){
  ck(name+":no-holes",!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(t.replace(/^#print axioms .+$/gm,"")));
  ck(name+":options",["autoImplicit false","Elab.async false","maxHeartbeats 8000000","maxRecDepth 10000"].every(x=>t.includes("set_option "+x)));
 }
 for(const p of api.prints){const s=sources.find(s=>s.module===p.module);ck("print:"+p.qualified_name,s.source_text.includes(p.command));ck("print-decl:"+p.qualified_name,api.own.some(r=>r.qualified_name===p.qualified_name));}
 const own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 for(const t of ["step 76 [1,2,0,4,4,0] a=[3,2,4,8,4]","step 77 [3,2,4,8,4] b=[7,4,8,16,8+b]","[8,11,12,15,(9+b)%10+6+(8+b+c)/10]","0=((9+b)%10+6+(8+b+c)/10+e)/10","[3,2,4,8,4,v%10+(v+a)/10]","1=(v%10+(v+a)/10+b)/10","v=9 ∨ v=18","(10≤v ∧ v≤17)"])ck("algebra-binding:"+t,algebra.includes(t));
 for(const t of ["(hw : 6≤width)","(hw : 7≤width)","(scalarCarry (base+79)) 4=0","(scalarCarry (base+77)) 5=1","76 (by decide) (by decide) 6","77 (by decide) (by decide) 5","78 (by decide) (by decide) 5","76 (by decide) (by decide) 7","77 (by decide) (by decide) 6","highCarryAt_eq (rows.getD (base+79) []) (scalarCarry (base+79)) 4","highCarryAt_eq (rows.getD (base+77) []) (scalarCarry (base+77)) 5","List.all_eq_true.mp bound76 v member","zero_seventh_gate v a b vb f76.1 f77.1 rec77","zero_return_gate b c e f77.1 f78.1 be rec4"])ck("transport-binding:"+t,transport.includes(t));
 for(const t of ["(hw : 7≤width)","(hc : capsB width rows=true)","(hb : base=0 ∨ base=80 ∨ base=160)","take 5=[3,2,4,8,4]","take 4=[3,2,4,8]","simpa only [List.take_take] using h","Terminal77FourReturnRefined.caps_phase77_four_eight_inlet_zero","width rows hc base hb (by omega) prefix4","width rows hc base hb hw hentry required"])ck("actual-binding:"+t,actual.includes(t));
 ck("late-caller",called("caps_late_partial_edge").type.includes("(s : Nat) (hs0 : 53≤s) (hs1 : s≤78)"));
 ck("forward-caller",called("partial_edge_forward").type.includes("c ≤ 1 ∧ dst = (partialRaw s src c).drop (advance s)"));
 ck("boundary-modulo",called("caps_phase79_partial_edge").type.includes("((rows.getD ((b+80)%240) []).take k)"));
 ck("high-recurrence",called("highCarryAt_eq").type.includes("(q.getD i 0 + highCarryAt q c (i + 1)) / 10"));
 ck("required-supplier",called("caps_phase77_four_eight_inlet_zero").source.git_blob==="95d4c6527978215c6d5a98864b41b69f5c8384c4");
 ck("required-same-cut",called("caps_phase77_four_eight_inlet_zero").type.includes("actualInlet rows base 79 4=0"));
 ck("required-definitional-norm",called("actualInlet").body.includes("(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2")&&called("highCarryAt").body.includes("(norm (q.drop i).reverse c).2"));
 const priorMap=new Map(input.prior.called.map(r=>[r.module+":"+r.name,r]));
 for(const r of api.called){const o=priorMap.get(r.module+":"+r.name);ck("retained-caller:"+r.module+":"+r.name,!!o&&o.full===r.full&&eq(o.source,r.source));}
 const ns=input.native,fs=ns.files;for(const f of fs)ck("native-file:"+f.path,eq(H.pin(f.text),f.pin));
 for(const [folder,pin,prints,time,objectBytes,objectHash] of [
 ["four_zero_algebra_8a336e","8a336e3b7efea6ded14945a37d859e57dc1651b4",7,4.49628,837176,"76c505cb585340c520f978ed8a07b91bcbfa1e855b88b2d6f7f1e1d4cdf620e6"],
 ["four_zero_transport_d6e475","d6e47584bb97421dbcefe195ae0e0584a7d41352",2,1.081449,282816,"9f58df75513adf6dff1ac3d8094f6caa3d18cf69e1dea2a342af6c044b9e9023"]]){
  const get=n=>fs.find(f=>f.path.endsWith("/"+folder+"/"+n)),r=JSON.parse(get("RECEIPT.json").text),out=get("STDOUT.txt").text,err=get("STDERR.txt").text,src=byPin.get(pin);
  ck(folder+":source-bytes",get("SOURCE.lean.txt").text===src.source_text&&r.source_git_blob===pin&&r.source_sha256===src.pin.sha256&&r.source_bytes===src.pin.bytes);
  ck(folder+":single-pass",r.status==="PASS"&&r.exit_code===0&&r.original_invocations===1);
  ck(folder+":limits",r.timeout_seconds===1200&&r.address_space_bytes===6442450944);
  ck(folder+":elapsed",r.elapsed_seconds===time);ck(folder+":object",r.object_bytes===objectBytes&&r.object_sha256===objectHash);
  ck(folder+":stdout",r.stdout_sha256===H.pin(out).sha256&&r.axiom_prints===prints);
  ck(folder+":stderr",err===""&&r.stderr_sha256===H.pin(err).sha256);
  const audits=[...out.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
  ck(folder+":audit-count",audits.length===prints);
  for(const a of audits){ck(folder+":audit-selector:"+a[1],api.prints.some(p=>p.module===src.module&&p.qualified_name===a[1]));ck(folder+":clean:"+a[1],a[2].split(",").map(x=>x.trim()).every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));}
 }
 ck("native:no-replay",ns.new_invocations===0);ck("actual:pending",ns.actual.git_blob==="cd1673b96f7ff283d0666976ece62e3cb138a5d9"&&ns.actual_status==="SOURCE_ONLY_NOT_INVOKED_HELD_ACTUAL_CONE");
 for(const f of input.argument.findings)ck("math:"+f.id,f.result==="PASS");
 return{schema:"P196_CP242_FOUR_ZERO_INDEPENDENT_STATIC_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"FAIL",summary:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},scope:"Whole source/API/retained native receipts and semantic caller review only; no query, mathematical predicate, native, original endpoint, or raw object action.",checks};
}