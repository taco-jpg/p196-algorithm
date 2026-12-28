function checkRootSixSixth(input,H){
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
 for(const [k,n] of [["own",11],["called",15],["whole_sources",9],["prints",4]])ck("counts:"+k,api[k].length===n&&api.counts[k]===n);
 const core=byPin.get("753a41f9621bd75f38e04cc28cf24977840c6130").source_text;
 const actual=byPin.get("12d93f63fbeb431e785134f745d88e78665ba25d").source_text;
 for(const [name,t] of [["core",core],["actual",actual]]){
  ck(name+":no-holes",!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe)\b/.test(t.replace(/^#print axioms .+$/gm,"")));
  ck(name+":options",["autoImplicit false","Elab.async false","maxHeartbeats 8000000","maxRecDepth 10000"].every(x=>t.includes("set_option "+x)));
 }
 for(const p of api.prints){const s=sources.find(s=>s.module===p.module);ck("print:"+p.qualified_name,s.source_text.includes(p.command));ck("print-decl:"+p.qualified_name,api.own.some(r=>r.qualified_name===p.qualified_name));}
 const own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 ck("exact-values",own("SixthValues").body.trim()==="a=0 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=7 ∨ a=8");
 ck("sharp-type",own("fifth_six_selection").type.includes("h=0 ∧ b=12 ∧ c=11 ∧ t=3+w"));
 ck("sharp-seven",own("fifth_six_selection").body.includes("p4 | p5 | p60 | p61 | p7 | p80 | p81"));
 for(const t of ["D.getD 5 0=8 ∨ D.getD 5 0=9 ∨ D.getD 5 0=17 ∨ D.getD 5 0=18","D.getD 5 0=0 ∨ D.getD 5 0=1 ∨ D.getD 5 0=10"])ck("core-late:"+t,own("run_six_sixth_cover").type.includes(t));
 for(const t of ["have col4 : Column (s 4) (s 5)","have col5 : Column (s 5) (s 6)","have lowA5 : (s 5).loA=0","have lowB5 : (s 5).loB=1","have lowC5 : (s 5).loC=1","(12+(s 5).hiB)%10","bd6.2.1 bd6.2.2.2.1","bd6.2.2.2.2.2.1","upper eb hb5 ec hc5 sel.2.2.2 et late3 late4"])ck("core:"+t,core.includes(t));
 ck("cases",own("forbidden_sixth_arithmetic").type.includes("(bad : a=1 ∨ a=6 ∨ a=9)"));
 for(const t of ["b=2+h","v=0","c=5+h","t=11+2*h+w","b=12+h","v=1","c=6+h","t=13+2*h+w","h=0","b=18","c=12","t=5+w"])ck("case-proof:"+t,own("forbidden_sixth_arithmetic").body.includes(t));
 ck("Run-order",called("Run").body.includes("(∀ i, i ≤ width → Bounded (trace i)) ∧\n  ∀ i, i < width →"));
 ck("Bounded-order",called("Bounded").body.includes("s.loC ≤ 1 ∧ s.hiC ≤ 1"));
 for(const t of ["(hw : 6≤width)","(hc : capsB width rows=true)","(hb : base=0 ∨ base=80 ∨ base=160)","let A := rows.getD (base+73) []","let B := rows.getD (base+74) []","let C := rows.getD (base+75) []","let D := rows.getD (base+76) []","let s := actualState base A B C D","Run base width A B C D s","width rows hc base hb (by omega) hz four","width rows hc base hb (by omega) hz (Or.inr four)","bound5.2.2.2.2.2.1","D.length=width","take_succ_getD D 4","take_succ_getD D 5","width rows hc base hb hw (D.getD 4 0) (D.getD 5 0) dh entry6","base width A B C D s run hw six sharp late.1 late.2"])ck("actual:"+t,actual.includes(t));
 ck("late-pin",called("caps_phase76_1204_three_four_sixth_cover").source.git_blob==="cc499f38a8711a6da451a3efbb545614a1786273");
 ck("late-premise",called("caps_phase76_1204_three_four_sixth_cover").type.includes("(hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,d,w])"));
 ck("sharp-actual-state",called("caps_third11_eight_fifth_sharp").type.includes("let s := actualState b A B C D"));
 ck("one-cut-prefix",called("caps_third11_three_eight_one_cut").type.includes("(rows.getD (b+76) []).take 4=[1,2,0,4]"));
 const ns=input.native,files=ns.files,receipt=JSON.parse(files.find(f=>f.path.endsWith("RECEIPT.json")).text);
 for(const f of files)ck("native-pin:"+f.path,eq(H.pin(f.text),f.pin));
 ck("native-source",files.find(f=>f.path.endsWith("SOURCE.lean.txt")).text===core);
 const stdout=files.find(f=>f.path.endsWith("STDOUT.txt")).text,stderr=files.find(f=>f.path.endsWith("STDERR.txt")).text;
 ck("receipt-source",receipt.source_git_blob==="753a41f9621bd75f38e04cc28cf24977840c6130"&&receipt.source_sha256===H.pin(core).sha256);
 ck("native-pass",receipt.status==="PASS"&&receipt.exit_code===0&&receipt.original_invocations===1);
 ck("native-time",receipt.elapsed_seconds===13.208239&&receipt.timeout_seconds===1200);
 ck("native-memory",receipt.address_space_bytes===6442450944);
 ck("native-stdout",receipt.stdout_sha256===H.pin(stdout).sha256&&receipt.axiom_prints===3);
 ck("native-stderr",stderr===""&&receipt.stderr_sha256===H.pin(stderr).sha256);
 ck("native-object",receipt.object_bytes===1494224&&receipt.object_sha256==="d7d656fdf21fe5e0715710f13c455e4a5e04776347772abb60630523323e0df5");
 const lines=stdout.trim().split("\n");ck("native-three-lines",lines.length===3);
 for(const name of ["fifth_six_selection","forbidden_sixth_arithmetic","run_six_sixth_cover"])ck("native-audit:"+name,lines.filter(l=>l.startsWith("'W20ScalarT240.Terminal73ElevenSixSixth."+name+"' depends on axioms: [")).length===1);
 ck("native-clean",lines.every(l=>{const m=l.match(/\[([^\]]*)\]$/);return m&&m[1].split(", ").every(a=>["propext","Classical.choice","Quot.sound"].includes(a));}));
 ck("actual-pending",ns.actual_status==="NOT_INVOKED_HELD_ACTUAL_CONE"&&ns.new_invocations===0);
 for(const f of input.argument.findings)ck("math:"+f.id,f.result==="PASS");
 return {schema:"P196_CP241_SIX_SIXTH_INDEPENDENT_STATIC_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"FAIL",summary:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},scope:"Exact source/API/caller/native-receipt checks only; no mathematical predicate, query, or native execution.",checks};
}
