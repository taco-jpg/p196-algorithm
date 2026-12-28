function checkRootSixRefined(input,H){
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

 for(const [k,n] of [["own",16],["called",34],["whole_sources",19],["prints",12]])ck("counts:"+k,api[k].length===n&&api.counts[k]===n);
 const subjects=sources.filter(s=>s.role==="SUBJECT");
 for(const s of subjects){
  ck("no-proof-hole:"+s.module,!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe)\b/.test(s.source_text.replace(/^#print axioms .+$/gm,"")));
  for(const op of ["autoImplicit false","Elab.async false","maxHeartbeats 8000000","maxRecDepth 10000"])ck("options:"+s.module+":"+op,s.source_text.includes("set_option "+op));
 }
 for(const p of api.prints){const s=sources.find(s=>s.module===p.module);ck("print:"+p.qualified_name,s.source_text.includes(p.command));ck("print-name:"+p.qualified_name,api.own.some(r=>r.qualified_name===p.qualified_name));}
 const own=n=>api.own.find(r=>r.name===n),called=q=>api.called.find(r=>r.qualified_name===q);
 const inc=byPin.get("a6f10bf8bd3bd999a01701c4e6e13f314a04fa6a").source_text;
 const out=byPin.get("56cc53f01a411ab978423b1fdc8078508bc37244").source_text;
 const actual=byPin.get("27e71e09cb6621359bdd14f53b3e942cfc8640a1").source_text;
 for(const t of ["B.getD 5 0=1 ∨ B.getD 5 0=10","(hw : 7≤width)","(s 7).hiC=1","(hw : 8≤width)","C.getD 6 0≤13","Terminal73IncomingDualTrap.DualTrap (s 7)","⟨low7,entry.2.2.2,zeroH,prev⟩","base width A B C s whole 7 (by decide) hw trap","have col7 : Column (s 7) (s 8)","_ ≤ 9+4 := Nat.add_le_add digit previous"])ck("incoming:"+t,inc.includes(t));
 for(const t of ["h=1 ∧ b=9 ∧ j=1 ∧ c=3 ∧ w=1","(hw : 7≤width)","(upper : A.getD 6 0≤13)","have col6 : Column (s 6) (s 7)","have lowA6 : (s 6).loA=0","have lowB6 : (s 6).loB=1","have previous6 : (s 6).prevB=0","bd7.2.1 bd7.2.2.2.1","bd7.2.2.2.2.2.1 eA eB eJ eC eW"])ck("outgoing:"+t,out.includes(t));
 const inState=called("W20ScalarT240.Terminal73WholeIncoming.actualState");
 ck("incoming-shared-cut-shift",inState.body.includes("hiC := highCarryAt C (scalarCarry (base+73)) (i-1)"));
 const noTrap=called("W20ScalarT240.Terminal73IncomingDualTrap.run_no_dual_trap");
 ck("dual-current-pin",noTrap.source.git_blob==="8c2ca55826102efcba55537fe36fb6c85c85d5cb");
 ck("dual-includes-endpoint",noTrap.type.includes("(hiw : i ≤ width)"));
 ck("exact-refined-values",own("RefinedSixthValues").body.trim()==="a=0 ∨ a=2 ∨ a=3 ∨ a=5 ∨ a=7 ∨ a=8");
 for(const t of ["(hw : 8≤width)","let U := rows.getD (base+71) []","let V := rows.getD (base+72) []","let A := rows.getD (base+73) []","let si := Terminal73WholeIncoming.actualState base U V A","Terminal73WholeIncoming.Run base width U V A si","V.getD 3 0=3 ∨ V.getD 3 0=12","base width U V A si run (by omega) predecessor four six zero","base width U V A si run hw predecessor four six nextFour","let B := rows.getD (base+74) []","let C := rows.getD (base+75) []","let D := rows.getD (base+76) []","let s := actualState base A B C D","width rows hc base hb hw hz four six).2 nextFour","D.length=width","take_succ_getD D 4","take_succ_getD D 5","(D.getD 4 0) (D.getD 5 0) dh entry6","base width A B C D s run (by omega) six nextFour sharp late.1 late.2 upper","highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 6=1"])ck("actual:"+t,actual.includes(t));
 for(const f of input.native.files)ck("native-pin:"+f.path,eq(H.pin(f.text),f.pin));
 for(const item of [
  {dir:"six_incoming_a6f10b",pin:"a6f10bf8bd3bd999a01701c4e6e13f314a04fa6a",time:10.47064,prints:6,bytes:1366704},
  {dir:"six_four_56cc53",pin:"56cc53f01a411ab978423b1fdc8078508bc37244",time:32.579817,prints:3,bytes:1985976}]){
  const fs=input.native.files.filter(f=>f.path.includes("/"+item.dir+"/")),file=n=>fs.find(f=>f.path.endsWith("/"+n)),r=JSON.parse(file("RECEIPT.json").text),so=file("STDOUT.txt").text,se=file("STDERR.txt").text;
  ck("native-source:"+item.dir,file("SOURCE.lean.txt").text===byPin.get(item.pin).source_text&&r.source_git_blob===item.pin&&r.source_sha256===byPin.get(item.pin).pin.sha256);
  ck("native-outcome:"+item.dir,r.status==="PASS"&&r.exit_code===0&&r.original_invocations===1&&r.elapsed_seconds===item.time);
  ck("native-limits:"+item.dir,r.timeout_seconds===1200&&r.address_space_bytes===6442450944);
  ck("native-stdout:"+item.dir,H.pin(so).sha256===r.stdout_sha256&&r.axiom_prints===item.prints);
  ck("native-stderr:"+item.dir,se===""&&H.pin(se).sha256===r.stderr_sha256);
  ck("native-object-metadata:"+item.dir,r.object_bytes===item.bytes&&/^[0-9a-f]{64}$/.test(r.object_sha256));
  const reports=[...so.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
  ck("native-prints:"+item.dir,reports.length===item.prints);
  ck("native-clean:"+item.dir,reports.every(m=>m[2].split(",").map(x=>x.trim()).every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  const expected=api.prints.filter(p=>p.module===r.module).map(p=>p.qualified_name);
  ck("native-exact-selectors:"+item.dir,eq(reports.map(m=>m[1]),expected));
 }
 ck("actual-native-pending",input.native.actual_status==="SOURCE_ONLY_NOT_INVOKED_HELD_ACTUAL_CONE"&&input.native.new_invocations===0);
 for(const f of input.argument.findings)ck("math:"+f.id,f.result==="PASS");
 return {schema:"P196_CP241_SIX_REFINED_INDEPENDENT_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"FAIL",summary:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},scope:"Exact source/API/retained-native/caller checks; no physical predicate or native/query execution.",checks};
}
