function checkRootSixZero(input,H){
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
   ck(id+":name",r.name.startsWith("anonymous_instance_") ? /\binstance\b/.test(r.full) : new RegExp("\\b(?:theorem|def|structure|inductive)\\s+"+r.name+"\\b").test(r.full));
 }
 for(const [k,n] of [["own",8],["called",42],["whole_sources",8],["prints",4]])ck("counts:"+k,api[k].length===n&&api.counts[k]===n);
 const incoming=byPin.get("90a6b1f7c172385dd8738a09f1a83954f569f400").source_text;
 const outgoing=byPin.get("ca0f80766397aa53c34b66a4a2f24caaa968f7ae").source_text;
 for(const [name,t] of [["incoming",incoming],["outgoing",outgoing]]){
  ck(name+":no-holes",!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(t.replace(/^#print axioms .+$/gm,"")));
  ck(name+":options",["autoImplicit false","Elab.async false","maxHeartbeats 8000000","maxRecDepth 10000"].every(x=>t.includes("set_option "+x)));
 }
 for(const p of api.prints){const s=sources.find(s=>s.module===p.module);ck("print:"+p.qualified_name,s.source_text.includes(p.command));ck("print-decl:"+p.qualified_name,api.own.some(r=>r.qualified_name===p.qualified_name));}
 const own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 for(const t of ["(hw : 8≤width)","(predecessor : B.getD 3 0=3 ∨ B.getD 3 0=12)","(four : C.getD 3 0=8) (six : C.getD 4 0=6) (seven : C.getD 5 0=7)","(g=6 ∨ g=15) ∧ (g+k)%10≤7","have col5 : Column (s 5) (s 6)","have col6 : Column (s 6) (s 7)","have col7 : Column (s 7) (s 8)","base width A B C s hr (by omega) predecessor four six","rw [lb5,prev6] at bc6","pred bd5.2.2.1 bd6.2.2.2.1 b6b","bd7.2.2.2.1 hb6 equation6","have previous : (s 7).prevB≤7","_ ≤ 9+7 := Nat.add_le_add digit previous"])ck("incoming-binding:"+t,incoming.includes(t));
 for(const t of ["(a=3 ∧ h=0 ∧ b=6 ∧ v=0)","(a=7 ∧ h=1 ∧ b=15 ∧ v=1)","c=9 ∧ w=1","(upper : a+h≤9)","(ew : 1=(c+w)/10)","(ed : 0=(c+1)%10+(c+w)%10)","(hw : 6≤width)","(dFour : D.getD 4 0=4) (dZero : D.getD 5 0=0)","have col4 : Column (s 4) (s 5)","have col5 : Column (s 5) (s 6)","zero_div_bound _ (ha5.symm.trans sel.1)","have lowA5 : (s 5).loA=0","have lowB5 : (s 5).loB=1","have lowC5 : (s 5).loC=1","have cutOne : (s 5).hiC=1","bd6.2.1 b5b bd5.2.2.2.1","bd6.2.2.2.1 c5b bd6.2.2.2.2.2.1 upper eb hb5 ec ew ed"])ck("outgoing-binding:"+t,outgoing.includes(t));
 ck("scope:no-implicit-D-prefix",!own("run_six_zero_sixth_profile").type.includes("take 6"));
 ck("supplier:predecessor-pin",called("incoming_run_six_predecessor").source.git_blob==="a6f10bf8bd3bd999a01701c4e6e13f314a04fa6a");
 ck("supplier:selection-pin",called("fifth_six_selection").source.git_blob==="753a41f9621bd75f38e04cc28cf24977840c6130");
 ck("supplier:sharp-pin",called("SharpProfile").source.git_blob==="50a3759c71b4fe22bfe3a2c59dc6a9db8becfb50");
 const priorMap=new Map(input.prior.map(r=>[r.module+":"+r.name,r]));for(const r of api.called){const o=priorMap.get(r.module+":"+r.name);ck("retained:"+r.module+":"+r.name,!!o&&o.full===r.full&&eq(o.source,r.source));}

 const nfs=input.nativeFiles, nf=p=>nfs.find(f=>f.path.endsWith("/"+p)), nj=p=>JSON.parse(nf(p).text);
 ck("native:thirteen-full-texts",nfs.length===13);
 for(const f of nfs)ck("native:hash:"+f.path,eq(H.pin(f.text),f.pin));
 const oldDir="six_seven_incoming_90a6b1", recoveryDir="six_seven_incoming_90a6b1_environment_recovery", zeroDir="six_zero_ca0f80";
 const old=nj(oldDir+"/RECEIPT.json"),env=nj(oldDir+"/ENVIRONMENT_FAILURE.json"),quarantine=nj(oldDir+"/QUARANTINE.json");
 ck("old:stale-running-retained",old.status==="RUNNING"&&old.original_invocations===1&&!Object.hasOwn(old,"exit_code"));
 ck("old:source-exact",nf(oldDir+"/SOURCE.lean.txt").text===incoming);
 ck("old:source-pin",old.source_git_blob===H.pin(incoming).git_blob&&old.source_sha256===H.pin(incoming).sha256&&old.source_bytes===H.pin(incoming).bytes);
 ck("old:failure-status",env.status==="ORIGINAL_DRIVER_ENOSPC_AND_UNUSABLE_OUTPUT_OBJECT"&&env.accepted===false);
 ck("old:driver-enospc",env.original_process.exit_code===1&&env.original_process.output.includes("[Errno 28] No space left on device")&&env.original_process.output.includes("STDOUT.txt"));
 ck("old:receipt-embedded-exact",eq(old,env.original_receipt));
 ck("old:empty-stdout",nf(oldDir+"/STDOUT.txt").text===""&&env.original_stdout_bytes===0);
 ck("old:stderr-absent",env.original_stderr_file_present===false&&!nf(oldDir+"/STDERR.txt"));
 ck("old:import-only-failure",env.import_only_audit.exit_code===-11&&env.import_only_audit.proof_source_recompiled===false&&env.import_only_audit.object_unchanged===true);
 ck("old:import-only-empty-output",env.import_only_audit.stdout===""&&env.import_only_audit.stderr==="");
 ck("old:unusable-object",env.object.bytes===405504&&env.object.sha256==="4481c4ef6bce9ef562bb00f31d26c0e08c2579f1596006ce6cd812f61ba1ae14"&&env.object.git_blob==="ef5cff26c61ad737467288ee171ac11db054abeb");
 ck("old:quarantine-source",quarantine.source===old.source_git_blob&&quarantine.original_module===old.module);
 ck("old:quarantine-identity",quarantine.bytes===env.object.bytes&&quarantine.original_object_sha256===env.object.sha256&&quarantine.exact===true);
 ck("old:quarantine-preserved",quarantine.original_object_deleted===false&&quarantine.remaining_proof_source_unchanged===true&&quarantine.quarantined_to.endsWith("/RAW_UNUSABLE_OBJECT.olean.incomplete"));
 for(const [dir,pin,seconds,objectBytes,objectSHA] of [
  [recoveryDir,"90a6b1f7c172385dd8738a09f1a83954f569f400",2.856734,564352,"40e86e25d4d27215b091f0759bb6c38b7cbd9b9a8a4f9ed41113b32d836f63e6"],
  [zeroDir,"ca0f80766397aa53c34b66a4a2f24caaa968f7ae",4.892291,760104,"b5f13026eb70d39c6b200dea533fb46ee809c0f399e743b270abe20617a57244"]]){
   const r=nj(dir+"/RECEIPT.json"),src=nf(dir+"/SOURCE.lean.txt"),out=nf(dir+"/STDOUT.txt"),err=nf(dir+"/STDERR.txt");
   ck(dir+":status",r.status==="PASS"&&r.exit_code===0&&r.elapsed_seconds===seconds);
   ck(dir+":one-in-this-directory",r.original_invocations===1);
   ck(dir+":source",src.pin.git_blob===pin&&src.text===byPin.get(pin).source_text&&r.source_git_blob===pin&&r.source_bytes===src.pin.bytes&&r.source_sha256===src.pin.sha256);
   ck(dir+":limits",r.timeout_seconds===1200&&r.address_space_bytes===6442450944);
   ck(dir+":official-runtime",r.official_runtime_receipt==="d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba"&&r.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
   ck(dir+":stdout",out.pin.sha256===r.stdout_sha256);
   ck(dir+":stderr",err.text===""&&err.pin.sha256===r.stderr_sha256);
   ck(dir+":reported-object",r.object_bytes===objectBytes&&r.object_sha256===objectSHA);
   const reports=[...out.text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
   const ps=api.prints.filter(p=>p.module===r.module);
   ck(dir+":exact-audit-selectors",reports.length===2&&r.axiom_prints===2&&eq(reports.map(x=>x.name),ps.map(p=>p.qualified_name)));
   for(const a of reports)ck(dir+":standard-axioms:"+a.name,a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))&&new Set(a.axioms).size===a.axioms.length);
   ck(dir+":no-sorry",!out.text.includes("sorryAx"));
 }
 const recovered=nj(recoveryDir+"/RECEIPT.json");
 ck("recovery:distinct-outcome-object",recovered.object_bytes!==env.object.bytes&&recovered.object_sha256!==env.object.sha256);
 ck("recovery:identical-source",nf(recoveryDir+"/SOURCE.lean.txt").text===nf(oldDir+"/SOURCE.lean.txt").text);
 ck("zero:warning-preserved",nf(zeroDir+"/STDOUT.txt").text.includes("warning: unused variable "+String.fromCharCode(96)+"cb"+String.fromCharCode(96)));
 ck("argument:nine-closed-findings",input.argument.findings.length===9&&input.argument.findings.every(f=>f.result==="PASS"));
 ck("scope:no-actions",input.argument.new_native_or_predicate_or_query_actions===0);
 return {schema:"P196_CP242_90A_CA0F_INDEPENDENT_STATIC_COMPARISON_V1",status:checks.every(c=>c.pass)?"CLOSED":"BLOCKED",checks,summary:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},invocations:{compiler:0,predicate:0,query:0,git:0,raw_object:0},qualification:"Independent source/API/retained-text review only. No new native outcome. Original90a ENOSPC and separate accepted recovery remain distinct."};
}
