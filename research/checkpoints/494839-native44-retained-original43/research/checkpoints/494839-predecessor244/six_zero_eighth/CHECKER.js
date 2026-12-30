function checkZeroEighth(input,H){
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

 for(const [k,n] of [["own",13],["called",31],["whole_sources",4],["prints",3]])ck("count:"+k,api[k].length===n&&api.counts[k]===n);
 const source=sources.find(s=>s.pin.git_blob==="20efe5c166fc818ffbbc2203fc60652c23d2ab1a").source_text;
 ck("source:one-import",eq(source.split("\n").filter(l=>l.startsWith("import ")),["import P196.W20ScalarT240.Terminal73ElevenSixZeroSeventh"]));
 ck("source:options",["autoImplicit false","Elab.async false","maxHeartbeats 8000000","maxRecDepth 10000"].every(x=>source.includes("set_option "+x)));
 ck("source:no-holes",!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(source.replace(/^#print axioms .+$/gm,"")));
 ck("source:no-caps-attachment",!source.includes("capsB")&&!api.own.some(r=>r.name.startsWith("caps_")));
 for(const p of api.prints){ck("print:"+p.qualified_name,source.includes(p.command));ck("print-body:"+p.qualified_name,api.own.some(r=>r.qualified_name===p.qualified_name));}
 const main=api.own.find(r=>r.name==="run_six_zero_eighth_profile");
 for(const f of ["(hr : Run base width A B C D s) (hw : 8≤width)","(profile : ZeroSeventhProfile","(A.getD 5 0) (A.getD 6 0) (s 7).hiA (B.getD 6 0) (s 6).hiB","(C.getD 6 0) (s 7).hiC (D.getD 6 0)","(late : D.getD 7 0≤5 ∨ (9≤D.getD 7 0 ∧ D.getD 7 0≤14))","ZeroEighthProfile (A.getD 6 0) (A.getD 7 0) (s 8).hiA","(B.getD 7 0) (s 7).hiB (C.getD 7 0) (s 8).hiC (D.getD 7 0)"])ck("main-type:"+f,main.type.includes(f));
 for(const f of ["have col6 : Column (s 6) (s 7)","have col7 : Column (s 7) (s 8)","lc6.trans (large_forward _ _ (Or.inl profile.1) bd6.2.2.2.2.1)","zero_div_upper _ (hc7.symm.trans profile.2.1)","zero_eighth_output _ _ _ bd8.2.2.2.2.2.1","zero_eighth_b_selection _ _ _ b7b bd7.2.2.2.1","bd8.2.2.2.1 hb7 equationNine","(A.getD 7 0+(s 8).hiA)/10","ha7.symm.trans h0","four_next _ _ _ _ bd8.2.1","eight_next _ _ _ _ a7b bd8.2.1","fourteen_next _ _ _ _ bd8.2.1"])ck("main-body:"+f,main.body.includes(f));
 const profile=api.own.find(r=>r.name==="ZeroEighthProfile");
 for(const f of ["c=9 ∧ w=0 ∧ t=9","a=0 ∧ h=1 ∧ b=1 ∧ v=0","a=5 ∧ h=0 ∧ b=10 ∧ v=1","a=10 ∧ h=1 ∧ b=1 ∧ v=0","a=15 ∧ h=0 ∧ b=10 ∧ v=1","a=0 ∧ h=0 ∧ b=1 ∧ v=0","a=4 ∧ h=1 ∧ b=10 ∧ v=1"])ck("profile:"+f,profile.body.includes(f));
 const cp=api.called.find(r=>r.name==="ZeroSeventhProfile");
 ck("supplier:exact-profile",cp.source.git_blob==="ca322a8c2e34e0208e0a9004bc4558b1477f2e2c"&&cp.full===input.supplier_profile.full&&eq(cp.source,input.supplier_profile.source));
 const priorMap=new Map(input.prior.map(r=>[r.module+":"+r.name,r]));
 for(const r of api.called.filter(r=>r!==cp)){const old=priorMap.get(r.module+":"+r.name);ck("retained:"+r.module+":"+r.name,!!old&&old.full===r.full&&eq(old.source,r.source));}
 for(const f of input.native_files)ck("native-text:"+f.path,eq(H.pin(f.text),f.pin));
 const nf=n=>input.native_files.find(f=>f.path.endsWith("/"+n)),rec=JSON.parse(nf("RECEIPT.json").text);
 ck("supplier-native:exact-source",nf("SOURCE.lean.txt").pin.git_blob===cp.source.git_blob&&rec.source_git_blob===cp.source.git_blob&&rec.source_sha256===cp.source.sha256&&rec.source_bytes===cp.source.bytes);
 ck("supplier-native:retained-pass",rec.status==="PASS"&&rec.exit_code===0&&rec.elapsed_seconds===11.175302&&rec.original_invocations===1);
 ck("supplier-native:limits",rec.timeout_seconds===1200&&rec.address_space_bytes===6442450944);
 ck("supplier-native:stdout",nf("STDOUT.txt").pin.sha256===rec.stdout_sha256);
 ck("supplier-native:stderr",nf("STDERR.txt").text===""&&nf("STDERR.txt").pin.sha256===rec.stderr_sha256);
 const reports=[...nf("STDOUT.txt").text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)];
 ck("supplier-native:four-audits",reports.length===4&&rec.axiom_prints===4);
 for(const m of reports)ck("supplier-native:standard:"+m[1],m[2].split(",").map(x=>x.trim()).every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 ck("supplier-native:raw-record",rec.object_bytes===1584648&&rec.object_sha256==="7ef5cac5e222eb3a0ab633ef01880b277c084d7ee8e95fe2624546c45fe1965d");
 ck("scope:no-new-action",Object.values(input.argument.new_invocations).every(x=>x===0));
 return {schema:"P196_ZERO_EIGHTH_STATIC_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"BLOCKED",checks,summary:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},qualification:"Source/API/retained-text checks only. No arithmetic enumeration, native, query or Git action. Explicit late range remains a premise."};
}
