function checkSharedReturn(input,H){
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

 for(const [k,n] of [["own",5],["called",38],["whole_sources",15],["prints",3]])ck("count:"+k,api[k].length===n);
 const subjects=input.subjects;
 ck("scope:three-subjects",subjects.length===3);
 for(const s of subjects){
  const ownSource=byPin.get(s.pin.git_blob);
  ck("subject:exact:"+s.module,!!ownSource&&ownSource.source_text===s.source_text&&eq(ownSource.pin,s.pin));
  ck("subject:no-holes:"+s.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.source_text));
  ck("subject:explicit-options:"+s.module,s.source_text.includes("set_option autoImplicit false")&&s.source_text.includes("set_option Elab.async false"));
  ck("subject:no-held-run:"+s.module,!s.source_text.includes("WholeIncoming")&&!s.source_text.includes("WholeSuffix")&&!s.source_text.includes("Terminal73"));
 }
 const own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 const r=subjects[0].source_text,s=subjects[1].source_text,e=subjects[2].source_text;
 const checksBySource=[
 [r,["(hw : 5≤width)","(scalarCarry (base+77)) 5=1","(scalarCarry (base+78)) 5=0","(scalarCarry (base+79)) 5=1","rows.getD ((base+80)%240) []","[17,3,6,11,13+2*c+e]","four_fifth_return_steps c e f78.1 f79.1","Terminal0SixElevenFifth.caps_next_base_173611_fifth_cover","four_fifth_return_gate c e f78.1 f79.1 cover","⟨gate.1,gate.2.1,by simpa only [gate.2.2] using q80⟩"]],
 [s,["(hw : 6≤width)","(a : Nat) (ha : a≤1)","[3,2,4,8,4,9+a]","let x := (9+a)%10+(9+a+b)%10","let z := (x+1)%10+(9+(x+c)/10)%10","Terminal77FourFifthFourReturn.caps_phase77_32484_return_cuts","have cut77 : 1=(9+a+b)/10","have cut78 : 0=(x+c)/10","have cut79 : 1=(z+e)/10","have quotient : (x+c)/10=0 := cut78.symm","[8,11,12,15,6+(x+c)/10,z]","nine_return_profile a b c e x z","ha f77.1 f78.1 f79.1 cut77 rfl cut78 rfl cut79 value80","simpa only [value78,value79] using profile"]],
 [e,["(hw : 6≤width)","Terminal77FourFifthFourSixth.caps_phase77_32484_high_sixth_profile","have bb : b≤1 := (partial_edge_forward 77 _ _ b edge77).1","have eb : e≤1 := (partial_edge_forward 79 _ _ e edge79).1","exact Or.inr low.2.2.2.2.2.2","high.2.2.2","Terminal0SixElevenFourteen.caps_next_base_17361114_low_sixth_excluded","lowOrNine profile.2"]]
 ];
 checksBySource.forEach(([src,needles],i)=>needles.forEach((n,j)=>ck("semantic-binding:"+i+":"+j,src.includes(n),n)));
 ck("same-row:all-public",api.own.filter(x=>!x.type.startsWith("private")).every(x=>x.type.includes("(rows : List (List Nat)) (hc : capsB width rows=true)")&&x.type.includes("(hb : base=0 ∨ base=80 ∨ base=160)")));
 ck("width:return-five",own("caps_phase77_32484_return_cuts").type.includes("(hw : 5≤width)"));
 ck("width:sixth-six",own("caps_phase77_32484_high_sixth_profile").type.includes("(hw : 6≤width)"));
 ck("width:exclusion-six",own("caps_phase77_32484_high_sixth_false").type.includes("(hw : 6≤width)"));
 ck("physical:correct-current",called("nine_step78").source.git_blob==="538508585f6606bffded8b4d870593411c25ff24"&&called("nine_step78").full.includes("(x+1)%10+(9+(x+c)/10)%10"));
 ck("physical:failed-source-not-operative",!byPin.has("709e3dae69735b8245b2f49d4f10d47442d02e29"));
 const profile=called("ReturnSixthProfile");
 ck("profile:exact-first-arm",profile.full.includes("(a=0 ∧ b=1 ∧ c=0 ∧ e=1 ∧ x=9 ∧ z=9 ∧ w=9)"));
 ck("profile:exact-second-arm",profile.full.includes("(a=1 ∧ x=b ∧ z=10+b ∧ w=2*b+e)"));
 ck("profile:no-second-c-zero",!profile.full.split("∨")[1].includes("c=0"));
 ck("called:head-data-owner",called("caps_head_data").module==="P196.W20ScalarT240.OuterHead"&&called("caps_head_data").source.git_blob==="77b486505348da592d8383aae5a6f94d5a94be3a");
 ck("called:normalization-owner",called("highCarryAt_eq").source.git_blob==="cfdebe634cd209b4b2d14224c280c69b395cac4c");
 ck("called:early-fifth",called("caps_next_base_173611_fifth_cover").source.git_blob==="af503abace3e5a15770bfea2957b48055e139605");
 const exclusion=called("caps_next_base_17361114_low_sixth_excluded");
 ck("called:early-sixth",exclusion.source.git_blob==="2320faf96e0da3b7914cbf6ead820a7b02231b71");
 ck("called:early-sixth-width",exclusion.type.includes("6≤width"));
 ck("called:early-sixth-domain",exclusion.type.includes("u≤3 ∨ u=9")&&exclusion.type.includes("[17,3,6,11,14,u]"));
 ck("argument:ten-findings",input.argument.findings.length===10&&input.argument.status==="SOURCE_ARGUMENT_CLOSED");
 ck("argument:no-actions",Object.values(input.argument.new_actions).every(x=>x===0)&&input.argument.source_changes===0);

 const nfs=input.nativeFiles,nf=p=>nfs.find(f=>f.path.endsWith("/"+p)),nj=p=>JSON.parse(nf(p).text);
 ck("native:twelve-full-texts",nfs.length===12);
 for(const f of nfs)ck("native:text-pin:"+f.path,eq(H.pin(f.text),f.pin));
 const oldDir="zero_nine_709e3d",old=nj(oldDir+"/RECEIPT.json");
 ck("old:source",nf(oldDir+"/SOURCE.lean.txt").pin.git_blob==="709e3dae69735b8245b2f49d4f10d47442d02e29");
 ck("old:failed-original",old.status==="FAIL_OR_TIMEOUT"&&old.exit_code===1&&old.original_invocations===1&&old.elapsed_seconds===12.011732);
 ck("old:no-object",old.object_bytes===null&&old.object_sha256===null);
 ck("old:diagnostic-retained",nf(oldDir+"/STDOUT.txt").text.includes("sorryAx")&&nf(oldDir+"/STDOUT.txt").pin.sha256===old.stdout_sha256);
 ck("old:stderr-empty",nf(oldDir+"/STDERR.txt").text==="");
 for(const [dir,pin,elapsed,audits,size,sha] of [
 ["zero_nine_538508","538508585f6606bffded8b4d870593411c25ff24",12.511084,9,1930608,"576c1d5a0a444cab0bbb2cb8314bad3240294ad891e0fe6d50fe0f481798e8d1"],
 ["shared_return_d125c8","d125c89c1122cec1f889e0ce55e1865e6b66f49f",1.602714,4,234624,"9dda91a73ecda337da81a7a0bb8466e362392379a4d8fadb1039b7c759a073bf"]
 ]){
  const receipt=nj(dir+"/RECEIPT.json"),src=nf(dir+"/SOURCE.lean.txt"),out=nf(dir+"/STDOUT.txt"),err=nf(dir+"/STDERR.txt");
  ck(dir+":status",receipt.status==="PASS"&&receipt.exit_code===0&&receipt.original_invocations===1&&receipt.elapsed_seconds===elapsed);
  ck(dir+":source",src.pin.git_blob===pin&&src.text===byPin.get(pin).source_text&&receipt.source_git_blob===pin&&receipt.source_sha256===src.pin.sha256&&receipt.source_bytes===src.pin.bytes);
  ck(dir+":limits",receipt.timeout_seconds===1200&&receipt.address_space_bytes===6442450944);
  ck(dir+":runtime",receipt.official_runtime_receipt==="d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba"&&receipt.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  ck(dir+":outputs",out.pin.sha256===receipt.stdout_sha256&&err.pin.sha256===receipt.stderr_sha256&&err.text==="");
  ck(dir+":reported-object",receipt.object_bytes===size&&receipt.object_sha256===sha);
  const ns=src.text.match(/^namespace ([^\n]+)$/m)[1];
  const expected=[...src.text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>ns+"."+m[1]);
  const reports=[...out.text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
  ck(dir+":exact-audits",reports.length===audits&&receipt.axiom_prints===audits&&eq(reports.map(x=>x.name),expected));
  for(const a of reports)ck(dir+":standard-axioms:"+a.name,a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))&&new Set(a.axioms).size===a.axioms.length);
  ck(dir+":no-sorry",!out.text.includes("sorryAx"));
 }
 ck("observer:owner-lookup-history-retained",input.observer_history.events.length===1&&input.observer_history.status==="SOURCE_UNCHANGED");
 return {schema:"P196_CP243_SHARED_RETURN_INDEPENDENT_COMPARISON_V1",status:checks.every(x=>x.pass)?"CLOSED":"BLOCKED",checks,summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},source_changes:0,new_actions:{compiler:0,predicate:0,query:0,raw_object:0},qualification:"Static source/API/retained-text peer; no new native outcome. Three subjects retain their actual import-lineage qualification; original709e failure is separate from current538/d125 PASS records."};
}
