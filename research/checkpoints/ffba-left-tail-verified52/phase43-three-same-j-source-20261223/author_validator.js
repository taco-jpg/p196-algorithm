function validateSameJ(packet,H) {
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const js=p=>JSON.parse(packet[p]),src=packet["RootEightPhaseFortyThreeThreeSameJ.lean"];
 const dep=js("dependency_bindings.json"),core=js("accepted607/core607.json"),parsed=H.inspectLeanSource(src);
 ck("fixed source SHA",H.sha256(src)==="878d8c18d691a74ea34251ffa88f6701ad2d262a644a9bc819d3a934ec26a0f6");
 ck("fixed source bytes",H.utf8(src).length===16851);
 ck("sole same-J import",JSON.stringify(parsed.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeHeadSeven"]));
 ck("six new proof bodies",Object.keys(parsed.declarations).length===6);
 ck("three endpoint audits",parsed.audits.length===3);
 ck("accepted607 exact core",H.sha256(packet["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.pairs.length===607);
 const modules=new Map(dep.sources.map(s=>[s.module,s]));
 ck("eighteen full sources",dep.sources.length===18);
 ck("two explicit pending sources",dep.sources.filter(s=>s.accepted607_tuple===null).length===2);
 for(const s of dep.sources){
  const t=packet[s.path],p=core.pairs.find(p=>p.module===s.module);
  ck("full source "+s.module,H.sha256(t)===s.sha256&&H.utf8(t).length===s.bytes);
  if(p){
   ck("exact accepted tuple "+s.module,p.source_sha256===s.sha256&&p.object_sha256===s.accepted607_tuple.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(s.accepted607_tuple.imports));
   ck("exact actual imports "+s.module,JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(p.imports));
  }else ck("explicit pending "+s.module,dep.native_pending.includes(s.module)&&s.status.includes("NATIVE_PENDING"));
 }
 const apis=js("api_contracts.json");ck("thirty-two complete APIs",apis.length===32);
 for(const a of apis){const s=modules.get(a.module),t=packet[s.path];ck("API "+a.name,H.sha256(t)===a.source_sha256&&t.includes(a.full_text));}
 const hdr=js("complete_headers.json");
 for(const h of hdr)ck("full own header "+h.name,parsed.declarations[h.name]?.header===h.header);
 const defs=js("complete_definitions.json");ck("four own definitions",defs.length===4);
 for(const d of defs)ck("full own definition "+d.name,src.includes(d.full_text));
 const macro=js("complete_macros.json")[0],macroSource=packet[modules.get(macro.module).path],target=packet[modules.get(macro.target_module).path];
 ck("exact inherited reverse-digit macro",macroSource.includes(macro.full_text)&&macro.full_text.includes(macro.target_module)&&macro.full_text.includes(".reverse_digits_cons"));
 ck("complete private target",apis.some(a=>a.name==="reverse_digits_cons"&&a.module===macro.target_module&&target.includes(a.full_text)));
 const preserve=js("prior_result_preservation.json");
 const currentHeader=preserve.current_header.replace("returning_phase43_three_same_j","returning_phase43_three_head_seven").replace(" ∧ ThreeSameJTrace Q :="," :=");
 ck("literal ten-field prior result",currentHeader===preserve.old_header&&preserve.old_predicate_count===10&&preserve.current_predicate_count===11);
 ck("physical keeps old result before new trace",src.includes("have hkeep := hprior")&&src.includes("hkeep.2.2.2.2.2.2.2.2.2,htrace"));
 ck("actual same J established",src.includes("have hHseven : Q 51=7::J")&&src.includes("have hJr : exitCarry J.reverse 1=1"));
 ck("actual same source R retained",src.includes("Q 49=7::z::R")&&src.includes("exitCarry (z::R).reverse 0=0"));
 ck("full phase50 terminal16",src.includes("phase50SevenResidual X 15=J++[16]"));
 ck("full phase52 terminal10",src.includes("phase52FifteenResidual Y=S++[10]"));
 ck("actual phase52 aligned inlet01",src.includes("Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1"));
 ck("phase52 residual inlet1",defs.find(d=>d.name==="phase52FifteenResidual").full_text.includes("digits Y 1++[4+exitCarry Y 1]"));
 ck("actual phase53 reverse1 zero",src.includes("exitCarry S.reverse 1=0"));
 ck("actual J forward0 one",src.includes("exitCarry J 0=1"));
 ck("J empty complete-length boundary",src.includes("have hbad : 1=T.length+2"));
 ck("S empty actual-port boundary",src.includes("simpa only [List.reverse_nil,exitCarry] using hSr"));
 ck("actual aligned local let transport",src.includes("change Y=(j%10+(j+c)%10)")&&src.includes("change X=(z%10+(z+d)%10)"));
 ck("source quotient normalized",src.includes("have hzdlt : z+d<10")&&src.includes("rw [hzm,hzdm,hzq,hsum]"));
 ck("scalar phase52 finite split isolated",src.includes("private theorem phase52_fifteen_source_scalar")&&src.includes("all_goals rcases hccases with rfl | rfl"));
 ck("scalar phase50 finite split isolated",src.includes("private theorem phase50_seven_head_scalar")&&src.includes("all_goals rcases hdcases with rfl | rfl"));
 ck("simplifier procedures only in simp",!/\brw\s*\[[^\]]*Nat\.reduce/.test(src));
 ck("no proof bypass/evaluation",!/\b(sorry|admit|axiom|unsafe|native_decide)\b|#eval/.test(src));
 for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ck("fixed option "+s,src.includes("set_option "+s));
 const rows=js("row_tables.json");
 ck("nine necessary phase52 rows",rows.phase52.rows.length===9);
 ck("six necessary phase50 rows",rows.phase50.rows.length===6);
 ck("second entry is not whole-head intersection",rows.phase50.columns[0]==="Q49.second=z"&&rows.retained_W8_z9===true&&preserve.generic_head_filter_used===false);
 ck("W8 z9 retained",defs.find(d=>d.name==="SevenTailSourceRows").full_text.includes("(z=9 ∧ d=0 ∧ x=18 ∧ j=15)"));
 ck("full f7d1 Root peer adopted",H.sha256(packet["adopted_head7/root_peer.json"])==="0d5c7b9b46bcf2e63453a3ec4940727de10ab62a478b27d9581dddc2cf2a57d5");
 ck("full f2e797 Tail peer adopted",H.sha256(packet["adopted_uniform/tail_peer.json"])==="35379d99b2813e3f95768ce14ea9ccf1e383d62979a722dd65fd3378f1eec3a3");
 ck("current dbf1 full peer adopted",H.sha256(packet["adopted_dbf/root_peer.json"])==="a5c9ab191598da98973cace969b369959973f9ede97f01743a376123f0f0df32");
 ck("current606 named-projection repair retained",H.sha256(packet["adopted_606_repair/env_delta_peer.json"])==="c78fa1a67b31803e946acfdc253a2c89b77514e31e43cb678bb46463178b6338");
 return {schema:"p196-cap-source-author-text-api-checks/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_total:checks.length,checks_passed:checks.filter(c=>c.pass).length,checks,compiler_calls:0,checker_calls:0,object_reads:0,accepted_replays:0,scalar_enumeration_calls:0};
}
