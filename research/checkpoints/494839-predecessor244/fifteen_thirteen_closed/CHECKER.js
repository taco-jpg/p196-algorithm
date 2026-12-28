function checkThirteenClosed(input,H){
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

 for(const [k,n] of [["own",2],["called",4],["whole_sources",5],["prints",2]])ck("count:"+k,api[k].length===n);
 const src=input.source.text,own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 ck("source:exact",eq(H.pin(src),input.source.pin));
 ck("source:no-holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src));
 ck("source:no-physical-evaluation",!src.includes("partialRaw")&&!src.includes("#eval")&&!src.includes("IO."));
 const excluded=own("caps_third15_fifth15_sixth13_excluded"),cover=own("caps_third15_fifth15_sixth_five_cover");
 for(const r of [excluded,cover]){
  for(const t of ["(rows : List (List Nat)) (hc : capsB width rows=true)","(base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)","(hz : (rows.getD (base+73) []).getD 2 0=15)","(hf : (rows.getD (base+73) []).getD 4 0=15)"])ck(r.name+":"+t,r.type.includes(t));
 }
 ck("excluded:exact-sixth",excluded.type.includes("(hs : (rows.getD (base+73) []).getD 5 0=13) : False"));
 ck("excluded:identical-actual-call",excluded.body.includes("width rows hc base hb hw hz hf hs"));
 ck("excluded:width-lift",excluded.body.includes("(Nat.le_trans (by decide : 5≤8) hw) returning"));
 ck("excluded:early-entry",called("caps_next_base_1736119_excluded").type.includes("(rows.getD ((base+80)%240) []).take 5=[17,3,6,11,9]"));
 ck("called:return-source",called("caps_third15_fifth15_sixth13_return_nine").source.git_blob==="5f140af147a39b4cfedd780e9e4d4097911cfdf8");
 ck("called:return-width8",called("caps_third15_fifth15_sixth13_return_nine").type.includes("(hw : 8≤width)"));
 ck("called:early-source",called("caps_next_base_1736119_excluded").source.git_blob==="31e461bb16d18d62b22c9bdef4b15b819329068f");
 ck("called:old-cover-source",called("caps_third15_fifth15_sixth_six_cover").source.git_blob==="61fa909930431254ba230153222f79e4282c94ff");
 const vals=[...cover.type.matchAll(/getD 5 0=(\d+)/g)].map(m=>Number(m[1]));
 ck("cover:exact-five",eq(vals,[10,12,14,16,17]));
 ck("cover:preserved-remaining-arms",cover.body.includes("rcases old with ten | twelve | thirteen | rest")&&cover.body.includes("exact Or.inr (Or.inr rest)"));
 ck("cover:only-thirteen-eliminated",cover.body.includes("width rows hc base hb hw hz hf thirteen"));
 ck("argument:five-values",eq(input.argument.refined_cover,vals));
 ck("status:held",api.status==="SOURCE_ONLY_HELD_ACTUAL_CONE");
 ck("actions:none",Object.values(input.argument.new_actions).every(x=>x===0));
 return {schema:"P196_FIFTEEN_THIRTEEN_CLOSED_COMPARISON_V1",status:checks.every(c=>c.pass)?"PASS":"BLOCKED",checks,summary:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length},new_actions:{compiler:0,predicate:0,query:0},qualification:"Additive static source/API composition only; actual provider cone and early leaf native statuses remain separate."};
}
