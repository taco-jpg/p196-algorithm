function check(api,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const map=new Map(api.whole_sources.map(s=>[s.path,s]));
 for(const s of map.values())ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 for(const r of [...api.own,...api.called]){
  const s=map.get(r.source_file);ck("source:"+r.qualified_name,!!s&&eq(r.source,s.pin));
  ck("span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("bytes:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,eq(H.pin(r[k]),r[k+"_pin"]));
 }
 ck("own18",api.own.length===18);ck("called26",api.called.length===26);ck("whole16",api.whole_sources.length===16);ck("audits7",api.prints.length===7);
 const s=api.whole_sources.find(s=>s.status==="LEAN_VERIFIED_ROOT_REPAIR").source_text;
 ck("source_pin",H.pin(s).git_blob==="6b73aad7546032b056df17c06ba7d6441c9f079f");
 ck("sole_import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.W20ScalarT240.Terminal13LowFifthSeven"]));
 ck("two_kernel_certificates",(s.match(/decide \+kernel/g)||[]).length===2);
 ck("no_shortcuts",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(s));
 ck("old_nine_reused",s.includes("Terminal13LowOne.caps_phase17_107639_high_excluded"));
 ck("old_six_reused",s.includes("Terminal13LowSixZero.caps_phase13_six_low_cut_excluded"));
 ck("width_supplier",s.includes("Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry"));
 for(const phase of [17,18,19,20])ck("late_phase:"+phase,s.includes("    "+phase+" (by decide) 5 (by decide) hw "+(phase===20?4:5)+" (by decide)"));
 ck("moving16_crop",s.includes("    16 (by decide) 6 (by decide) hw 5 (by decide)"));
 ck("whole15_nine_profile",s.includes("⟨k,v,a,b,c,d,e,_ka,vv,aa,_ba,_ca,_da,ea,_q13,p⟩"));
 ck("actual23_entry",s.includes("(Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb).2.1"));
 ck("no_final_width",api.own.filter(r=>["caps_low11_phase17_fourth_three_excluded","caps_low11_four_eight_return"].includes(r.name)).every(r=>!r.type.includes("≤width")));
 const p=api.called.find(r=>r.qualified_name==="W20ScalarT240.Terminal13LowFifth.Profile");
 const lines=p.body.split("\n").filter(l=>/^  \(k=/.test(l));
 ck("retained_profile_16",lines.length===16);
 const expected=[3,4,8,9,3,4,3,4,8,9,3,4,11,12,11,12];
 for(let i=0;i<lines.length;i++){
  const row=lines[i].match(/q17=\[([0-9,]+)\]/),v=lines[i].match(/v=(\d+)/),a=lines[i].match(/a=(\d+)/);
  ck("fourth_literal:"+i,!!row&&Number(row[1].split(",")[3])===expected[i]);
  if(expected[i]===3){
   const n=Number(v[1]),b=Number(a[1]);
   ck("three_partition:"+i,n===1||(n===6&&b===0)||((n===4||n===8)&&lines[i].includes("e=1")&&lines[i].includes("q16=[17,2,14,1,11]")));
  }
  if(Number(v?.[1])===4||Number(v?.[1])===8){
   const c=Number(lines[i].match(/c=(\d+)/)[1]);
   ck("four_eight_branch:"+i,c===0?expected[i]===3:(lines[i].includes("e=0")&&lines[i].includes("q16=[17,2,14,1,12]")&&lines[i].includes("q17=[10,7,6,4]")));
  }
 }
 for(const literal of ["1≤(later21 j a b c d).getD 3 0","(later21 j a b c d).getD 3 0≤3","(moving17 v a).getD 4 0≤11","[17,2,14,1,11,v.val]","have hv' : v.val=4 ∨ v.val=8"])ck("literal:"+literal,s.includes(literal));
 return {schema:"low11-fourth3-static-comparison-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Source/API/span and retained literal-branch projection only. No finite predicate, physical query, graph, or compiler was evaluated."};
}
