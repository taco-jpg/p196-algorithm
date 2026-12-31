function review(I) {
  const H=new Function(I.integrity+";return {pin};")();
  const checks=[]; const need=(ok,name,detail=null)=>checks.push({name,passed:!!ok,detail});
  const constants={
    old:{bytes:8108,sha256:"75b6ee91b761a9b1f4bd118c6dcf46c01ae670ac4f7471735603a02e3342bf4b",blob:"e05b6503e4527ff1d533836d996adfbcc51b44cd"},
    selected:{bytes:8265,sha256:"a9a6932592682a4af7a79ab3fd536f1faa5cf85a8733b8ac217773191848fd7f",blob:"448d501ec0d1a5c5c94e9647368323794e7eeb28"},
    audit:{bytes:2266,sha256:"86cc1e1fe3bffe865e2ac2a0cd543708955c9f23931f4f3cfe383ed11bc00293",blob:"c67cfc875ffbd0c3171ac14a61495921685432da"},
    failure_log:{bytes:7963,sha256:"6bd863d5087bfdedd2c8c609e69738a2969a2c4b11372bd45abbbe6ee97225cd",blob:"c7e6501ab36753c9b6fc65fad88bd46df9208faf"},
    whole_peer_map:{bytes:6630,sha256:"678544bd4de1360755104199796fdec4f4b6d07828d6d3091b84fad28baf6053",blob:"aac64faa68ead302483b2a78446514093699f1da"},
    alpha_peer_map:{bytes:3255,sha256:"b70bbc05face6168fef95aad513d70ceaebe336663bf2150599d0bee76eebdfc",blob:"de27213810023a7f88bc6be35af17ddf04c5e8ee"}
  };
  for(const [name,expected] of Object.entries(constants)) {
    const p=H.pin(I[name]);
    for(const k of ["bytes","sha256","blob"])need(p[k]===expected[k],name+" exact "+k,{expected:expected[k],actual:p[k]});
  }
  const a=I.old.split("\n"),b=I.selected.split("\n");
  let i=0,j=0; const added=[];
  while(i<a.length&&j<b.length){if(a[i]===b[j]){i++;j++;}else{added.push({selected_line:j+1,original_line:i+1,text:b[j]});j++;}}
  const expected=[
    {selected_line:126,original_line:126,text:"        change q 1=q (R-1-1) at reflected"},
    {selected_line:130,original_line:129,text:"        change q 2=q (R-1-2) at reflected"},
    {selected_line:134,original_line:132,text:"        change q 3%2=0 at center"},
    {selected_line:151,original_line:148,text:"      change q 4=q (R-1-4) at reflected"}
  ];
  need(i===a.length&&j===b.length,"whole old source is a line subsequence");
  need(JSON.stringify(added)===JSON.stringify(expected),"exact four insertion records",added);
  need(H.pin(I.selected).bytes-H.pin(I.old).bytes===157,"net delta is exactly 157 bytes");
  let inverse=I.selected;
  for(const e of expected){
    need(I.old.split(e.text+"\n").length===1,"inserted fold absent from old source at old line "+e.original_line);
    need(inverse.split(e.text+"\n").length===2,"inserted fold occurs once at new line "+e.selected_line);
    inverse=inverse.replace(e.text+"\n","");
  }
  need(inverse===I.old,"whole inverse deletion reproduces old bytes");
  let forward=a.slice(); for(const e of [...expected].reverse())forward.splice(e.original_line-1,0,e.text);
  need(forward.join("\n")===I.selected,"whole forward insertion reproduces selected bytes");
  const imports=s=>s.split("\n").filter(x=>x.startsWith("import "));
  need(JSON.stringify(imports(I.old))===JSON.stringify(imports(I.selected)),"imports literal");
  const theorem="theorem actual_six_eight_seven_fifteen_history";
  need(I.old.slice(0,I.old.indexOf(theorem))===I.selected.slice(0,I.selected.indexOf(theorem)),"complete predicate and all pre-theorem declarations literal");
  const header=s=>s.slice(s.indexOf(theorem),s.indexOf(":= by",s.indexOf(theorem)));
  need(header(I.old)===header(I.selected),"full public theorem type literal");
  need((I.selected.match(/^theorem /gm)||[]).length===1,"one public theorem");
  need((I.selected.match(/^def /gm)||[]).length===1,"one complete public predicate");
  const prints=s=>s.split("\n").filter(x=>x.startsWith("#print axioms "));
  need(JSON.stringify(prints(I.old))===JSON.stringify(prints(I.selected)),"source axiom endpoint list literal");
  need(JSON.stringify(prints(I.selected))===JSON.stringify(prints(I.audit)),"audit prints exact same two endpoints");
  need(I.selected.includes("  let q := columnSum r R\n"),"local q remains the same definitional abbreviation");
  const contexts=[
    "have reflected := ad.2.2.2.1 1 (by omega)\n        change q 1=q (R-1-1) at reflected\n        rw [show R-1-1=3 by omega,second,q3] at reflected",
    "have reflected := ad.2.2.2.1 2 (by omega)\n        change q 2=q (R-1-2) at reflected\n        rw [show R-1-2=3 by omega,third,q3] at reflected",
    "have center := ad.2.2.2.2 3 (by omega) (by omega)\n        change q 3%2=0 at center\n        rw [q3] at center",
    "have reflected := ad.2.2.2.1 4 (by omega)\n      change q 4=q (R-1-4) at reflected\n      rw [show R-1-4=5 by omega] at reflected"
  ];
  contexts.forEach((s,k)=>need(I.selected.includes(s),"fold directly precedes intended rewrite "+(k+1)));
  const compact=s=>s.replace(/\s/g,"");
  const predBody=I.selected.split("def SixEightSevenFifteenHistory (t n : Nat) (d : Nat → Nat) : Prop :=")[1].split("\ntheorem ")[0].trim();
  const auditBody=I.audit.split("(fun (t n : Nat) (d : Nat → Nat) =>")[1].split("\n    ) := rfl")[0].trim();
  need(compact(predBody)===compact(auditBody),"complete expanded audit body equals selected predicate");
  need(I.audit.includes("example : Nat → Nat → (Nat → Nat) → Prop := SixEightSevenFifteenHistory"),"complete predicate signature assertion retained");
  need(I.audit.includes("    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[6,8,7,15]) :\n    SixEightSevenFifteenHistory t n d :=\n  actual_six_eight_seven_fifteen_history t n d can head"),"full public theorem audit retains all and only entry arguments");
  need((I.audit.match(/^example/gm)||[]).length===3,"audit has signature, full-body equality and full theorem assertions");
  need(!/\b(sorry|admit|native_decide)\b/.test(I.selected),"selected source has no proof holes or native_decide");
  need(!/^(axiom|unsafe|opaque)\b/m.test(I.selected),"selected source adds no axiom or unsafe declaration");
  need((I.failure_log.match(/error: tactic 'rewrite' failed/g)||[]).length===4,"original log contains four rewrite failures");
  for(const n of [126,129,132,150])need(new RegExp("\\.lean:"+n+":\\d+: error:").test(I.failure_log),"original failure line "+n+" retained");
  for(const s of ["reflected : columnSum r R 1 = columnSum r R 3","reflected : columnSum r R 2 = columnSum r R 3","center : columnSum r R 3 % 2 = 0","reflected : columnSum r R 4 = columnSum r R 5"])need(I.failure_log.includes(s),"original concrete unfurled hypothesis retained",s);
  need(I.failure_log.includes("sorryAx"),"original rejected sorryAx output retained");
  need(I.failure_log.includes("SixEightSevenFifteenHistory' does not depend on any axioms"),"original predicate axiom-free print retained without implying theorem acceptance");
  const whole=JSON.parse(I.whole_peer_map),alpha=JSON.parse(I.alpha_peer_map);
  const ar=alpha.source_pins.find(x=>x.module==="P196.Direct196Overflow.BSixEightSevenFifteenHistory");
  need(whole.source.blob===ar.original.git_blob,"original full peer joins prior alpha original source");
  need(ar.selected.git_blob===constants.old.blob,"prior alpha selected source is the original failed source");
  need(whole.audit.blob===constants.audit.blob&&ar.audit.git_blob===constants.audit.blob,"audit continuous across whole peer, alpha peer and current correction");
  need(whole.check_count===465&&whole.failure_count===0&&whole.assessment_count===20,"historical whole peer counts preserved, not repeated");
  need(alpha.checks.passed===78&&alpha.checks.failed===0&&alpha.checks.assessments===4,"historical alpha peer counts preserved, not repeated");
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196.saturated687.q-fold-delta-checks.v1",status:failed.length?"FAIL":"PASS_NARROW_SOURCE_DELTA_NATIVE_PENDING",checks,passed:checks.length-failed.length,failed:failed.length,insertions:added,source_author:"/root",reviewer:"/root/lean_environment/retained169_scope_check",native_actions:0,accepted_provider_replays:0,scope:"Exact four definitional folds and unchanged contract/audit only; historical full-source and alpha peers are reused."};
}
