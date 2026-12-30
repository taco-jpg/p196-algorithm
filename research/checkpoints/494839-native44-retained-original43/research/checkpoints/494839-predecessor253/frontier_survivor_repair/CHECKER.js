function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal76FifthThreeReturnThreeSurvivor."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal76-three-survivor-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkSurvivor(a,H) {
  const r=checkProfile(a,H), A=a.whole_sources.filter(w=>w.status==="NOT_INVOKED");
  const extra=[
    ["two-new-subjects",A.length===2],
    ["six-print-selectors",a.prints.length===6],
    ["no-prohibited-evaluator-or-unsafe-source",A.every(w=>!/\b(sorry|admit|unsafe|native_decide|run_meta|axiom)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")))],
    ["all-three-actual-base-choices-explicit",A[1].source_text.includes("hb : base=0 ∨ base=80 ∨ base=160")],
    ["minimum-width-six",A[1].source_text.includes("(hw : 6≤width)")],
    ["actual-phase1-cut5-bound",A[1].source_text.includes("h=highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 5")],
    ["actual-phase3-cut5-zero",A[1].source_text.includes("highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 5=0")],
    ["true-modulo240-entry",A[1].source_text.includes("(rows.getD ((base+80)%240) []).take 6")],
    ["true-nextbase-allowed",A[1].source_text.includes("(nextBase_allowed base hb)")],
    ["same-rows-selected-exclusion",A[1].source_text.includes("width rows hc base hb (Nat.le_trans (by decide : 4≤6) hw) d")],
    ["current-strong76aa",a.whole_sources.some(w=>w.pin.git_blob==="76aa0933e96d32dfc685237e9c9f66f1d7134c4b")],
    ["accepted-first-x3-d7e1",a.whole_sources.some(w=>w.pin.git_blob==="d7e1d17205d26599ef1910ce442df69c4b6a070b")],
    ["accepted-selected-root3b52",a.whole_sources.some(w=>w.pin.git_blob==="3b52d952eea39b89b220c173cdae53ff54f79f4a")]
  ];
  r.checks.push(...extra.map(([id,pass])=>({id,pass})));
  r.passed=r.checks.filter(x=>x.pass).length; r.failed=r.checks.filter(x=>!x.pass).length;
  r.status=r.failed?"FAIL":"PASS"; return r;
}

function checkRepair(api,oldApi,inverse,H) {
 const r=checkSurvivor(api,H),extra=[],ok=(id,v)=>extra.push({id,pass:!!v});
 const before=inverse.original_complete_source,after=inverse.current_complete_source,op=inverse.operations[0];
 ok("one-complete-delta",inverse.operations.length===1);
 ok("whole-forward",before.replace(op.before,op.after)===after);
 ok("whole-reverse",after.replace(op.after,op.before)===before);
 ok("exact-six-byte-insertion",H.utf8(after).length-H.utf8(before).length===6);
 ok("only-explicit-reflexivity",op.before==="  rw [q]\n"&&op.after==="  rw [q]\n  rfl\n");
 for(const old of oldApi.own) {
  const now=api.own.find(x=>x.qualified_name===old.qualified_name&&x.module===old.module);
  ok("type-preserved:"+old.qualified_name,!!now&&old.type===now.type);
  if(old.name!=="survivor_step4")ok("complete-preserved:"+old.qualified_name,!!now&&old.full===now.full);
 }
 ok("all-print-selectors-preserved",JSON.stringify(api.prints)===JSON.stringify(oldApi.prints));
 ok("imports-preserved",JSON.stringify(before.match(/^import .*$/gm))===JSON.stringify(after.match(/^import .*$/gm)));
 ok("options-preserved",JSON.stringify(before.match(/^set_option .*$/gm))===JSON.stringify(after.match(/^set_option .*$/gm)));
 ok("original-failure-recorded",inverse.diagnostic.native_status.includes("FAILED_ORIGINAL_PRESERVED"));
 r.checks.push(...extra);r.passed=r.checks.filter(x=>x.pass).length;r.failed=r.checks.filter(x=>!x.pass).length;r.status=r.failed?"FAIL":"PASS";r.schema="terminal76-three-survivor-numeral-repair-comparison-v1";return r;
}
