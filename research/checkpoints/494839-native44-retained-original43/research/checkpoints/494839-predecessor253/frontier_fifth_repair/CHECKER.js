function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal76FifthThreeReturnThreeSurvivorFifth."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal76-three-survivor-fifth-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkFifth(api,H) {
  const r=checkProfile(api,H), own=api.whole_sources.filter(w=>w.status==="NOT_INVOKED");
  const A=own.find(w=>w.module.endsWith("SurvivorFifthActual")).source_text;
  const P=own.find(w=>w.module.endsWith("SurvivorFifthAlgebra")).source_text;
  const extra=[
    ["new-source-count",own.length===2],
    ["twelve-exact-print-selectors",api.prints.length===12],
    ["pure-supplier-minimal-accepted-import",P.startsWith("import P196.W20ScalarT240.Terminal76BoundaryAlgebra\n")],
    ["width-six-entry",A.includes("(hw : 6≤width)")],
    ["actual-phase3-zero-used",A.includes("(rec3.symm.trans h3zero)")],
    ["sixth-cell-expansion-exact",A.includes("q.take (n+1)=q.take n++[q.getD n 0]")],
    ["physical-sixth-coefficient-bound",A.includes("caps_getD_bound width rows hc (base+2)")],
    ["same-actual-phase2-inlet",A.includes("2 (by decide) 6 (by decide) hw 6 (by decide)")],
    ["same-actual-phase3-inlet",A.includes("3 (by decide) 6 (by decide) hw 6 (by decide)")],
    ["moving-phase4-depth-six-to-five",A.includes("4 (by decide) 6 (by decide) hw 5 (by decide)")],
    ["same-base-root-exclusion",A.includes("width rows hc base hb (Nat.le_trans (by decide : 5≤6) hw) f selected entry5")],
    ["modulo240-nextbase",A.includes("(rows.getD ((base+80)%240) []).take 6")],
    ["zero-independent-query-constructs",own.every(w=>!/\b(sorry|admit|unsafe|native_decide|run_meta|axiom)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")))]
  ];
  r.checks.push(...extra.map(([id,pass])=>({id,pass})));
  r.passed=r.checks.filter(x=>x.pass).length; r.failed=r.checks.filter(x=>!x.pass).length;
  r.status=r.failed?"FAIL":"PASS"; return r;
}

function checkRepair(api,oldApi,inverse,H) {
 const r=checkFifth(api,H),extra=[],ok=(id,v)=>extra.push({id,pass:!!v});
 const before=inverse.original_complete_source,after=inverse.current_complete_source,op=inverse.operations[0];
 ok("one-complete-delta",inverse.operations.length===1);
 ok("whole-forward",before.replace(op.before,op.after)===after);ok("whole-reverse",after.replace(op.after,op.before)===before);
 ok("exact-six-byte-insertion",H.utf8(after).length-H.utf8(before).length===6);
 ok("only-explicit-reflexivity",op.before==="  rw [qp,qp1,rp,last]\n"&&op.after===op.before+"  rfl\n");
 for(const old of oldApi.own) {
  const now=api.own.find(x=>x.qualified_name===old.qualified_name&&x.module===old.module);
  ok("type-preserved:"+old.qualified_name,!!now&&old.type===now.type);
  if(old.name!=="fifth_step4")ok("complete-preserved:"+old.qualified_name,!!now&&old.full===now.full);
 }
 ok("all-print-selectors-preserved",JSON.stringify(api.prints)===JSON.stringify(oldApi.prints));
 ok("imports-preserved",JSON.stringify(before.match(/^import .*$/gm))===JSON.stringify(after.match(/^import .*$/gm)));
 ok("options-preserved",JSON.stringify(before.match(/^set_option .*$/gm))===JSON.stringify(after.match(/^set_option .*$/gm)));
 ok("original-failure-recorded",inverse.diagnostic.native_status.includes("FAILED_ORIGINAL_PRESERVED"));
 r.checks.push(...extra);r.passed=r.checks.filter(x=>x.pass).length;r.failed=r.checks.filter(x=>!x.pass).length;r.status=r.failed?"FAIL":"PASS";r.schema="terminal76-three-survivor-fifth-numeral-repair-comparison-v1";return r;
}
