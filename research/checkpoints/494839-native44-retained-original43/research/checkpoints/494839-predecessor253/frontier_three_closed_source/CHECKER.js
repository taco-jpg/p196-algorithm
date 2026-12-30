function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal76FifthThreeReturnThreeClosed."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal76-three-closed-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkClosed(api,H) {
 const r=checkProfile(api,H),own=api.whole_sources.filter(w=>w.status==="NOT_INVOKED"),A=own[0].source_text;
 const extra=[
  ["one-new-consumer",own.length===1],["three-exact-audits",api.prints.length===3],
  ["exact-four-direct-imports",(A.match(/^import /gm)||[]).length===4],
  ["base-width-six",api.own.find(x=>x.name==="caps_base_1736103_closed").type.includes("(hw : 6≤width)")],
  ["late-width-seven",api.own.find(x=>x.name==="caps_phase76_12043_next_three_excluded").type.includes("(hw : 7≤width)")],
  ["late-entry-preserved",A.includes("[1,2,0,4,3,w,z]")],
  ["only-next-fifth-three",A.includes("(hthree : (rows.getD ((base+80)%240) []).getD 4 0=3)")],
  ["root-six-nine-case",A.includes("width rows hc base hb hw5 f outside q5")],
  ["root-seven-eight-case",A.includes("width rows hc base hb hw5 2 f (Or.inl ⟨rfl,remaining⟩) q5")],
  ["root-six-fourteen-case",A.includes("width rows hc base hb hw5 6 14 (Or.inr ⟨rfl,rfl⟩) fifteen.2")],
  ["same-next-base",A.includes("width rows hc (nextBase base)")],
  ["late-actual-profile-used",A.includes("caps_phase76_12043_seventh_profile width rows hc base hb hw w z hentry")],
  ["accepted-fourteen-fifteen-cover",A.includes("caps_phase76_12043_next_three_fourteen_fifteen")],
  ["same-row-getD-identification",A.includes("valueX.symm.trans hthree")&&A.includes("valueY.symm.trans fourteen.1")&&A.includes("valueY.symm.trans fifteen.1")],
  ["exact-survivor-definition",api.called.find(x=>x.name==="survivor").full==="def survivor (d z : Nat) : Prop := (d=2 ∧ (z=7 ∨ z=8)) ∨ (d=6 ∧ z=14)"],
  ["no-source-evaluation",!/\b(sorry|admit|unsafe|native_decide|run_meta|axiom)\b/.test(A.replace(/^#print axioms .+$/gm,""))]
 ];
 r.checks.push(...extra.map(([id,pass])=>({id,pass})));r.passed=r.checks.filter(x=>x.pass).length;r.failed=r.checks.filter(x=>!x.pass).length;r.status=r.failed?"FAIL":"PASS";return r;
}
