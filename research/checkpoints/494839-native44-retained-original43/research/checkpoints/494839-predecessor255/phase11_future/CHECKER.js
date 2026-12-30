function checkProfile(api,H){const checks=[];const ok=(id,v)=>{checks.push({id,pass:!!v});};const map=new Map(api.whole_sources.map(x=>[x.path,x]));for(const w of api.whole_sources){ok("whole:"+w.path,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));}for(const kind of ["own","called"]){for(const r of api[kind]){const w=map.get(r.source_file);ok(kind+":"+r.qualified_name+":owner",!!w&&r.source.git_blob===w.pin.git_blob);if(!w)continue;ok(kind+":"+r.qualified_name+":span",w.source_text.slice(r.span.char_start,r.span.char_end)===r.full);ok(kind+":"+r.qualified_name+":bytes",H.utf8(w.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(w.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);ok(kind+":"+r.qualified_name+":decomposition",r.type+r.separator+r.body===r.full);for(const k of ["full","type","body"])ok(kind+":"+r.qualified_name+":"+k,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));}}for(const w of api.whole_sources.filter(x=>x.status==="NOT_INVOKED")){ok("clean:"+w.module,!/\b(sorry|admit|axiom|unsafe)\b/.test(w.source_text.replace(/^#print axioms .+$/gm,"")));const p=[...w.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>"W20ScalarT240.Terminal11SevenFuture."+x[1]);ok("prints:"+w.module,JSON.stringify(p)===JSON.stringify(api.prints.filter(x=>x.module===w.module).map(x=>x.selector)));ok("explicit-options:"+w.module,w.source_text.includes("set_option autoImplicit false")&&w.source_text.includes("set_option Elab.async false"));}return {schema:"terminal11-seven-future-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,no_predicate_evaluation:true,no_native_invocation:true};}

function checkSeven(api,H){
 const out=checkProfile(api,H),ok=(id,v)=>out.checks.push({id,pass:!!v}),get=n=>api.own.find(x=>x.name===n);
 ok("own-count",api.own.length===20);ok("called-count",api.called.length===11);ok("whole-count",api.whole_sources.length===9);ok("print-count",api.prints.length===10);
 const main=get("caps_phase11_17_future_profile"),six=get("caps_phase11_17_third_six");
 for(const r of [main,six]){ok("same-caps:"+r.name,r.type.includes("(hc : capsB width rows=true)"));ok("width-three:"+r.name,r.type.includes("(hw : 3≤width)"));ok("actual-entry:"+r.name,r.type.includes("(rows.getD (base+11) []).take 3=[1,7,n]"));}
 ok("universal-not-lower6",!main.type.includes("6≤n"));ok("conditional-lower6",six.type.includes("(lower : 6≤n)"));
 for(const [a,t,k]of[["a",11,3],["b",12,3],["c",13,2],["d",14,2],["e",15,2],["f",16,2]])ok("actual-cut:"+a,main.type.includes(a+"=highCarryAt (rows.getD (base+"+t+") []) (scalarCarry (base+"+t+")) "+k));
 ok("six-actual-forwards",(main.body.match(/:= caps_forward_prefix/g)||[]).length===6);
 ok("move12-depth3-to2",main.body.includes("12 (by decide) 3 (by decide) hw 2 (by decide)"));
 ok("move16-depth2-to1",main.body.includes("16 (by decide) 2 (by decide) hw2 1 (by decide)"));
 ok("odd13-low-nine",get("step13_eight").body.includes("change [9+(8+"));
 ok("odd15-low-eight",get("step15_eight").body.includes("change [8+(8+"));
 ok("retained-all-four",["n=0","n=1","n=5","n=6"].every(s=>get("FutureProfile").body.includes(s)));
 ok("finite-gate-no-physical-step",!get("future_gate").full.includes("step ")&&get("future_gate").type.includes("∀ n : Fin 10")&&get("future_gate").type.includes("∀ a b c d e f : Fin 2"));
 ok("six-heads-explicit-counterexample",[11,12,13,14,15,16].every(n=>get("relaxed_zero_trace").type.includes("step "+n+" ")));
 ok("counterexample-no-caps",!get("relaxed_zero_trace").type.includes("capsB"));
 ok("source-no-evaluator",subjectsText(api).every(t=>!/native_decide|eval_decide|#eval|runQuery/.test(t)));
 out.status=out.checks.every(c=>c.pass)?"PASS":"FAIL";out.passed=out.checks.filter(c=>c.pass).length;out.failed=out.checks.filter(c=>!c.pass).length;return out;
}
function subjectsText(api){return api.whole_sources.filter(w=>w.status==="NOT_INVOKED").map(w=>w.source_text);}
