function checkPrevent(oldApi,api,before,after,inverse,H){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 const changed=new Set(["chain_gate","one_input_gate","six_input_gate"]);
 add("before whole identity",JSON.stringify(H.pin(before.text))===JSON.stringify(before.pin));
 add("after whole identity",JSON.stringify(H.pin(after.text))===JSON.stringify(after.pin));
 let forward=before.text,reverse=after.text;
 for(const r of inverse.regions)forward=forward.replace(r.before_full,r.after_full);
 for(const r of [...inverse.regions].reverse())reverse=reverse.replace(r.after_full,r.before_full);
 add("exact three regions",inverse.regions.length===3);
 add("whole forward",forward===after.text);add("whole reverse",reverse===before.text);
 for(const r of oldApi.own){const n=api.own.find(n=>n.module===r.module&&n.name===r.name);add("owned type "+r.qualified_name,!!n&&n.type===r.type&&n.type_pin.git_blob===r.type_pin.git_blob);if(!changed.has(r.name))add("owned full "+r.qualified_name,!!n&&n.full===r.full);}
 for(const r of oldApi.called){const n=api.called.find(n=>n.module===r.module&&n.name===r.name);add("called type/body "+r.qualified_name,!!n&&n.type===r.type&&(r.module==="P196.W20ScalarT240.Terminal5SixEightFourthActual"&&r.name==="caps_phase5_six_eight_fourth_profile"?n.source.git_blob==="8eec0fa71c5fd6459853279b8ba18e9cd68490bb":n.body===r.body&&n.full===r.full));}
 for(const s of api.whole_sources)add("whole source "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called]){const s=api.whole_sources.find(s=>s.module===r.module);add("source interval "+r.qualified_name,!!s&&r.source.git_blob===s.pin.git_blob&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);add("UTF8 interval "+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);add("type/body assembly "+r.qualified_name,r.type+r.separator+r.body===r.full);for(const k of["full","type","body"])add(k+" identity "+r.qualified_name,H.pin(r[k]).git_blob===r[k+"_pin"].git_blob);}
 const lines=(s,p)=>s.split("\n").filter(x=>p.test(x));
 for(const[k,p]of[["imports",/^import /],["options",/^set_option /],["audits",/^#print axioms /]])add(k+" exact",JSON.stringify(lines(before.text,p))===JSON.stringify(lines(after.text,p)));
 add("all31 own",api.own.length===31);add("all21 called",api.called.length===21);add("all9 audits",api.prints.length===9&&JSON.stringify(api.prints)===JSON.stringify(oldApi.prints));
 for(const name of changed){const r=api.own.find(x=>x.name===name);add("explicit Nat goal "+name,r.body.includes("  change\n    let "));add("all Fin inputs eliminated "+name,!r.body.includes(".val"));add("closed finite target "+name,r.body.includes("<;> decide"));}
 add("unchanged Actual",api.whole_sources.find(x=>x.module.endsWith("SixFifthActual")).pin.git_blob==="e8f458176192b4fbb0de80141509a9277bbecd77");
 add("current generic supplier",api.whole_sources.find(x=>x.module.endsWith("SixEightFourthAlgebra")).pin.git_blob==="c9769818816a129f3a4735bcb6a32296b822686d");
 add("no admission/evaluation",!/^\s*(sorry|admit|axiom)\b/m.test(after.text)&&!/#eval|native_decide/.test(after.text));
 return{schema:"six-one-six-fifth-projection-static-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,no_native_invocation:true,no_finite_gate_execution:true,no_query_or_predicate_replay:true};
}
