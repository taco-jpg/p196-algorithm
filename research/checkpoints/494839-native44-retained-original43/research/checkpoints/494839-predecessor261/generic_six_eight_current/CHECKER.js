function checkActualRepair(oldApi,api,before,after,inverse,originals,H){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("whole forward",before.text.replace(inverse.exact_small_delta.before,inverse.exact_small_delta.after)===after.text);
 add("whole reverse",after.text.replace(inverse.exact_small_delta.after,inverse.exact_small_delta.before)===before.text);
 add("single full declaration",inverse.regions.length===1);
 const all=[...api.own,...api.called];
 for(const r of [...oldApi.own,...oldApi.called]){const n=all.find(x=>x.module===r.module&&x.name===r.name);add("type exact "+r.qualified_name,!!n&&n.type===r.type);if(r.name!=="caps_phase5_six_eight_fourth_profile")add("full exact "+r.qualified_name,!!n&&n.full===r.full);}
 for(const s of api.whole_sources)add("whole source "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of all){const s=api.whole_sources.find(x=>x.module===r.module);add("source span "+r.qualified_name,!!s&&s.pin.git_blob===r.source.git_blob&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);add("byte span "+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);add("type/body join "+r.qualified_name,r.type+r.separator+r.body===r.full);for(const k of["full","type","body"])add(k+" pin "+r.qualified_name,H.pin(r[k]).git_blob===r[k+"_pin"].git_blob);}
 const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
 for(const[k,re]of[["imports",/^import /],["options",/^set_option /],["audits",/^#print axioms /]])add(k+" unchanged",JSON.stringify(lines(before.text,re))===JSON.stringify(lines(after.text,re)));
 add("five current declarations",api.own.length===5);add("three current audits",api.prints.length===3);add("accepted Algebra exact",api.whole_sources.find(s=>s.module.endsWith("SixEightFourthAlgebra")).pin.git_blob==="c9769818816a129f3a4735bcb6a32296b822686d");
 const result=JSON.parse(originals["RESULT.json"].text);
 add("failed original identity",originals["SOURCE.lean.txt"].pin.git_blob===before.pin.git_blob&&result.source.git_blob===before.pin.git_blob);
 add("failed whole module unadopted",result.status==="FAILURE"&&result.returncode===1&&result.object===null&&result.adoptable_object===false);
 add("two exact diagnostics",originals["STDOUT.txt"].text.includes(":124:13: error:")&&originals["STDOUT.txt"].text.includes(":126:13: error:"));
 add("diagnostic unreduced true branch",originals["STDOUT.txt"].text.includes("if 6 = 6 then 8 else 17"));
 add("diagnostic unreduced false branch",originals["STDOUT.txt"].text.includes("if 8 = 6 then 8 else 17"));
 for(const[n,o]of Object.entries(originals))add("original full bytes "+n,JSON.stringify(H.pin(o.text))===JSON.stringify(o.pin));
 add("no admission/evaluation",!/^\s*(sorry|admit|axiom)\b/m.test(after.text)&&!/#eval|native_decide/.test(after.text));
 return{schema:"six-eight-actual-two-branch-static-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,checks,no_native_invocation:true,no_query_or_predicate_replay:true};
}
