function checkSixEightRepair(oldApi,api,inverse,original,H){
 const checks=[]; const add=(name,ok)=>checks.push({name,pass:!!ok});
 const m="P196.W20ScalarT240.Terminal5SixEightFourthAlgebra";
 const old=oldApi.whole_sources.find(s=>s.module===m), now=api.whole_sources.find(s=>s.module===m);
 add("old native source identity",H.pin(original["SOURCE.lean.txt"]).git_blob===old.pin.git_blob);
 add("new whole identity",H.pin(now.source_text).git_blob===now.pin.git_blob);
 let f=old.source_text;
 for(const op of inverse.operations){add("forward unique "+op.label,f.split(op.before).length===2);f=f.replace(op.before,op.after);}
 add("complete forward inverse",f===now.source_text);
 let r=now.source_text;
 for(const op of [...inverse.operations].reverse()){add("reverse unique "+op.label,r.split(op.after).length===2);r=r.replace(op.after,op.before);}
 add("complete reverse inverse",r===old.source_text);
 const changed=["step5_low_fourth","step7_low_third","eight_gate"];
 add("three changed proof regions",inverse.operations.length===3);
 for(const x of oldApi.own){const y=api.own.find(t=>t.module===x.module&&t.name===x.name);add("type unchanged "+x.qualified_name,!!y&&y.type===x.type);add("separator unchanged "+x.qualified_name,!!y&&y.separator===x.separator);if(x.module!==m||!changed.includes(x.name))add("full unchanged "+x.qualified_name,y.full===x.full);}
 add("called API whole unchanged",JSON.stringify(oldApi.called)===JSON.stringify(api.called));
 add("print selectors unchanged",JSON.stringify(oldApi.prints)===JSON.stringify(api.prints));
 for(const pattern of [/^import .*$/gm,/^set_option .*$/gm,/^#print axioms .*$/gm])add("exact controls "+String(pattern),JSON.stringify(old.source_text.match(pattern))===JSON.stringify(now.source_text.match(pattern)));
 for(const s of api.whole_sources){add("source pin "+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));if(s.module!==m){const os=oldApi.whole_sources.find(q=>q.module===s.module);add("supplier text unchanged "+s.module,os.source_text===s.source_text);}}
 for(const d of [...api.own,...api.called]){const s=api.whole_sources.find(q=>q.module===d.module);add("declaration source "+d.qualified_name,!!s&&d.source.git_blob===s.pin.git_blob);add("full span "+d.qualified_name,!!s&&s.source_text.slice(d.span.char_start,d.span.char_end)===d.full);add("byte span "+d.qualified_name,!!s&&H.utf8(s.source_text.slice(0,d.span.char_start)).length===d.span.byte_start&&H.utf8(s.source_text.slice(0,d.span.char_end)).length===d.span.byte_end);add("assembly "+d.qualified_name,d.type+d.separator+d.body===d.full);for(const k of ["full","type","body"])add(k+" pin "+d.qualified_name,JSON.stringify(H.pin(d[k]))===JSON.stringify(d[k+"_pin"]));}
 const gate=api.own.find(x=>x.module===m&&x.name==="eight_gate");
 add("ten finite outer branches",(gate.body.match(/refine Fin.cases/g)||[]).length===10);
 add("ten closed decidable subgoals",(gate.body.match(/\bdecide\b/g)||[]).length===10);
 add("empty final Fin branch",gate.body.includes("exact Fin.elim0 x"));
 add("no admission in current source",!/^\s*(sorry|admit|axiom)\b/m.test(now.source_text));
 const result=JSON.parse(original["RESULT.json"]);
 add("failed original kept",result.status==="FAILURE"&&result.returncode===1&&!result.adoptable_object&&result.object===null);
 add("original limits unchanged",result.limits.wall_seconds_per_source===1200&&result.limits.address_space_bytes===6442450944);
 add("current actual unchanged blocked",api.whole_sources.find(x=>x.module.endsWith("Terminal5SixEightFourthActual")).status==="BLOCKED_NOT_INVOKED_UNCHANGED");
 return {schema:"six-eight-observed-proof-repair-static-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,no_physical_evaluation:true,no_query_replay:true,no_native_invocation:true};
}
