return function review(I,H){
 const checks=[]; const ok=(name,v)=>checks.push({name,ok:!!v});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [name,f] of Object.entries(I.files))ok(name+" whole bytes",same(H.pin(f.body),f.pin));
 const old=I.files.original.body, fresh=I.files.draft.body,D=JSON.parse(I.files.patch.body);
 ok("exact original controller pin",same(D.before,I.files.original.pin));ok("exact repaired controller pin",same(D.after,I.files.draft.pin));
 ok("seven declared edits",D.changes.length===7);
 let fwd=old,rev=fresh;
 for(const e of D.changes){ok(e.label+" unique before",fwd.split(e.before).length===2);fwd=fwd.replace(e.before,e.after);}
 for(const e of [...D.changes].reverse()){ok(e.label+" unique after",rev.split(e.after).length===2);rev=rev.replace(e.after,e.before);}
 ok("whole forward",fwd===fresh);ok("whole inverse",rev===old);
 function funcs(s){const matches=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return Object.fromEntries(matches.map((m,j)=>[m[1],s.slice(m.index,j+1<matches.length?matches[j+1].index:s.indexOf('if __name__==',m.index)).trimEnd()]));}
 const O=funcs(old),N=funcs(fresh);
 for(const k of Object.keys(O).filter(x=>x!=="main"))ok("literal original function "+k,O[k]===N[k]);
 ok("only two added helper functions",same(Object.keys(N).filter(x=>!Object.hasOwn(O,x)).sort(),["bounded_terminal_diagnostics","receipt_schema_preflight"]));
 const main=N.main;ok("original14 then new regression before original metadata",main.indexOf('Mandatory preflight did not run its complete14 tests')<main.indexOf('receipt_schema_preflight(P,H,out)')&&main.indexOf('receipt_schema_preflight(P,H,out)')<main.indexOf('originals={}'));
 ok("original rebind gate before native dispatch",main.indexOf('Fresh authority rebind failed')<main.indexOf('NATIVE_DISPATCH_ONCE.json')&&main.indexOf('NATIVE_DISPATCH_ONCE.json')<main.indexOf('one_process("native_entry"'));
 const R=N.receipt_schema_preflight;
 for(const s of ['binding["check_count"]==359','binding["actual_receipts"]==44','binding["fixtures"]==19','binding["timeout_seconds"]==60','binding["required_before_artifact_acquisition"] is True','pin3(binding["files"][3]["pin"])==P["fresh"]["adapter"]','process["exit_code"]==0 and not process["timed_out"]','report["status"]=="PASS"','report["failure_count"]==0','len(report["checks"])==359','all(r["ok"] is True for r in report["checks"])','report["native_processes"]==report["provider_entries"]==report["network_actions"]==0'])ok("required schema gate "+s,R.includes(s));
 ok("unchanged original14 test bytes",I.files.tests.pin.git_blob==="67dba24ee07bb18f3965bd436ccb16a70df3e2ee");
 ok("unchanged original regression bytes",I.files.regression.pin.git_blob==="ac9156785de5ee8608ec9c6ecf7c810db80071b3");
 const P=JSON.parse(I.files.plan.body),B=P.receipt_schema_preflight;
 ok("complete exact count359",Object.values(B.count_derivation).slice(0,-1).reduce((a,b)=>a+b,0)===359&&B.count_derivation.total===359);
 ok("exact six regression arguments",same(B.files.map(x=>x.argument),["--patch","--receipts","--original646","--successor646","--original-scalar","--successor-scalar"]));
 ok("regression selected repaired646",B.files[3].pin.git_blob==="8b3a468a117831a25770905fcc98a515a361454f");
 ok("regression selected repairedscalar",B.files[5].pin.git_blob==="7db9b4e0a1a560bf1752002f0b0d5255f70cacd3");
 ok("schema source helper repair reviewed",I.repair_peer.status==="PASS_RAW_SCHEMA_DELTA_REVIEW_PYTHON_PENDING"&&I.repair_peer.failed===0);
 ok("original source unentered adopted",I.adoption.status==="ORIGINAL_REBIND_FAILED_SOURCE_UNENTERED"&&I.adoption.observed.Lean_calls===0&&I.adoption.failed===0);
 const Q=N.bounded_terminal_diagnostics;
 for(const s of ['limit=65536','limit-4096','0<=length<=67108864','stream.read(65536)','errors="strict"','"offset":offset','"complete":length<=2048','"native_outcome_inferred":False','"DIAGNOSTIC_READ_FAILED_NO_OUTCOME_INFERENCE"','"TERMINAL_DIAGNOSTIC_INVENTORY.json"'])ok("diagnostic bound "+s,Q.includes(s));
 ok("terminal diagnostic in finally",fresh.includes('finally:\n        try:\n            bounded_terminal_diagnostics(out)'));
 const lengths=[0,1,2048,2049,4096,6144,6145,65536,67108864];
 for(const n of lengths){const head=Math.min(n,2048),tail=Math.min(n,4096),start=Math.max(2048,n-tail);const parts=n<=2048?[[0,head]]:[[0,head],[start,n-start]];ok("diagnostic fragments bounded "+n,parts.every(([o,l])=>o>=0&&l>=0&&o+l<=n));ok("diagnostic no overlapping fragments "+n,parts.length===1||parts[0][0]+parts[0][1]<=parts[1][0]);}
 return {schema:"P196_ROOT_REPAIRED646_ENVELOPE_DELTA_REVIEW_V1",status:checks.every(x=>x.ok)?"PASS_DELTA_SOURCE_REVIEW_SELECTED_FREEZE_PENDING":"FAIL",checked:checks.length,failed:checks.filter(x=>!x.ok).length,checks,python_execution:"NOT_RUN",native_execution:"NOT_RUN",qualification:"Distinct source/control review only. The real original14 and exact359 regressions must pass before original runtime hydration and first source entry."};
};