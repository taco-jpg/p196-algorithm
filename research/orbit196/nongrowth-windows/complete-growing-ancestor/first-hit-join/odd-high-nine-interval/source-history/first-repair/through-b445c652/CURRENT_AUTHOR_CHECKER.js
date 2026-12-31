function check297Repair(I,H,R){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),old=I.old,now=I.current;
 for(const [n,raw,pin] of [["old",old,I.old_pin],["current",now,I.current_pin],["full audit",I.audit,I.audit_pin],["complete original log",I.log,I.log_pin]]){const p=H.fingerprint(raw);for(const k of ["bytes","sha256","git_blob_sha1"])add(n+" "+k,p[k]===pin[k]);}
 let f=old;for(const e of I.edits){add(e.label+" exact preimage",f.split(e.before).length===2);f=f.replace(e.before,e.after);}add("whole forward",f===now);
 let inv=now;for(const e of [...I.edits].reverse()){add(e.label+" exact successor span",inv.split(e.after).length===2);inv=inv.replace(e.after,e.before);}add("whole inverse",inv===old);
 const names=[...old.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]),changed=[];
 add("same declaration inventory",JSON.stringify(names)===JSON.stringify([...now.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1])));
 for(const n of names){const a=R.declaration(old,n),b=R.declaration(now,n);add(n+" unchanged header",a.header===b.header);if(!["endpoint_row","physical_odd_corridor"].includes(n))add(n+" unchanged whole body",a.body===b.body);else if(a.body!==b.body)changed.push(n);}
 add("only two private bodies changed",JSON.stringify(changed)===JSON.stringify(["endpoint_row","physical_odd_corridor"]));
 add("imports and options exact",now.slice(0,now.indexOf("def FirstHigh"))===old.slice(0,old.indexOf("def FirstHigh")));
 for(const n of ["same_odd_first_high_nine_corridor","original_first_hit_complete31_correlated_high_join"]){add(n+" source query preserved",now.includes("#check "+n+"\n#print axioms "+n));add(n+" full literal invocation preserved",I.audit.includes("P196.Research.OneEightLow111FirstHitOddHighNineCorridor."+n));}
 for(const bad of ["sorry","admit","axiom","native_decide"])add("no "+bad,!new RegExp("\\b"+bad+"\\b").test(now.replace(/^#print axioms .+$/gm,"")));
 const body=R.declaration(now,"endpoint_row").body;
 add("existing q bounds select precisely10..18",body.includes("q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨\n      q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega"));
 add("all q branches are substituted",body.includes("rcases qCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl"));
 for(const b of ["a","r","rho"])add(b+" uses existing bit bound",body.includes("rcases bounded_bit "+b+" "+b+"Bound with rfl | rfl"));
 add("closed final simplification",body.trim().endsWith("simp_all"));
 add("failed finite forall construction removed only in helper",!body.includes("Fin 19")&&!body.includes("have closed"));
 const physical=R.declaration(now,"physical_odd_corridor").body;
 add("high alias exposed before rewrite",physical.includes("change 10≤C c at highRow\n      rw [cForm] at highRow\n      exact highRow"));
 add("odd alias exposed before rewrite",physical.includes("change C c%2=1 at oddRow\n      rw [cForm] at oddRow\n      exact oddRow"));
 add("endpoint goal alias exposed",physical.includes("change C b=9\n    rw [endpointC]\n    exact neutral.2.1"));
 const errors=[...I.log.matchAll(/Core\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1]));
 add("complete exact four error sites",JSON.stringify(errors)===JSON.stringify([137,223,224,320]));
 add("Decidable failure observed",I.log.includes("error: failed to synthesize\n  Decidable"));
 add("first high rewrite failure observed",I.log.includes("10 ≤ nextColumns B N c : Prop"));
 add("odd rewrite failure observed",I.log.includes("nextColumns B N c % 2 = 1 : Prop"));
 add("endpoint alias failure observed",I.log.includes("⊢ nextColumns B N b = 9"));
 return{schema:"p196-297-repair01-current-author-checks-v1",source:I.current_pin,full_audit:I.audit_pin,rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),old_suites:0,scalar_suite_reruns:0,native:0};
}