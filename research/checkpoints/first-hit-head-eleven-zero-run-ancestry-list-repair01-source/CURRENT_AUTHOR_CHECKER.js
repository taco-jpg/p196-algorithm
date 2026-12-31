function checkZeroRunRepair(i,H){
 const checks=[];const ok=(name,value)=>{if(!value)throw Error(name);checks.push({name,pass:true});};
 const parsed=JSON.parse(i.delta.raw), prior=JSON.parse(i.prior_peer.raw);
 for(const k of ["old_source","source","audit","delta","log","prior_peer","fast_pred","zero_a","zero_second"]){
   const p=H.fingerprint(i[k].raw);ok("whole exact input "+k,p.git_blob_sha1===i[k].pin.git_blob_sha1&&p.sha256===i[k].pin.sha256&&p.bytes===i[k].pin.bytes);
 }
 ok("two exact private bodies",parsed.edits.length===2&&parsed.edits.map(x=>x.declaration).join("|")==="first_prefix_rows|second_prefix_rows");
 let forward=i.old_source.raw;for(const e of parsed.edits){ok("unique preimage "+e.declaration,forward.split(e.before).length===2);forward=forward.replace(e.before,e.after);}
 ok("whole forward reconstruction",forward===i.source.raw);
 let inverse=i.source.raw;for(const e of parsed.edits){ok("unique successor "+e.declaration,inverse.split(e.after).length===2);inverse=inverse.replace(e.after,e.before);}
 ok("whole inverse reconstruction",inverse===i.old_source.raw);
 ok("delta exact source bindings",parsed.original_source.git_blob_sha1===i.old_source.pin.git_blob_sha1&&parsed.current_source.git_blob_sha1===i.source.pin.git_blob_sha1);
 ok("full audit unchanged",parsed.unchanged_full_literal_audit.git_blob_sha1===i.audit.pin.git_blob_sha1&&prior.full_literal_audit.git_blob_sha1===i.audit.pin.git_blob_sha1);
 function declarations(raw){const matches=[...raw.matchAll(/^(private )?(theorem|def)\s+([A-Za-z0-9_]+)/gm)];return matches.map((m,j)=>{const text=raw.slice(m.index,j+1<matches.length?matches[j+1].index:raw.length);const cut=text.indexOf(":=");if(cut<0)throw Error("Declaration delimiter");return {name:m[3],kind:m[2],private:!!m[1],header:text.slice(0,cut),text};});}
 const a=declarations(i.old_source.raw),b=declarations(i.source.raw);
 ok("declaration inventory",a.length===b.length&&a.map(d=>d.name).join("|")===b.map(d=>d.name).join("|"));
 for(let j=0;j<a.length;j++){ok("same full header "+a[j].name,a[j].header===b[j].header);if(!parsed.changed_private_bodies.includes(a[j].name))ok("unchanged whole declaration "+a[j].name,a[j].text===b[j].text);}
 const publics=b.filter(d=>d.kind==="theorem"&&!d.private);
 ok("four original public endpoints",publics.length===4);
 ok("original eight source outputs",i.source.raw.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l)).length===8);
 ok("original eight literal outputs",i.audit.raw.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l)).length===8);
 const changed=parsed.edits.map(x=>x.after).join("\n");
 ok("no proof bypass introduced",!/(?:\bsorry\b|\badmit\b|native_decide|\baxiom\b|unsafe|set_option)/.test(changed));
 ok("only retained symbolic run supplier",changed.split("Direct196Overflow.ZeroGapA.no_run m []").length-1===2);
 ok("only retained overflow run suppliers",changed.includes("(retainedSecondGrowingRuns m []).1")&&changed.includes("(retainedSecondGrowingRuns m []).2"));
 ok("explicit noPred empty base at both callers",changed.split("have noBase : noPred2 [] 0 0=[[]] := rfl").length-1===2);
 ok("explicit zero overflow empty base",changed.includes("have zeroBase : ovTailPred2 [] 0 0 0=[[]] := rfl"));
 ok("explicit nine overflow empty base",changed.includes("have nineBase : ovTailPred2 [] 9 1 1=[[]] := rfl"));
 ok("four explicit singleton map simplifications",changed.split("List.map_cons,List.map_nil").length-1===4);
 ok("nine exact definitional closures",changed.match(/\brfl\b/g).length===9);
 const names=["first_prefix_rows","second_prefix_rows"];
 for(const name of names){const original=a.find(x=>x.name===name),current=b.find(x=>x.name===name);ok("private original result "+name,original.private&&current.private&&original.header===current.header);}
 ok("empty noPred defining equation",i.fast_pred.raw.includes("| [], _, _ => [[]]"));
 ok("overflow empty defining equation",i.fast_pred.raw.includes("cond (Nat.beq (a / 10) y || Nat.beq ((a + 1) / 10) y) [[]] []"));
 ok("headPos defining equation",i.fast_pred.raw.includes("def headPos (s : List Nat) : Bool := Nat.blt 0 (s.headD 0)"));
 ok("overflow head bound defining guard",i.fast_pred.raw.includes("cond (Nat.blt 0 v && Nat.ble v 10)"));
 ok("retained arbitrary no-run header",i.zero_a.raw.includes("theorem no_run (m : Nat) (p : List Nat)"));
 ok("retained arbitrary overflow-run header",i.zero_second.raw.includes("private theorem overflow_runs (m : Nat) (p : List Nat)"));
 const errors=[...i.log.raw.matchAll(/\.lean:(\d+):(\d+): error:/g)].map(m=>({line:+m[1],column:+m[2]}));
 ok("complete nine measured diagnostics",errors.length===9);
 ok("all measured locations in changed bodies",errors.every(x=>x.line>=81&&x.line<=115));
 ok("all measured locations exact",errors.map(x=>x.line).join(",")==="83,84,81,97,99,101,102,107,95");
 ok("log complete pin binding",parsed.actual_failure.complete_log.git_blob_sha1===i.log.pin.git_blob_sha1&&i.log.pin.bytes===6161);
 ok("prior genuine source authority retained",prior.source.git_blob_sha1===i.old_source.pin.git_blob_sha1&&prior.current_comparisons===157);
 return {status:"PASS_FOCUSED_CURRENT_AUTHOR_REPAIR_CHECKS",current_comparisons:checks.length,checks,declaration_count:b.length,public_count:publics.length,changed_private_bodies:2,unchanged_declarations:b.length-2,actual_error_locations:errors,arithmetic_enumerations:0,inverse_searches:0,native:0,old_suite_replays:0};
}
