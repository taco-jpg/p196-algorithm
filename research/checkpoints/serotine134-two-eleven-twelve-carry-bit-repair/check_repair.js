function checkCarryBitRepair(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,f)=>{try{checks.push({name,passed:!!f()});}catch(e){checks.push({name,passed:false,error:String(e)});}};
 const pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const full=s.slice(m.index,ms[i+1]?.index??s.indexOf("\nend ",m.index));const cut=full.indexOf(":=");return{name:m[3],private:!!m[1],full,header:full.slice(0,cut),raw:full.slice((m[1]??"").length+m[2].length+1+m[3].length,cut)};});};
 const before=decls(I.before),now=decls(I.current),pub=now.filter(d=>!d.private);
 const ex=[...I.audit.matchAll(/^example\b/gm)].map(m=>I.audit.slice(m.index+7,I.audit.indexOf(":=",m.index)));
 test("complete baseline source pin",()=>pin(I.before,I.before_pin));
 test("complete current source pin",()=>pin(I.current,I.current_pin));
 test("complete original audit pin",()=>pin(I.audit,I.audit_pin));
 test("baseline actual Git leaf",()=>I.baseline_binding.leaf.sha===I.before_pin.git_blob&&I.baseline_binding.leaf.size===I.before_pin.bytes);
 test("current actual Git leaf",()=>I.source_binding.leaf.sha===I.current_pin.git_blob&&I.source_binding.leaf.size===I.current_pin.bytes);
 test("original audit actual Git leaf",()=>I.audit_binding.leaf.sha===I.audit_pin.git_blob&&I.audit_binding.leaf.size===I.audit_pin.bytes&&I.api.audit_origin_commit==="91a31565a10614483cc172fed56048e60f19eb6e");
 test("actual sole retired parent",()=>I.actual_core.parents.length===1&&I.actual_core.parents[0].sha===I.actual_parent.sha&&I.actual_parent.sha==="c5ca3f07fbd75efca60af23682d8953d797fdcba");
 test("exact three added paths",()=>I.actual_delta.length===3&&I.actual_delta.every(d=>d.status==="ADD"&&d.path.startsWith("research/checkpoints/serotine134-two-eleven-twelve-carry-bit-repair/")));
 test("frame before unique",()=>I.before.split(I.frame.before).length===2);
 test("frame after unique",()=>I.current.split(I.frame.after).length===2);
 test("exact whole forward transformation",()=>I.before.replace(I.frame.before,I.frame.after)===I.current);
 test("exact whole inverse transformation",()=>I.current.replace(I.frame.after,I.frame.before)===I.before);
 test("366 byte local insertion delta",()=>I.current_pin.bytes-I.before_pin.bytes===366);
 test("33 declaration inventory",()=>before.length===33&&now.length===33&&eq(before.map(x=>x.name),now.map(x=>x.name)));
 for(let j=0;j<now.length;j++)test("literal declaration header "+now[j].name,()=>now[j].header===before[j].header);
 test("only intended private body changes",()=>eq(now.filter((d,j)=>d.full!==before[j].full).map(d=>d.name),["actual_two_eleven_twelve_impossible"]));
 test("both public bodies entirely literal",()=>pub.length===2&&pub.every(d=>before.find(b=>b.name===d.name).full===d.full));
 test("imports remain exact",()=>eq(I.before.match(/^import .+$/gm),I.current.match(/^import .+$/gm)));
 test("all options remain exact",()=>eq(I.before.match(/^set_option .+$/gm),I.current.match(/^set_option .+$/gm)));
 test("source axiom-print commands remain exact",()=>eq(I.before.match(/^#print axioms .+$/gm),I.current.match(/^#print axioms .+$/gm)));
 test("two explicit full audit examples",()=>pub.length===2&&ex.length===2&&eq(pub.map(d=>d.raw),ex));
 test("raw type lengths 2664 and 19408",()=>eq(pub.map(d=>H(d.raw).bytes),[2664,19408]));
 for(let j=0;j<pub.length;j++){
  const d=pub[j],k=I.api.module+"."+d.name;
  test("four complete maps "+d.name,()=>I.api.raw_public_types[k]===d.raw&&I.api.raw_expanded_types[k]===ex[j]&&I.api.full_public_types[k]===d.raw.trim()&&I.api.full_expanded_types[k]===ex[j].trim());
  test("all prior genuine maps literal "+d.name,()=>["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(f=>I.api[f][k]===I.prior_genuine[f][k]));
  test("nine caller names "+d.name,()=>I.api.explicit_argument_counts[k]===9&&I.api.argument_order[k].length===9&&I.audit.includes(k+"\n    "+I.api.argument_order[k].join(" ")));
  test("raw type pins "+d.name,()=>pin(d.raw,I.api.public_type_pins[k])&&pin(ex[j],I.api.expanded_type_pins[k]));
 }
 test("binary-carry split precedes remainder substitution",()=>I.frame.after.indexOf("by_cases hz : carry (columnSum p L) (L-1) = 0")<I.frame.after.indexOf("rw [hhigh1] at he1 hh1"));
 test("zero case uses explicit remainder bound",()=>I.frame.after.includes("have hmod := Nat.mod_lt (columnSum p L 1 + 1) (by decide : 0 < 10)"));
 test("one case rewrites both correlated equations",()=>I.frame.after.includes("rw [hhigh1] at he1 hh1\n      simp only [Nat.reduceAdd, Nat.reduceMod] at he1\n      omega"));
 test("old nested-quotient rewrite removed only in frame",()=>!I.frame.after.includes("rw [hh1] at he1")&&I.frame.before.includes("rw [hh1] at he1"));
 test("new source identity bound",()=>I.api.source_origin_commit===I.actual_core.sha&&pin(I.current,I.api.source_pin)&&pin(I.audit,I.api.audit_pin));
 test("author-only uncompiled status",()=>I.api.native_acceptance===false&&I.repair.native_acceptance===false&&I.repair.status==="SOURCE_ONLY_UNCOMPILED");
 test("no native original parser census or ref operation",()=>I.repair.operations.native===false&&I.repair.operations.lean===false&&I.repair.operations.original_requests===0&&I.repair.operations.parser_invocations===0&&I.repair.operations.opaque_payload_reads===0&&I.repair.operations.ref_mutations===0&&I.repair.operations.scalar_census===false);
 test("no original or opaque body in complete input",()=>I.no_terminal_log_archive_or_opaque_body===true);
 return {schema:"p196-carry-bit-repair-author-checks-v1",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,native_acceptance:false};
}
