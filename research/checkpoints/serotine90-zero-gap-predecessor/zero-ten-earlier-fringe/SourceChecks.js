function verifyActualEarlierFringe436(I,U) {
  const checks=[],ok=(name,value)=>checks.push({name,pass:value===true});
  const body=k=>I.pool[I.roles[k]].body,rec=k=>I.pool[I.roles[k]].record;
  const compact=s=>s.replace(/\s+/g,"");
  for(const k of ["source","audit","parent_source","parent_audit","core_source","core_audit","construction","map"]){
    const actual=U.rawIdentity(U.utf8Encode(body(k),33554432));
    ok("exact body "+k,JSON.stringify(actual)===JSON.stringify(rec(k)));
  }
  const s=body("source"),a=body("audit"),core=body("core_source"),C=I.composition;
  ok("exact original8 binders",s.includes("theorem "+C.endpoint+C.original_binders+" :\n"));
  ok("whole parent result retained",s.includes("("+C.parent_result+"\n    ) ∧\n"));
  ok("exact strengthened consequence",s.includes(C.consequence+" := by\n"));
  ok("full8 imported audit",a.includes("example"+C.original_binders+" :\n    "+C.result+" := by\n"));
  ok("full17 imported audit",a.includes("example"+C.applied_binders+" :\n    "+C.applied_result+" := by\n"));
  ok("exact audit public query",a.includes("#print axioms "+C.namespace+"."+C.endpoint));
  ok("two imported examples",(a.match(/^example\b/gm)||[]).length===2);
  ok("one new public theorem",(s.match(/^theorem\b/gm)||[]).length===1);
  ok("no private helper added",(s.match(/^private theorem\b/gm)||[]).length===0);
  ok("canonical parent call",s.includes("have hParent := "+C.parent_endpoint+"\n"));
  ok("one predecessor call",(s.split(C.core_endpoint).length-1)===1);
  ok("ordered eight core arguments",s.includes("(columnSum b K) K hB hK4 hOut0 hOut1 hOut2 hOut3"));
  ok("four actual map operands",[0,1,2,3].every(k=>s.includes("hBToA "+k+" h"+k+"N")));
  ok("K room comes from29",s.includes("Nat.le_trans (by decide : 4≤29) hK29"));
  ok("map domain is N",[0,1,2,3].every(k=>s.includes("have h"+k+"N : "+k+"<N := Nat.lt_of_lt_of_le (by decide : "+k+"<4) hN4")));
  ok("zero child prefix",s.includes("(hBToA 0 h0N).trans hAZero"));
  ok("two child-one phases",s.includes("hSix.1")&&s.includes("hFifteen.1"));
  ok("second child prefix",s.includes("(hBToA 2 h2N).trans hATwo"));
  ok("third child prefix",s.includes("(hBToA 3 h3N).trans hAThree"));
  ok("exact one phase rewrite",s.includes("simpa only [hBToA 1 h1N] using hFringe"));
  ok("both full88 witness vectors",C.parent_names.length===88&&[C.obtain_tuple,C.refine_tuple].every(x=>s.includes(x)));
  ok("retained central conditional",C.consequence.includes(C.midpoint_conditional));
  ok("exact core result transport",compact(C.transported_core_result)===compact(C.new_result));
  ok("whole selected core public header",core.includes(C.core_header+" := by"));
  ok("full core audit statement",body("core_audit").includes(C.core_audit_example));
  ok("public proof solver-free",!/(?:\bomega\b|\bsorry\b|\badmit\b|\bunsafe\b)/.test(C.public_proof));
  ok("only two selected imports",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(C.imports));
  const inv=JSON.parse(body("construction"));
  for(const pair of inv.pairs){
    const before=inv.pool[pair.before].body,after=inv.pool[pair.after].body;
    ok("forward "+pair.path,before.slice(0,pair.offset)+pair.inserted+before.slice(pair.offset+pair.removed.length)===after);
    ok("inverse "+pair.path,after.slice(0,pair.offset)+pair.removed+after.slice(pair.offset+pair.inserted.length)===before);
  }
  return {schema:"p196-actual-earlier-fringe-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",count:checks.length,passed:checks.filter(x=>x.pass).length,checks,native_calls:0,lean_calls:0,ancestor_gate_calls:0,qualification:"New literal composition observations only; no theorem or runtime execution."};
}
