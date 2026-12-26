// Pure source and JSON metadata checks. No Lean, Python, checker, fixture or trace is evaluated.
function validateLookupClauseCaptureSource(input, describe) {
  const checks=[];
  function check(name,pass){checks.push({name,pass:!!pass});}
  const s=input.source;
  check("exact source identity",JSON.stringify(describe(s))===JSON.stringify(input.source_pin));
  check("one accepted direct import",JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation"]));
  const names=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
  check("three concrete public endpoints",JSON.stringify(names)===JSON.stringify(["checked_prefix_capture","checked_acceptance_capture","checked_acceptance_same_assignment"]));
  check("general tape lemma remains private",s.includes("private theorem checked_capture_exact "));
  for(const name of names){
    check("one fresh axiom print: "+name,s.split("#print axioms "+name+"\n").length-1===1);
    const start=s.indexOf("theorem "+name+" "),end=s.indexOf(" := by",start);
    const header=s.slice(start,end)+"\n",row=input.statements.statements[name];
    check("statement bytes: "+name,header===row.text);
    const pin=describe(header);
    check("statement pin: "+name,pin.sha256===row.sha256&&pin.git_blob===row.git_blob&&pin.bytes===row.bytes);
  }
  check("no proof placeholder or native decide",!/\b(?:sorry|admit|native_decide)\b/.test(s));
  check("no custom axiom",!/^\s*(?:axiom|constant)\s/m.test(s));
  check("no subject execution directive",!/#eval|\brun_tac\b|\bIO\.|\bunsafe\b/.test(s));
  check("strict linter not disabled",!/set_option\s+linter\./.test(s));
  check("bounded existing elaboration options",s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option maxHeartbeats 4000000"));
  function definition(name){
    const re=new RegExp("^(?:private )?def "+name+"\\b","m"),m=re.exec(s);
    if(!m)throw Error("missing definition "+name);
    const tail=s.slice(m.index),next=tail.slice(1).search(/\n(?:private )?(?:def|theorem|inductive|structure|abbrev)\s/);
    return next<0?tail:tail.slice(0,next+1);
  }
  const state=definition("stateProgram"),transition=definition("transitionProgram"),
    acceptance=definition("acceptanceProgram"),row=definition("acceptanceRowProgram"),
    prefix=definition("prefixProgram"),emit=definition("emitCheck"),checker=definition("checkFrom");
  check("one-hot reads complete vector before emits",state.includes("(stateKeys N xs).map ExpectedEvent.get ++\n    (stateBody N xs).map ExpectedEvent.emit"));
  check("no one-hot pair getter",((state.match(/\.get\b/g)||[]).length)===1);
  check("three transition getter occurrences",((transition.match(/\.get\b/g)||[]).length)===3);
  check("transition getter order",transition.includes("[.get (.s (letters parent) a.val), .get (.d a.val q.val b.val),\n   .get (.s (letters parent ++ [q.val]) b.val),"));
  check("transition signs and order",transition.includes(".emit [(.s (letters parent) a.val, false), (.d a.val q.val b.val, false),\n     (.s (letters parent ++ [q.val]) b.val, true)]"));
  check("q outer r inner",definition("childProgram").includes("(List.finRange N).flatMap fun a =>\n      (List.finRange N).flatMap fun b => transitionProgram parent q a b"));
  check("prefix hit silence",prefix.includes("if letters (q :: parent) ∈ cached then []"));
  check("prefix parent first",prefix.includes("prefixProgram N cached parent ++ childProgram N parent q"));
  check("empty prefix cache branch",prefix.includes("| [] => if [] ∈ cached then [] else stateProgram N []"));
  check("four acceptance row getter occurrences",((row.match(/\.get\b/g)||[]).length)===4);
  check("separate forward-backward s getter",row.split(".get (.s (letters rev) a.val)").length-1===2);
  check("separate forward-backward e getter",row.split(".get (.e a.val slot.val)").length-1===2);
  check("forward acceptance sign",row.includes("(.accept (letters rev) (nativeCenter slot), false), (.e a.val slot.val, true)"));
  check("backward acceptance sign",row.includes("(.accept (letters rev) (nativeCenter slot), true), (.e a.val slot.val, false)"));
  check("one acceptance ID getter",((acceptance.match(/\.get\b/g)||[]).length)===1);
  check("acceptance getter after prefix",acceptance.includes("(prefixProgram N cachedPrefixes rev ++\n      [.get (.accept (letters rev) (nativeCenter slot))])"));
  check("acceptance word hit silence",acceptance.includes("if wordKey rev slot ∈ cachedWords then []"));
  check("ledger return is actual observed value",checker.includes("checkFrom pool ((actual, value) :: ledger) todo rest"));
  check("per-occurrence key positivity and same final pool",checker.includes("decide (actual = key ∧ 0 < value ∧ value = pool actual)"));
  check("emit is reconstructed from ledger",emit.includes("match resolveClause ledger expected with")&&emit.includes("decide (observed = signedClause clause)"));
  check("unseen key emission refuses",emit.includes("| none => false"));
  check("exact complete event shape",checker.includes("| [], [] => true")&&checker.includes("| _, _ => false"));
  check("signed polarity convention",definition("signedLiteral").includes("if literal.2 then Int.ofNat literal.1 else -Int.ofNat literal.1"));
  check("same assignment reused directly",s.includes("acceptance_delta_preserves_same_assignment M rc x pool label\n      cachedPrefixes cachedWords rev slot hkeys old hold"));
  check("no replacement semantic witness",!s.includes("concrete_strengthened_witness")&&!s.includes("Classical.choose"));
  const py=input.python;
  check("pinned Python source",describe(py).sha256==="63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df");
  for(const line of ["def v(self,*key): return self.ids.id(key)","if w in self.prefixes:return","if w:self.prefix(w[:-1])","self.onehot([self.s(w,q) for q in range(self.k)])","self.clause([-self.s(w[:-1],q),-self.d(q,w[-1],r),self.s(w,r)])","if w in self.words:return self.words[w]","self.prefix(w[0]); a=self.v('accept',w); self.words[w]=a","terminal=0 if w[1] is None else w[1]+1","self.clause([-self.s(w[0],q),-a,self.e(q,terminal)])","self.clause([-self.s(w[0],q),a,-self.e(q,terminal)])"])
    check("literal Python correspondence: "+line,py.includes(line));
  check("accepted Prefix bytes exact",describe(input.prefix_source).sha256==="a21897e7e0d3da0afb4bd96c712fcceaab21c18f3b41ec2c575cbf80085537ba");
  check("genuine Prefix FULL",input.prefix_full.full_kernel_acceptance===true&&input.prefix_full.status==="PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_ORIGINAL_FULL_ACCEPTANCE");
  check("Prefix FULL same source",input.prefix_full.source_sha256===describe(input.prefix_source).sha256);
  check("same accepted Prefix object",input.prefix_full.object_sha256==="674d2e99171821fc20501480760414cf398854d6a1185ec8ffcf8367918ab81c");
  const inv=input.inventory;
  check("31 accepted no pending closure32",inv.modules.length===31&&inv.accepted_import_module_count===31&&inv.pending_import_module_count===0&&inv.target_closure_module_count===32);
  const modules=new Set(inv.modules.map(x=>x.module));
  check("all imported module names unique",modules.size===31);
  check("no Edge CacheTrace or Canonical dependency",![...modules].some(x=>/EdgeAcceptanceContinuation|NativeAcceptanceCacheTrace|NativeCanonicalCacheKey|NativeEdgeAdmissionBridge/.test(x)));
  for(const row of inv.modules){
    check("original accepted row unchanged: "+row.module,JSON.stringify(row)===JSON.stringify(input.previous_accepted_rows.find(x=>x.module===row.module)));
    check("source object identity complete: "+row.module,Number.isSafeInteger(row.source_bytes)&&row.source_bytes>0&&Number.isSafeInteger(row.object_bytes)&&row.object_bytes>0&&/^[0-9a-f]{64}$/.test(row.source_sha256)&&/^[0-9a-f]{64}$/.test(row.object_sha256));
    for(const dep of row.direct_p196_imports||[])check("closed dependency: "+row.module+" -> "+dep,modules.has(dep));
  }
  let forward=input.initial_source;
  for(const [i,e] of input.internal_edits.entries()){check("single internal forward "+i,forward.split(e.before).length-1===1);forward=forward.replace(e.before,e.after);}
  check("internal source history forward exact",forward===s);
  let inverse=s;
  for(const [i,e] of [...input.internal_edits].reverse().entries()){check("single internal inverse "+i,inverse.split(e.after).length-1===1);inverse=inverse.replace(e.after,e.before);}
  check("internal source history inverse exact",inverse===input.initial_source);
  check("source stays uncompiled",input.record.target_compiled===false&&input.record.execution_authorized===false);
  check("actual proof and capture fields null",["actual_object","actual_compile_receipt","actual_official_receipt","actual_axiom_audits","source_api_review","actual_capture","actual_capture_check_result","actual_pool_snapshot","native_enablement"].every(k=>input.record[k]===null));
  check("zero author execution and mutation counters",["subject_calls","compiler_calls","proof_calls","fixture_calls","original_intake_calls","workflow_activation_calls","ref_mutations"].every(k=>input.record[k]===0));
  return {schema:"p196-native-lookup-clause-capture-author-source-metadata-validation-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA_ONLY",checks:checks.length,failed_checks:checks.filter(x=>!x.pass).length,all_checks_pass:checks.every(x=>x.pass),subject_calls:0,compiler_calls:0,proof_calls:0,fixture_calls:0,original_intake_calls:0,results:checks};
}
