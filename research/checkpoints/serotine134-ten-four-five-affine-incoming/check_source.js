function checkSourcePacket(input, hash, parser) {
  const checks=[];
  function check(id,pass) { checks.push({id,pass:!!pass}); }
  function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function count(s,t) { return s.split(t).length-1; }
  function flat(s) { return s.replace(/\s+/g,""); }
  const s=input.source.content,audit=input.audit.content;
  const ds=parser.declarations(s),by=Object.fromEntries(ds.map(d=>[d.name,d]));
  const pubs=ds.filter(d=>!d.private),examples=parser.auditExamples(audit);
  const fqn=input.module+"."+input.endpoint;
  const p=by[input.endpoint],t=p.raw_type,ft=flat(t),b=p.body;
  function pinned(text,pin) {const h=hash(text);return ["bytes","sha256","git_blob"].every(k=>h[k]===pin[k]);}
  check("complete-source-pin",pinned(s,input.source));
  check("complete-audit-pin",pinned(audit,input.audit));
  check("paired-source-audit-origins",input.source.commit===input.audit.commit&&/^[0-9a-f]{40}$/.test(input.source.commit));
  check("git-aliases",input.source.git_blob===input.source.git_blob_sha1&&input.audit.git_blob===input.audit.git_blob_sha1);
  check("foundation-only-import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  check("audit-current-module-import",same(audit.match(/^import .+$/gm),["import "+input.module]));
  check("namespace-closed",s.includes("namespace "+input.module+"\n")&&s.endsWith("end "+input.module+"\n"));
  check("strict-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)&&audit.includes(x)));
  check("no-unchecked-or-unavailable-tactics",!/\b(sorry|admit|native_decide|by_contra)\b/.test(s));
  check("no-new-axioms-or-opaque",!/^(axiom|opaque)\s/m.test(s));
  check("one-public-sixteen-private",ds.length===17&&pubs.length===1&&ds.filter(d=>d.private).length===16);
  check("exact-public-name",pubs[0].name===input.endpoint);
  check("one-complete-audit-example",examples.length===1);
  check("full-raw-audit-equality",t===examples[0].raw_type);
  check("thirteen-exact-callers",same(parser.explicitArguments(t),["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"])&&input.caller_order.length===13);
  check("audit-direct-application",audit.includes("exact "+fqn+"\n    "+input.caller_order.join(" ")));
  check("source-axiom-print",s.includes("#print axioms "+input.endpoint+"\n"));
  check("audit-axiom-print",audit.includes("#print axioms "+fqn+"\n"));
  check("api-current-source",same(input.api.source,Object.fromEntries(Object.entries(input.source).filter(([k])=>k!=="content"))));
  check("api-current-audit",same(input.api.audit,Object.fromEntries(Object.entries(input.audit).filter(([k])=>k!=="content"))));
  check("api-single-fqn",same(input.api.endpoints,[fqn]));
  check("api-full-public-and-audit-maps",input.api.full_public_types[fqn]===t.trim()&&input.api.full_expanded_types[fqn]===examples[0].raw_type.trim());
  check("api-raw-public-and-audit-maps",input.api.raw_public_types[fqn]===t&&input.api.raw_expanded_types[fqn]===examples[0].raw_type);
  check("api-raw-trim-pins",pinned(t,input.api.type_pin[fqn])&&pinned(t.trim(),input.api.trimmed_type_pin[fqn]));
  check("api-full-argument-order",input.api.explicit_argument_counts[fqn]===13&&same(input.api.argument_order[fqn],input.caller_order));
  check("api-review-native-pending",input.api.native_acceptance===false&&input.api.independent_source_approval===false);
  check("twelve-unique-private-donors",input.donors.length===12&&new Set(input.donors.map(d=>d.name)).size===12);
  for(const d of input.donors) {
    const file=input.donor_files.find(f=>f.commit===d.origin.commit&&f.path===d.origin.path);
    const old=file&&parser.declarations(file.content).find(z=>z.name===d.name);
    check("literal-donor-"+d.name,!!old&&old.private&&by[d.name].private&&old.whole===d.whole&&by[d.name].whole===d.whole);
    check("donor-block-pin-"+d.name,pinned(d.whole,d.pin));
  }
  const accepted=input.accepted_receipts.flatMap(r=>JSON.parse(r.content).accepted);
  input.accepted_receipts.forEach((r,i)=>{
    const j=JSON.parse(r.content);
    check("saved-accepted-receipt-pin-"+i,pinned(r.content,r.pin)&&r.reported_git===r.pin.git_blob);
    check("saved-accepted-receipt-valid-"+i,j.checks_failed===0&&j.transcript_valid===true&&j.full_cohort_native_acceptance===true);
  });
  for(const f of input.donor_files) {
    const rec=accepted.find(r=>r.source_sha256===f.pin.sha256&&r.source_bytes===f.pin.bytes);
    check("donor-file-pin-"+f.key,pinned(f.content,f.pin)&&f.reported_git===f.pin.git_blob);
    check("donor-exact-accepted-source-"+f.key,!!rec&&rec.stage_receipts.length===3&&rec.stage_receipts.every(r=>r.status==="PASS"));
  }
  const z=input.assembly;
  const reconstructed=z.preamble+z.donor_names.map(name=>input.donors.find(d=>d.name===name).whole).join("")+
    z.new_scalars+z.profile_parts.join("")+z.public_parts.join("")+z.footer;
  check("whole-source-reconstruction",reconstructed===s&&z.exact_reconstruction===true);
  check("whole-new-private-set",same(ds.filter(d=>d.private&&!input.donors.some(x=>x.name===d.name)).map(d=>d.name),
    ["growing_four_after_nine","growing_five_after_fourteen","nongrowing_ten_four_five","growing_ten_four_five"]));
  check("only-two-new-scalar-lemmas",z.new_scalars===by.growing_four_after_nine.whole+by.growing_five_after_fourteen.whole);
  check("ng-reuses-all-three-exact-cells",["ng_0_0_10","ng_fourteen_four_second","ng_fourteen_five_third"].every(x=>by.nongrowing_ten_four_five.body.includes(x)));
  check("growth-reuses-head-and-two-new-scalars",["growing_head_ten","growing_four_after_nine","growing_five_after_fourteen"].every(x=>by.growing_ten_four_five.body.includes(x)));
  check("new-growth-third-full-wrap",flat(by.growing_five_after_fourteen.raw_type).includes("(c=0∧x=9∧u=1∧v=1)"));
  check("new-growth-third-complete-cases",["c=0∧x=0∧u=0","c=0∧x=9∧u=1∧v=1","c=1∧x=18∧u=1"].every(x=>flat(by.growing_five_after_fourteen.raw_type).includes(x)));
  check("new-growth-third-binary-splits",by.growing_five_after_fourteen.body.includes("rcases hcCases with rfl | rfl <;> rcases huCases with rfl | rfl"));
  check("new-growth-third-explicit-disjunction",by.growing_five_after_fourteen.body.includes("exact Or.inl")&&count(by.growing_five_after_fourteen.body,"exact Or.inr")===2);
  check("same-high-carry-kept-in-growth-equations",by.growing_ten_four_five.body.includes("(p 2+carry p (L-3))/10")&&by.growing_ten_four_five.body.includes("(p 1+carry p (L-2))%10"));
  check("one-actual-predecessor-selection",count(b,"actual_predecessor k W d hk hcanon hW5")===1&&count(b,"canonical_exists")===0);
  check("minimal-current-guards",ft.includes("(hk:0<k)")&&ft.includes("(hW:4≤W)")&&ft.includes("(hab:a≤1)")&&ft.includes("(hcb:c≤1)"));
  check("all-current-columns",["(h0:columnSumdW0=10)","(h1:columnSumdW1=4+9*a)","(h2:columnSumdW2=5+9*c)"].every(x=>ft.includes(x)));
  check("derived-current-width-six",ft.includes("6≤W∧∃r:Nat→Nat,∃L:Nat,"));
  check("same-canonical-time-and-admissibility",ft.includes("Canonical(orbit196(k-1))rL∧AdmissibleL(columnSumrL)∧5≤L∧"));
  check("same-complete-width-column-joins",ft.includes("nextWidth(columnSumrL)L=W∧(∀i:Nat,i<W→nextColumns(columnSumrL)Li=columnSumdWi)"));
  check("ng-mode-same-width-six",ft.includes("carry(columnSumrL)L=0∧L=W∧6≤L∧"));
  check("ng-exact-prefix",ft.includes("[5,2+4*a,2+10*a+5*c]"));
  check("ng-low-cuts",ft.includes("[0,0,0,a]"));
  check("ng-reflected-cuts",ft.includes("[0,0,a,1-c]"));
  check("ng-six-cut-relation",ft.includes("(L=6→a+c=1)"));
  check("growth-mode-width-selected-a",ft.includes("carry(columnSumrL)L=1∧L+1=W∧a=0∧"));
  check("growth-zero-complete-port",ft.includes("[9,14,0]")&&ft.includes("[0,0,1,0]")&&ft.includes("[1,1,0,h]")&&ft.includes("(L=5→h=1)∧(L=6→h=0)"));
  check("growth-nine-complete-wrap-port",ft.includes("(c=0∧6≤L∧")&&ft.includes("[9,14,9]")&&ft.includes("[1,1,1,1]"));
  check("growth-eighteen-complete-port",ft.includes("(c=1∧∃h:Nat,h≤1∧")&&ft.includes("[9,14,18]")&&ft.includes("[1,1,1,h]")&&ft.includes("(L=5→h=1)∧(L=6→h=1)"));
  check("public-bit-witnesses-bounded",count(ft,"∃h:Nat,h≤1∧")===2);
  check("current-four-reflection-before-selection",b.indexOf("columnSum_symmetric d W 1")<b.indexOf("actual_predecessor k W d"));
  check("ng-five-two-center-parity-clauses",b.includes("hcur.2.2.2.2 2")&&b.includes("have hevenPredecessor := ha.2.2.2.2 2"));
  check("growth-four-reflection-all-three-values",b.includes("columnSum_symmetric r L 1")&&b.includes("rcases hvalues with hx | hx | hx"));
  check("growth-nine-five-parity",b.includes("have hL6 : 6 ≤ L := by")&&b.includes("have heven := ha.2.2.2.2 2"));
  check("typed-six-carry-transport",b.includes("have hh3n : carry (columnSum r L) 3 = 1-c")&&b.includes("have heq : a = 1-c := hl3.symm.trans hh3n"));
  check("explicit-five-six-cut-indices",count(b,"have hi : L-3 = 2")===2&&count(b,"have hi : L-3 = 3")===3);
  check("no-new-width-substitution",!/\bsubst\b/.test(b));
  check("history-one-predecessor",input.history.one_predecessor.selection_count===1&&input.history.one_predecessor.canonical_reselection_after_mode_split===false);
  check("history-two-modes-three-growth-branches",input.history.modes.length===2&&input.history.modes[1].branches.length===3);
  check("history-wrap-not-discarded",input.history.modes[1].branches[1].retained_wrap===true&&input.history.modes[1].branches[1].minimum_width===6);
  const diagnostic=input.scalar_diagnostic;
  check("new-diagnostic-code-pin",pinned(diagnostic.program,diagnostic.program_pin));
  check("recorded-new-only-diagnostic-once",diagnostic.execution_count===1&&diagnostic.result.assignments===228&&diagnostic.result.antecedents===7&&diagnostic.result.failed===0);
  check("diagnostic-two-new-statements",same(diagnostic.result.per_lemma.map(x=>x.name),["growing_four_after_nine","growing_five_after_fourteen"]));
  check("diagnostic-retained-seven-recorded-rows",diagnostic.result.antecedent_rows.length===7&&diagnostic.result.antecedent_rows.every(x=>x.pass===true));
  check("no-production-activity",Object.entries(input.limitations).filter(([k])=>k!=="independent_source_approval").every(([,v])=>v===0));
  check("no-independent-self-approval",input.limitations.independent_source_approval===false);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-author-static-source-checks-v1",status:failed.length?"BLOCKED":"PASS",
    source_commit:input.source.commit,module:input.module,source_pin:hash(s),audit_pin:hash(audit),
    checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,
    new_scalar_diagnostic_reexecuted:false,native_invocations:0,original_endpoint_requests:0,
    binary_reads:0,validator_or_intake_invocations:0,ref_actions:0,independent_source_approval:false,
    limitations:"These reproducible checks authenticate text, complete public types, literal accepted donors, saved receipt ties, and the explicit history/cut contract. They do not compile Lean, repeat any scalar diagnostic, or establish native acceptance."};
}
