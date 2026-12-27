function checkRepair(I, H, L) {
  const checks=[];
  const P=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(const [name,r] of Object.entries(I.records)){
    const p=H(r.content);
    P(name+": complete UTF8",r.complete===true);
    for(const k of ["bytes","git_blob","sha256"])P(name+": "+k,p[k]===r[k]);
    P(name+": actual path blob",r.binding.entry.sha===r.git_blob);
    P(name+": immutable source commit",/^[0-9a-f]{40}$/.test(r.commit));
  }
  const a=I.records.before_source.content,b=I.candidate.content;
  const da=L.declarationList(a),db=L.declarationList(b);
  P("before source exact measured digest",H(a).sha256==="93aebe528f318812e7c0e8c7f21b63f18c57f6a192c686a5c44cbe895df9478e");
  P("before source 20206 bytes",H(a).bytes===20206);
  P("candidate all three pins",eq(H(b),{bytes:I.candidate.bytes,sha256:I.candidate.sha256,git_blob:I.candidate.git_blob}));
  P("17 declaration identities retained",da.length===17&&db.length===17&&eq(da.map(x=>x.name),db.map(x=>x.name)));
  const target="growing_four_even_third";
  for(let j=0;j<da.length;j++){
    P(da[j].name+": full header exact",da[j].raw_type===db[j].raw_type&&da[j].kind===db[j].kind&&da[j].private===db[j].private);
    if(da[j].name!==target)P(da[j].name+": whole declaration exact",da[j].whole===db[j].whole);
  }
  const oa=da.find(d=>d.name===target),nb=db.find(d=>d.name===target);
  P("one actual private body replacement",oa.private&&nb.private&&oa.body!==nb.body);
  P("whole forward replacement exact",a.replace(oa.whole,nb.whole)===b);
  P("whole inverse exact",b.replace(nb.whole,oa.whole)===a);
  P("saved complete before frame exact",I.delta.before===oa.whole);
  P("saved complete after frame exact",I.delta.after===nb.whole);
  P("before frame three pins",eq(H(oa.whole),I.delta.before_pin));
  P("after frame three pins",eq(H(nb.whole),I.delta.after_pin));
  P("outside private declaration exact",a.slice(0,oa.start)===b.slice(0,nb.start)&&a.slice(oa.end)===b.slice(nb.end));
  P("source byte delta is 1225",H(b).bytes-H(a).bytes===1225);
  P("candidate source bytes 21431",H(b).bytes===21431);
  const pa=da.filter(d=>!d.private),pb=db.filter(d=>!d.private);
  const audits=L.auditList(I.records.audit.content);
  P("one public endpoint",pa.length===1&&pb.length===1);
  P("public exact endpoint name",pb[0].name==="actual196_four_eleven_even_third_incoming_profile");
  P("whole public proof and declaration exact",pa[0].whole===pb[0].whole);
  P("one literal imported audit",audits.length===1);
  P("raw public and audit type byte-identical",pb[0].raw_type===audits[0].raw_type);
  P("public raw 2911 bytes",H(pb[0].raw_type).bytes===2911);
  P("public trimmed 2905 bytes",H(pb[0].raw_type.trim()).bytes===2905);
  const callers=["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"];
  P("all 13 caller arguments exact",eq(L.binderInfo(pb[0].raw_type).arguments,callers));
  P("literal audit caller application exact",audits[0].body.trim()==="by\n  exact "+I.endpoint+" "+callers.join(" "));
  const imports=t=>Array.from(L.masked(t).matchAll(/^import\s+([^\n]+)/gm),m=>m[1].trim());
  const opts=t=>Array.from(t.matchAll(/^set_option\s+([^\n]+)/gm),m=>m[1]);
  P("Foundation-only import unchanged",eq(imports(a),imports(b))&&eq(imports(b),["P196.Foundations.LychrelDigitSums"]));
  P("audit imports exact selected module",eq(imports(I.records.audit.content),[I.module]));
  P("every source option unchanged",eq(opts(a),opts(b)));
  P("no recursion or heartbeat increase",b.includes("set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
  for(const name of ["DecimalDigits","FoldedDecimal","Lychrel196"])P("standalone audit opens "+name,I.records.audit.content.includes("open DecimalDigits FoldedDecimal Lychrel196"));
  for(const [name,t] of [["source",b],["audit",I.records.audit.content]]){
    P(name+": strict autoImplicit",t.includes("set_option autoImplicit false"));
    P(name+": strict async",t.includes("set_option Elab.async false"));
    P(name+": exactly one axiom print",(t.match(/^#print axioms /gm)||[]).length===1);
    P(name+": no admission or unsafe/native proof",!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(L.masked(t)));
  }
  P("old five bit-split product retained as history",["hbCases","hcCases","huCases","hvCases","htCases"].every(n=>oa.body.includes("rcases "+n+" with rfl | rfl")));
  P("old global simp_all retained as history",oa.body.includes("simp_all <;> omega"));
  P("new proof has no global simp_all",!/\bsimp_all\b/.test(nb.body));
  P("new proof has no all-goal tactic sequence",!nb.body.includes("<;>"));
  P("new proof does not split c or t",!/\b(?:hcCases|htCases)\b/.test(nb.body));
  P("new proof has three controlled rcases", (nb.body.match(/\brcases\b/g)||[]).length===3);
  P("new proof has three explicit left constructors",(nb.body.match(/exact Or\.inl/g)||[]).length===3);
  P("new proof has one explicit right constructor",(nb.body.match(/exact Or\.inr/g)||[]).length===1);
  for(const statement of [
    "have hlowEq : (x+u)%10 + 10*l = x+u := by omega",
    "have hbackLo : 10*v ≤ x+t := by omega",
    "have hbackHi : x+t < 10*v+10 := by omega",
    "have hres : (7+v)%10 = 7+v := by omega",
    "have hres : (16+v)%10 = 6+v := by omega",
    "have hres : (18+v)%10 = 8+v := by omega",
    "have hlv : l = v := by omega",
    "have hx : x = 1+2*c+9*v := by omega"
  ])P("explicit scalar statement: "+statement,nb.body.includes(statement));
  P("numeric simplification confined to three emission facts",(nb.body.match(/simpa only/g)||[]).length===3&&!nb.body.includes("at *"));
  const peer=JSON.parse(I.records.prior_genuine.content);
  P("prior review binds exact old source",peer.source.sha256===H(a).sha256&&peer.source.bytes===H(a).bytes&&peer.source.git_blob===H(a).git_blob);
  P("prior review binds same audit",peer.audit.sha256===I.records.audit.sha256&&peer.audit.git_blob===I.records.audit.git_blob);
  P("prior review preserves exact raw public map",peer.raw_public_types[I.endpoint]===pb[0].raw_type);
  P("prior genuine not treated as native acceptance",peer.native_acceptance===false&&I.diagnosis.prior_genuine_is_not_native_acceptance);
  const r=JSON.parse(I.records.saved_result.content),z=JSON.parse(I.records.saved_latches.content);
  P("saved result run/head identity",r.identity.run_id===52076345576&&r.identity.head==="121280a017c000da4cc4aa285994e7838b57d05e");
  P("saved parser 1277/0 consumed without rerun",r.checks_passed===1277&&r.checks_failed===0&&I.operation_scope.original_parser_invocations===0);
  P("12 modules/full13 accepted",r.accepted_module_count===12&&r.accepted_endpoint_count===13&&r.accepted.length===12);
  P("only failed module is selected FourEven",eq(r.partition.failed,[I.module]));
  P("no unattempted or incomplete modules",r.partition.unattempted.length===0&&r.partition.incomplete_unaccepted.length===0);
  const failed=r.stages.filter(s=>s.status!=="PASS");
  P("one failed source compilation",failed.length===1&&failed[0].module===I.module&&failed[0].kind==="compile");
  P("measured returncode minus six",failed[0].returncode===-6&&!failed[0].timed_out&&!failed[0].interrupted);
  P("failed source before/after exact old pin",failed[0].source_hashes_before[I.module]===H(a).sha256&&failed[0].source_hashes_after[I.module]===H(a).sha256);
  P("failed module has no object",failed[0].object_hashes_before[I.module]===null&&failed[0].object_hashes_after[I.module]===null);
  P("12 accepted modules expressly excluded",eq(z.accepted_modules_excluded_from_future_recompilation,r.partition.accepted));
  P("root original/parser latches closed once",z.terminal.state==="CLOSED"&&z.terminal.count===1&&z.parser.state==="CLOSED"&&z.parser.count===1);
  P("all payload latches unread",z.artifact_payloads.every(x=>x.state==="UNREAD"&&x.requests===0));
  P("actual retirement is sole activation child",I.base_metadata.sha===I.base&&eq(I.base_metadata.parents.map(x=>x.sha),[r.identity.head]));
  P("diagnosis does not invent failure location",I.diagnosis.measured_location===null);
  P("native and parsing claims remain pending",I.diagnosis.native_acceptance===false&&I.diagnosis.lean_parse_verified===false);
  P("authorship distinguishes original and repair",I.authors.original_source==="Root95"&&I.authors.current_private_body==="Incoming / incoming_repair_gate");
  for(const [k,v] of Object.entries(I.operation_scope))P("operation count "+k+" is zero",v===0);
  const passed=checks.filter(x=>x.pass).length, failedChecks=checks.filter(x=>!x.pass);
  return {schema:"p196-four-even-structured-repair-author-checks-v1",status:failedChecks.length?"BLOCKED":"STATIC_SOURCE_REPAIR_PASS_NATIVE_PENDING",checks_passed:passed,checks_failed:failedChecks.length,checks,blockers:failedChecks.map(x=>x.name),declarations:db.length,unchanged_headers:17,unchanged_whole_other_declarations:16,full_types:1,callers:13,raw_type_bytes:2911,trimmed_type_bytes:2905,source_pin:H(b),audit_pin:H(I.records.audit.content),native_acceptance:false,lean_parse_verified:false,mathematical_discovery_credit:false};
}