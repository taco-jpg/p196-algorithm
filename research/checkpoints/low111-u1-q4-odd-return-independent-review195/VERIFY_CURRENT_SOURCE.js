function verifyQ4OddReturnSource(input,H,L,AST){
 const {files,rows}=input,records=[];const check=(name,pass)=>records.push({name,pass:!!pass});
 const f=p=>files["candidate/"+p],j=p=>JSON.parse(f(p)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=f("source/OneEightLow111OneFourOddReturn.lean"),audit=f("source/OneEightLow111OneFourOddReturnAudit.lean");
 const ds=L.decls(source),as=L.decls(audit),pub=ds.filter(d=>d.kind==="theorem"&&!d.private);
 const templates=JSON.parse(files["INDEPENDENT_LITERAL_TEMPLATES.json"]);
 const expand=s=>{for(let i=0;i<16;i++){const n=L.expandAliases(s,templates);if(n===s)return s;s=n;}throw Error("expansion did not close");};
 check("source:expected-full-identity",H.fingerprint(source).sha256==="784e584d26e838fb3cd291a37e11c5e3a9efc2d5d2403c98bc90b6e38bd36992"&&H.fingerprint(source).bytes===17008);
 check("audit:expected-full-identity",H.fingerprint(audit).sha256==="06f81c965cff3c4eb4b4c509cacd24cc5832bbf5375617eb5e946499d60f7178"&&H.fingerprint(audit).bytes===7833);
 check("source:exact-direct-imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111OneUpperEntry","NineOneTwoFourFutureEntry"]));
 check("audit:single-current-import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111OneFourOddReturn"]));
 check("source:two-public-theorems",pub.length===2);
 check("source:three-private-theorems",ds.filter(d=>d.kind==="theorem"&&d.private).length===3);
 check("source:two-state-definitions",ds.filter(d=>d.kind==="def").length===2);
 check("source:no-trust-bypass",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\b|\bnative_decide\b|\bby_contra\b)/.test(source+audit));
 check("source:implicit-and-async-disabled",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
 const names=["same_upper_high_trq_finite_odd_return","same_low111_one_q_four_finite_odd_return"];
 check("source:public-names",eq(pub.map(d=>d.name),names));
 check("source:arities25-26",eq(pub.map(d=>L.telescope(d.header).args.length),[25,26]));
 check("audit:two-literal-names",eq(as.map(d=>d.name),names.map(n=>"literal_"+n)));
 check("source:queries",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names)&&!/^#check/m.test(source));
 check("audit:paired-queries",eq([...audit.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),names.flatMap(n=>[["check","literal_"+n],["print axioms","literal_"+n]])));
 for(const d of pub){
  const a=as.find(x=>x.name==="literal_"+d.name),s=L.telescope(d.header),at=L.telescope(a.header);
  const raw=d.header.slice(("theorem "+d.name).length),expanded=expand(raw),et=L.telescope("theorem expanded"+expanded);
  check("literal:argument-names:"+d.name,eq(s.args,at.args));
  check("literal:binder-count:"+d.name,et.groups.length===at.groups.length);
  for(let i=0;i<et.groups.length;i++){
   const x=et.groups[i],y=at.groups[i],xi=x.indexOf(":"),yi=y.indexOf(":");
   check("literal:binder:"+d.name+":"+i,eq(AST(x.slice(xi+1,-1)),AST(y.slice(yi+1,-1))));
  }
  check("literal:complete-result:"+d.name,eq(AST(et.result),AST(at.result)));
  check("literal:direct-exact-application:"+d.name,a.body.trim()==="by\n  exact "+d.name+" "+s.args.join(" "));
  for(const alias of Object.keys(templates))check("literal:no-hidden-alias:"+d.name+":"+alias,!new RegExp("\\b"+alias+"\\b").test(a.header));
 }
 const old=L.decls(f("reference/OneEightLow111OneUpperEntry.lean")).find(d=>d.name==="same_one_upper_entry");
 const oldAudit=L.decls(f("reference/OneEightLow111OneUpperEntryAudit.lean")).find(d=>d.name==="literal_same_one_upper_entry");
 const wrapper=pub[1],wa=as[1];
 check("old26:source-telescope-byte-exact",L.telescope(wrapper.header).telescope===L.telescope(old.header).telescope);
 check("old26:literal-telescope-byte-exact",L.telescope(wa.header).telescope===L.telescope(oldAudit.header).telescope);
 check("old26:Q4-conclusion-only",L.telescope(wrapper.header).result.startsWith("nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →"));
 const frame=ds.find(d=>d.name==="UpperHighTRQFrame"),ret=ds.find(d=>d.name==="UpperHighTRQFirstReturn");
 check("frame:same-upper-low100-high111",L.compact(frame.body)===L.compact("UpperMismatch P W s ∧ carry U (s+1)=1 ∧ carry (nextColumns U L) (s+1)=0 ∧ carry (nextColumns (nextColumns U L) L) (s+1)=0 ∧ carry (nextColumns U L) (L-(s+1))=1 ∧ carry (nextColumns (nextColumns U L) L) (L-(s+1))=1 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1"));
 check("return:same-finish-and-base",ret.body.includes("∃ finish base")&&ret.body.includes("finish+1<W")&&ret.body.includes("Matched P W (finish+1) base")&&ret.body.includes("U (finish+1)+1=base"));
 check("return:whole-inclusive-interval",ret.body.includes("∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s"));
 check("return:only-odd5-7-9",ret.body.includes("(base=5 ∨ base=7 ∨ base=9)"));
 const positive=L.decls(f("reference/HeadTenTransientPositiveReturn.lean")).find(d=>d.name==="same_head_ten_transient_finite_positive_exit");
 check("supplier:HeadTen-arity10",L.telescope(positive.header).args.length===10);
 check("supplier:HeadTen-exact-SAME-call",source.includes("same_head_ten_transient_finite_positive_exit\n      P U W k hP hGrowP hPU hP0 hk (Or.inr (Or.inr upper))"));
 const back=L.decls(f("reference/HeadTenTransientReflectedCarries.lean")).find(d=>d.name==="same_head_ten_upper_reflected_zero");
 check("supplier:reflected-arity13",L.telescope(back.header).args.length===13);
 check("supplier:reflected-shifted-SAME-call",source.includes("P U W L (s+1) hP hU hLW hGrowP hPU hP0 room advance.1"));
 const future=L.decls(f("reference/NineOneTwoFourFutureEntry.lean")).find(d=>d.name==="same_nine_one_two_four_future_entry");
 check("supplier:future124-arity15",L.telescope(future.header).args.length===15);
 check("supplier:future124-exact-known-body",H.fingerprint(f("reference/NineOneTwoFourFutureEntry.lean")).sha256==="bde317904ce08d7ba3d2fd23d045f9005355552a6698fa94d899f5807631fa4a");
 check("supplier:future124-shift",wrapper.body.includes("Q L (i+1) hQ hB")&&wrapper.body.includes("(Or.inr (Or.inr fourAt))"));
 check("supplier:future124-correlated-output",future.header.includes("(q (i+1)=4 ∧ carry (nextColumns q L) ((L+1)-(i+2))=1 ∧\n        carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1"));
 check("proof:recurrence-keeps-wrap",source.includes("have rNine : R (s+1)=9")&&source.includes("have qNine : Q (s+1)=9")&&!source.includes("finish=k"));
 check("proof:finite-witness-transport",source.includes("have propagation : ∀ n, k+n≤finish")&&source.includes("have edge := steps (k+n)")&&source.includes("propagation (finish-k)")&&source.includes("propagation (s-k)"));
 check("proof:three-endpoint-high-quotients",source.includes("mBound aBit bBit cBit dBit tHigh rHigh qHigh"));
 check("proof:future-zero-contradiction",source.includes("zero_reflected_four_future_impossible\n        (Q (k+1)) e g qSmall eBit gBit bHigh cHigh"));
 check("proof:strict-room-from-existing-exit",source.includes("have hk : k<W := hExit.2.2.1.1")&&source.includes("have inside : k+1<L := by omega"));
 check("source:private-rename-history",j("PREPARATION_HISTORY.json").source_candidate_corrections_before_first_author_check.length===1);
 check("source:rejected-immediate-claim-preserved",j("PREPARATION_HISTORY.json").rejected_mathematical_claim.includes("omitted modulo wrap"));
 const report=j("AUTHOR_CURRENT_REPORT.json");
 check("author:202-saved-records-authenticated",report.status==="PASS_SOURCE_ONLY"&&report.passed===202&&report.failed===0&&report.checks.length===202&&report.checks.every(r=>r.pass===true)&&report.endpointAssignments===144&&report.impossibleAssignments===40);
 const rb=JSON.parse(files["reference/AUTHOR_SOURCE_READBACK.json"]);
 check("immutable:exact-candidate",rb.candidate.commit==="90e23eedb2e1ee9fd8d7e6e23e68d5aab3812675"&&rb.candidate.packet_tree==="1dfe06d27f81aed352bd01d0595bf9d939486432");
 check("immutable:17-actual-leaves",rows.length===17&&Object.keys(rb.files).length===17);
 for(const row of rows){const p=H.fingerprint(f(row.path)),r=rb.reads.find(x=>x.path===row.path);
  check("immutable:actual-leaf:"+row.path,p.git_blob_sha1===row.sha&&p.bytes===row.size&&p.mode===row.mode);
  check("immutable:author-whole-read:"+row.path,!!r&&r.whole_body_exact===true&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);
 }
 check("scope:source-only-no-native",j("SOURCE_SCOPE.json").status==="SOURCE_ONLY_UNCOMPILED"&&j("SOURCE_SCOPE.json").native_runs===0&&!j("SOURCE_SCOPE.json").canonical_reentry_claimed&&!j("SOURCE_SCOPE.json").original_closure_claimed);
 return {schema:"q4-odd-return-independent-data-v1",status:records.every(r=>r.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:records.length,failed:records.filter(r=>!r.pass).length,records,author202_runs:0,finite_enumeration_runs:0,native_runs:0,historical_suites:0};
}