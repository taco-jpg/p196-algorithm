function checkThreeNineFour(I,U,G,P) {
  const checks=[]; const C=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",detail:detail===undefined?null:detail});
  const H=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
  function balanced(t){const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))stack.push(c);if(")]}".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;}
  const ds=P.declarations(I.source.text),pub=ds.find(x=>x.name===I.endpoint),examples=P.auditExamples(I.audit.text);
  C("schema",I.schema==="p196-three-nine-four-author-input-v1");
  C("source-pin",pinEq(H(I.source.text),I.source.pin));
  C("audit-pin",pinEq(H(I.audit.text),I.audit.pin));
  C("source-audit-same-origin",I.source.origin.commit===I.audit.origin.commit);
  C("source-origin-path",I.source.origin.path===I.prefix+"/sources/ThreeNineFourIncomingProfile.lean.txt");
  C("audit-origin-path",I.audit.origin.path===I.prefix+"/sources/ImportedAudit.lean.txt");
  C("declaration-count",ds.length===14);
  C("public-count",ds.filter(x=>!x.private).length===1);
  C("private-count",ds.filter(x=>x.private).length===13);
  C("public-name",pub&&pub.name==="actual196_three_nine_four_incoming_profile");
  C("source-namespace",I.source.text.includes("namespace "+I.module+"\n")&&I.source.text.endsWith("end "+I.module+"\n"));
  C("source-imports",eq(I.source.text.match(/^import .+$/gm),I.api.imports.map(x=>"import "+x)));
  C("audit-import",eq(I.audit.text.match(/^import .+$/gm),["import "+I.module]));
  for(const [name,t] of [["source",I.source.text],["audit",I.audit.text]]) {
    C(name+"-scope",t.includes("open DecimalDigits FoldedDecimal Lychrel196"));
    C(name+"-implicit-option",t.includes("set_option autoImplicit false"));
    C(name+"-async-option",t.includes("set_option Elab.async false"));
    C(name+"-delimiters",balanced(t));
    C(name+"-no-holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(t));
  }
  C("raw-public-type",pub&&pub.raw_type===I.api.endpoints[0].raw_type);
  C("raw-type-bytes",H(pub.raw_type).bytes===843);
  C("trim-type-bytes",H(pub.raw_type.trim()).bytes===837);
  C("full-nine-callers",eq(P.explicitArguments(pub.raw_type),["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
  C("one-audit-example",examples.length===1);
  C("literal-full-audit",examples.length===1&&examples[0].raw_type===pub.raw_type);
  C("direct-audit-application",I.audit.text.includes(I.module+"."+I.endpoint+"\n    k W d hk hcanon hW h0 h1 h2"));
  C("source-axiom-print",I.source.text.includes("#print axioms "+I.endpoint+"\n\nend "+I.module));
  C("audit-axiom-print",I.audit.text.includes("#print axioms "+I.module+"."+I.endpoint));
  C("api-raw-pin",pinEq(H(pub.raw_type),I.api.endpoints[0].raw_type_pin));
  C("api-trim-pin",pinEq(H(pub.raw_type.trim()),I.api.endpoints[0].trimmed_type_pin));
  C("api-origin-current",I.api.source_origin_commit===I.source.origin.commit&&I.api.audit_origin_commit===I.audit.origin.commit);
  const assembly=I.assembly.header+I.assembly.literal_blocks.map(x=>x.text).join("")+I.assembly.new_growing_row_proof+I.assembly.new_public_profile+I.assembly.footer;
  C("complete-source-assembly",assembly===I.source.text);
  C("donor-count",I.donors.length===12);
  const donorMaps={FiveNineNine:P.declarations(I.evidence.fivenine_source.text),TwoElevenThirteenR1:P.declarations(I.evidence.donor_small.text)};
  for(const d of I.donors) {
    const original=donorMaps[d.origin].find(x=>x.name===d.name),actual=ds.find(x=>x.name===d.name);
    C("donor-"+d.name+"-private",original&&original.private&&actual&&actual.private);
    C("donor-"+d.name+"-whole",original&&actual&&original.whole===d.text&&actual.whole===d.text);
    C("donor-"+d.name+"-pin",pinEq(H(d.text),d.pin));
    C("donor-"+d.name+"-origin",d.source_origin.commit===(d.origin==="FiveNineNine"?I.evidence.fivenine_source.origin.commit:I.evidence.donor_small.origin.commit));
  }
  for(const [key,e] of Object.entries(I.evidence)) {
    C("evidence-"+key+"-bytes",H(e.text).bytes===e.pin.bytes);
    C("evidence-"+key+"-sha256",H(e.text).sha256===e.pin.sha256);
    C("evidence-"+key+"-git",H(e.text).git_blob===e.pin.git_blob&&e.returned_git===e.pin.git_blob);
  }
  for(const [key,sourceKey,moduleTail] of [["fivenine_acceptance","fivenine_source","FiveNineNineIncomingProfile"],["accepted_four","donor_small","TwoElevenThirteenAffineIncomingProfile"]]) {
    const r=JSON.parse(I.evidence[key].text),selected=r.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency."+moduleTail);
    C(key+"-saved-pass",r.checks_failed===0&&r.transcript_valid===true);
    C(key+"-selected",!!selected&&selected.status==="STANDALONE_ACCEPTED_MODULE");
    C(key+"-source-identity",selected&&selected.source_bytes===I.evidence[sourceKey].pin.bytes&&selected.source_sha256===I.evidence[sourceKey].pin.sha256);
    C(key+"-three-receipts",selected&&selected.stage_receipts.length===3&&selected.stage_receipts.every(x=>x.status==="PASS"));
  }
  const global=JSON.parse(I.evidence.global_record.text),intake=JSON.parse(I.evidence.global_intake.text);
  C("global-source-identity",global.source_bytes===I.evidence.global_source.pin.bytes&&global.source_sha256===I.evidence.global_source.pin.sha256);
  C("global-selected-pass",global.status==="STANDALONE_ACCEPTED_MODULE"&&global.stage_receipts.length===3&&global.stage_receipts.every(x=>x.status==="PASS"));
  C("global-saved-intake",intake.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&intake.checks_failed===0);
  const gp=P.declarations(I.evidence.global_source.text).find(x=>x.name==="actual196_outer_one_tail");
  C("global-five-callers",eq(P.explicitArguments(gp.raw_type),["t","d","W","hc","hzero"]));
  C("global-no-positive-premise",!gp.raw_type.includes("0 < t")&&!gp.raw_type.includes("4 ≤ W"));
  C("global-direct-current-call",pub.body.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n      (k-1) r L hprev hp0"));
  C("global-second-projection",pub.body.includes("have hsecond := hglobal.1"));
  for(const key of ["growing","public"]) {
    const d=I.adaptations[key];let forward=d.before;
    for(const f of d.frames){const positions=[];let p=0;while((p=forward.indexOf(f.before,p))!==-1){positions.push(p);p+=f.before.length;}C(key+"-frame-"+d.frames.indexOf(f)+"-count",positions.length===f.occurrences&&eq(positions,f.before_positions));for(const q of positions.slice().reverse())forward=forward.slice(0,q)+f.after+forward.slice(q+f.before.length);}
    C(key+"-complete-forward",forward===d.after);
    let inverse=d.after;for(const f of d.frames.slice().reverse())for(const p of f.after_positions.slice().reverse()){C(key+"-inverse-context-"+d.frames.indexOf(f)+"-"+p,inverse.slice(p,p+f.after.length)===f.after);inverse=inverse.slice(0,p)+f.before+inverse.slice(p+f.after.length);}
    C(key+"-complete-inverse",inverse===d.before);
    C(key+"-before-pin",pinEq(H(d.before),d.before_pin));C(key+"-after-pin",pinEq(H(d.after),d.after_pin));
  }
  const growth=ds.find(x=>x.name==="growing_three_nine_four_impossible"),oldGrowth=P.declarations(I.template.text).find(x=>x.name==="growing_three_nine_two_impossible");
  C("template-full-source-pin",pinEq(H(I.template.text),I.template.pin));
  C("template-pending-explicit",I.template.status.includes("NATIVE_PENDING"));
  C("growing-body-exact-adaptation",growth.body===oldGrowth.body);
  C("growing-third4-premise",growth.raw_type.includes("nextColumns p L 2 = 4"));
  C("growing-correlated-quotient",growth.body.includes("carry p (L-1) = (p 1 + carry p (L-2))/10"));
  C("growing-both-reflected-arms",growth.body.includes("rcases huCases with hu0 | hu1"));
  C("growing-second-six",growth.body.includes("have hp1 : p 1 = 6"));
  C("growing-second-fifteen",growth.body.includes("have hp1 : p 1 = 15"));
  C("growing-delayed-bound",growth.body.includes("have hdelayed : 5 ≤ (p 1 + carry p (L-2))%10"));
  C("growing-final-emission",growth.body.includes("growing_emission p L 2")&&growth.body.includes("simp only [Nat.reduceSub,h2] at he2"));
  const tokens=[
    ["width5", "5 ≤ W ∧ W ≠ 6"],
    ["canonical", "Canonical (orbit 196 (k-1)) r W"],
    ["admissible", "Admissible W (columnSum r W)"],
    ["mode", "carry (columnSum r W) W = 0"],
    ["width-join", "nextWidth (columnSum r W) W = W"],
    ["column-join", "nextColumns (columnSum r W) W i = columnSum d W i"],
    ["prefix", "[1,9,12]"],
    ["low", "[0,0,0,1]"],
    ["reflected", "[0,1,1,0]"]
  ];for(const [label,t] of tokens)C("public-"+label,pub.raw_type.includes(t));
  C("positive-clock-caller",pub.raw_type.includes("(hk : 0 < k)"));
  C("current-width-four",pub.raw_type.includes("(hW : 4 ≤ W)"));
  C("no-fourth-premise",!pub.raw_type.includes("columnSum d W 3"));
  C("no-stronger-clock-premise",!pub.raw_type.includes("2 ≤ k")&&!pub.raw_type.includes("3 ≤ k"));
  C("width4-before-predecessor",pub.body.indexOf("have hW5")<pub.body.indexOf("actual_predecessor k W"));
  C("width4-reflection",pub.body.includes("rw [hi,h1,h2] at hs"));
  C("single-predecessor",pub.body.split("actual_predecessor k W").length===2);
  C("ng-head-specialization",pub.body.includes("L 0 0 0 3 ha"));
  C("ng-second-wrap",pub.body.includes("ng_0_1_9"));
  C("ng-third-specialization",pub.body.includes("L 2 0 1 4 ha"));
  C("ng-third-twelve",pub.body.includes("change columnSum r L 2 = 12"));
  C("width5-exclusion-absent",!pub.body.includes("hnot5")&&!pub.raw_type.includes("7 ≤ W"));
  C("width6-typed-identity",pub.body.includes("have hbad : (1 : Nat) = 0 := hl3n.symm.trans hsame")&&pub.body.includes("cases hbad"));
  for(const n of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])C("final-transport-"+n,pub.body.includes("simpa only [hwidth] using "+n));
  C("actual-pair-commit",I.actual_pair.metadata.sha===I.source.origin.commit);
  C("actual-pair-two-additions",I.actual_pair.delta.files.length===2&&I.actual_pair.delta.files.every(x=>x.status==="added"));
  C("actual-source-readbacks",I.source_full_readbacks.length===2&&I.source_full_readbacks.every(x=>x.exact));
  C("ownership-231",I.ownership.current_comment_count_read===231&&I.ownership.all_three_pages_complete);
  C("ownership-comment",I.ownership.comment_id===8111273454&&I.ownership.claim_readback.id===8111273454);
  C("ownership-no-competing-cache",!!I.ownership.peer_replies.Incoming&&!!I.ownership.peer_replies.R126);
  C("native-pending",I.native_status==="NATIVE_PENDING"&&I.api.native_accepted===false);
  C("independent-review-pending",I.contributions.independent_review.includes("Pending"));
  C("all-prohibited-operations-zero",Object.values(I.operations).every(x=>x===0));
  C("P196-undecided",I.P196_status==="UNDECIDED");
  const failed=checks.filter(x=>x.status==="FAIL");return {schema:"p196-three-nine-four-author-static-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed,scope:"Pure source/API/provenance static checks; no Lean or arithmetic census execution.",operations:I.operations,native_status:I.native_status,P196_status:I.P196_status};
}

