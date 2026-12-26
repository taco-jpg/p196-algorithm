function reviewOneNineSevenRepair(input, hashText) {
  const checks=[];
  function check(name, pass, detail) { checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}); if(!pass) throw Error(name); }
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const source=input.inputs.source.content, old=input.inputs.baseline_source.content;
  const audit=input.inputs.audit.content, oldAudit=input.inputs.baseline_audit.content;
  const prior=JSON.parse(input.inputs.baseline_peer.content);
  const result=JSON.parse(input.inputs.saved_acceptance.content);
  const declared=JSON.parse(input.inputs["REPAIR_DELTA.json"].content);
  const failure=JSON.parse(input.inputs["ORIGINAL_FAILURE.json"].content);
  const author=JSON.parse(input.inputs["AUTHOR_CHECKS.json"].content);
  const module=input.identity.module, endpoint=module+".actual196_one_nine_seven_incoming_profile";
  const helper="seven_third_after_seventeen";
  for(const [role,r] of Object.entries(input.inputs)) {
    const pin=hashText(r.content);
    check(role+": complete UTF-8 byte count",pin.bytes===r.pin.bytes);
    check(role+": complete SHA-256",pin.sha256===r.pin.sha256);
    check(role+": Git blob SHA-1",pin.git_blob===r.pin.git_blob && (!r.reported_git||r.reported_git===pin.git_blob));
  }
  check("actual paired source origin",input.inputs.source.commit===input.identity.pair);
  check("actual paired audit origin",input.inputs.audit.commit===input.identity.pair);
  check("genuine previous source-review schema",prior.schema==="p196-independent-source-api-review-v1");
  check("genuine previous source-review status",prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.checks_failed===0&&prior.blockers.length===0);
  check("genuine previous source binding",prior.source.commit===input.identity.baseline_pair&&prior.source.git_blob===hashText(old).git_blob&&prior.source.sha256===hashText(old).sha256);
  check("genuine previous audit binding",prior.audit.commit===input.identity.baseline_pair&&prior.audit.git_blob===hashText(oldAudit).git_blob);
  function declarations(text) {
    const starts=[...text.matchAll(/^(private )?(?:theorem|def|lemma|structure) ([A-Za-z0-9_]+)/gm)];
    return starts.map((m,i)=>{
      let end=i+1<starts.length?starts[i+1].index:text.indexOf("\n#print",m.index);
      if(end<0)end=text.length;
      const whole=text.slice(m.index,end), bodyAt=whole.indexOf(":= by");
      if(bodyAt<0)throw Error("Missing proof delimiter "+m[2]);
      return {name:m[2],private:!!m[1],start:m.index,end,whole,header:whole.slice(0,bodyAt),body:whole.slice(bodyAt)};
    });
  }
  const before=declarations(old), after=declarations(source);
  check("all ten declaration names/order preserved",before.length===10&&eq(before.map(x=>x.name),after.map(x=>x.name)));
  check("nine private declarations and one public declaration",after.filter(x=>x.private).length===9&&after.filter(x=>!x.private).length===1);
  for(let i=0;i<before.length;i++){
    check(before[i].name+": entire declaration signature preserved",before[i].header===after[i].header);
    if(before[i].name!==helper)check(before[i].name+": entire declaration preserved",before[i].whole===after[i].whole);
  }
  const oldHelper=before.find(x=>x.name===helper),newHelper=after.find(x=>x.name===helper);
  check("old private proof region unique",old.split(oldHelper.whole).length===2);
  check("new private proof region unique",source.split(newHelper.whole).length===2);
  check("whole source forward substitution exact",old.replace(oldHelper.whole,newHelper.whole)===source);
  check("whole source inverse substitution exact",source.replace(newHelper.whole,oldHelper.whole)===old);
  check("exact 438-byte proof-body growth",hashText(source).bytes-hashText(old).bytes===438);
  check("author delta forward exact",old.split(declared.before).length===2&&old.replace(declared.before,declared.after)===source);
  check("author delta inverse exact",source.split(declared.after).length===2&&source.replace(declared.after,declared.before)===old);
  check("author delta source/audit pins exact",eq(declared.pins.source,hashText(source))&&eq(declared.pins.audit,hashText(audit))&&eq(declared.pins.old_source,hashText(old)));
  check("author delta paired origins exact",declared.pair===input.identity.pair&&declared.original_pair===input.identity.baseline_pair);
  check("complete imported audit unchanged",audit===oldAudit);
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  const options=[...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
  check("only Foundation directly imported",eq(imports,["P196.Foundations.LychrelDigitSums"]));
  check("original options unchanged",eq(options,prior.options)&&eq(options,[...old.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
  check("no proof escape added",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(source));
  const pub=after.find(x=>!x.private),oldPub=before.find(x=>!x.private);
  const raw=pub.header.slice(("theorem "+pub.name).length);
  const aStart=audit.indexOf("example")+7,aEnd=audit.indexOf(":= by",aStart);
  const rawAudit=audit.slice(aStart,aEnd);
  check("sole public endpoint exact",endpoint===module+"."+pub.name&&eq(prior.endpoints,[endpoint]));
  check("complete public declaration unchanged",pub.whole===oldPub.whole);
  check("public/audit raw complete types equal",raw===rawAudit);
  check("full trimmed public type matches genuine baseline",raw.trim()===prior.full_public_types[endpoint]);
  check("full trimmed audit type matches genuine baseline",rawAudit.trim()===prior.full_expanded_types[endpoint]);
  check("author complete public type exact",author.full_public_types[endpoint]===raw.trim());
  const order=["k","W","d","hk","hc","hW","h0","h1","h2"];
  check("all nine public callers retained",prior.public_argument_counts[endpoint]===9&&audit.includes("exact "+endpoint+" "+order.join(" ")));
  check("actual original k and canonical row premise retained",raw.includes("(hk : 0 < k)")&&raw.includes("(hc : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 4 ≤ W)"));
  check("derived width six and SAME k-minus-one witness retained",raw.includes("6 ≤ W ∧ ∃ a : Nat → Nat")&&raw.includes("Canonical (orbit 196 (k-1)) a (W-1)"));
  check("whole-column join retained",raw.includes("∀ i : Nat, i < W →")&&raw.includes("nextColumns (columnSum a (W-1)) (W-1) i = columnSum d W i"));
  check("all prefix and low/reflected cuts retained",raw.includes("= [10,17,9]")&&raw.includes("= [0,1,1,1]")&&raw.includes("= [1,1,0,0]"));
  const sourcePrints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const auditPrints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("source axiom command exact",eq(sourcePrints,[endpoint]));
  check("audit axiom command exact",eq(auditPrints,[endpoint]));
  check("source print remains inside namespace",source.indexOf("#print axioms")<source.indexOf("\nend "+module));
  check("explicit c binary cases",newHelper.body.includes("have hc01 : c = 0 ∨ c = 1 := by omega")&&newHelper.body.includes("rcases hc01 with hc0 | hc1"));
  check("c-zero remainder normalized explicitly",newHelper.body.includes("have htail : (17+c)%10 = 7 := by rw [hc0]"));
  check("c-one remainder normalized explicitly",newHelper.body.includes("have htail : (17+c)%10 = 8 := by rw [hc1]"));
  check("each remainder enters same output equality",(newHelper.body.match(/rw \[htail\] at _hout/g)||[]).length===2);
  check("y-nine derived with same bounded hypotheses",newHelper.body.includes("have hy9 : y = 9 := by omega"));
  check("explicit d binary cases",newHelper.body.includes("have hd01 : d = 0 ∨ d = 1 := by omega")&&newHelper.body.includes("rcases hd01 with hd0 | hd1"));
  check("d-one quotient normalized explicitly",newHelper.body.includes("have hbad : (y+d)/10 = 1 := by rw [hy9, hd1]"));
  check("unique surviving conjunction constructed explicitly",newHelper.body.includes("exact ⟨hy9, hc0, hd0⟩"));
  check("same private upper bounds and backward/output premises",oldHelper.header===newHelper.header&&newHelper.header.includes("(_hy : y ≤ 18) (_hc : c ≤ 1) (_hd : d ≤ 1)")&&newHelper.header.includes("(_hback : c = (y+d)/10)")&&newHelper.header.includes("(_hout : (y+1)%10+(17+c)%10 = 7)"));
  check("saved original identity",eq(result.identity,{head:"dba9b5442ba939c99e62fa8c2ae4e7a74c42a58f",run_id:51970258331,job_id:160683290331,run_attempt:1}));
  check("saved result is partial, not whole acceptance",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.partial_acceptance_verified===true&&result.full_cohort_native_acceptance===false);
  check("accepted first module remains separate",eq(result.partition.accepted,["P196.Actual196NongrowthAdjacency.ElevenFourteenNineIncomingProfile"])&&result.accepted_module_count===1&&result.accepted_endpoint_count===1);
  check("OneNine failure and Fourth unattempted retained",eq(result.partition.failed,[module])&&eq(result.partition.unattempted,["P196.Actual196NongrowthAdjacency.NineFourteenTenTwoFourthPredecessorProfile"]));
  check("saved original parser outcome",result.checks_passed===166&&result.checks_failed===0&&result.blockers.length===0);
  const failed=result.stages.find(x=>x.name==="02-compile");
  check("actual failed stage status retained",failed.status==="FAILED"&&failed.module===module&&failed.returncode!==0&&failed.timed_out===false);
  check("actual failed source matches old source",failed.source_hashes_before[module]===hashText(old).sha256&&failed.source_hashes_after[module]===hashText(old).sha256);
  check("no object accepted for failed module",failed.object_hashes_before[module]===null&&failed.object_hashes_after[module]===null);
  check("failed generated sorryAx explicitly unaccepted",result.failed_stage_axiom_diagnostics.length===1&&result.failed_stage_axiom_diagnostics[0].accepted===false&&result.failed_stage_axiom_diagnostics[0].observed_axioms[endpoint].includes("sorryAx"));
  const terminalPin=hashText(input.inputs.saved_terminal.content);
  check("saved complete terminal bound to receipt",terminalPin.bytes===result.terminal_log_bytes&&terminalPin.sha256===result.terminal_log_sha256);
  const errors=input.inputs.saved_terminal.content.split("\n").map((line,i)=>({line:i+1,text:line})).filter(x=>/OneNineSevenIncomingProfile\.lean:109:\d+: error: omega could not prove the goal/.test(x.text));
  check("both actual measured diagnostics match same helper line",errors.length===2&&errors.some(x=>x.text.includes(":109:12:"))&&errors.some(x=>x.text.includes(":109:30:")));
  const oldStartLine=old.slice(0,oldHelper.start).split("\n").length,oldEndLine=old.slice(0,oldHelper.end).split("\n").length;
  check("measured line belongs to changed private helper",oldStartLine<=109&&109<=oldEndLine);
  check("author failure evidence commit/path exact",failure.commit===input.inputs.saved_acceptance.commit&&failure.receipt===input.inputs.saved_acceptance.path);
  check("author failure identity/partition exact",failure.terminal.run_id===result.identity.run_id&&failure.terminal.job_id===result.identity.job_id&&failure.terminal.head===result.identity.head&&eq(failure.failed_cohort_partition,result.partition));
  check("author terminal custody remains CLOSED1",failure.terminal.state==="CLOSED1"&&failure.terminal.bytes===terminalPin.bytes&&failure.terminal.sha256===terminalPin.sha256);
  check("all prohibited-operation counters zero",Object.values(input.operations).every(x=>x===0));
  return {checks,module,endpoints:[endpoint],imports,options,
    full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:rawAudit.trim()},
    raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:rawAudit},
    public_argument_counts:{[endpoint]:9},argument_order:{[endpoint]:order},
    source_axiom_commands:sourcePrints,audit_axiom_commands:auditPrints,
    delta:{helper,old_complete:oldHelper.whole,new_complete:newHelper.whole,whole_forward_exact:true,whole_inverse_exact:true,
      all_signatures_preserved:10,other_declarations_preserved:9,public_declaration_unchanged:true,audit_unchanged:true},
    saved_original:{identity:result.identity,status:result.status,partition:result.partition,parser_checks:166,errors,failed_generated_sorryAx_accepted:false},
    genuine_baseline:{commit:input.inputs.baseline_peer.commit,path:input.inputs.baseline_peer.path,checks_passed:prior.checks_passed,source_pair:prior.source.commit}};
}
