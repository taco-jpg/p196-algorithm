function reviewResidual392(R,U,G,P){
const I=R.author,C=I.candidate,A=I.api,S=R.source_text,T=R.audit_text,D=P.declarations(S),pub=D.filter(x=>!x.private),examples=P.auditExamples(T),checks=[];
const add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}},matches=(t,p)=>{const v=pin(t);return v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob===(p.git_blob||p.git_blob_sha1)};
add("complete current source pin",matches(S,C.source_pin)&&S===C.source);
add("complete corrected audit pin",matches(T,C.audit_pin)&&T===C.audit);
add("source18052 remains exact original",pin(S).git_blob==="602ac28a122bb38ec940c091b042bfabce6d7d20"&&pin(S).bytes===18052);
add("corrected audit3042 exact",pin(T).git_blob==="53971d1711d6d15c0f247b6d235c1ae5aeff022e"&&pin(T).bytes===3042);
add("actual repaired pair",R.repair.sha==="484dcd601d5c620942d8c0abf1caa2dec46c6807"&&eq(R.repair.parents.map(x=>x.sha),["817bc07c4a4b9b43a69dd4c706cc7bc48b9d8f90"]));
add("current paired API origin",A.paired_source_commit===R.repair.sha);
add("sole audit modification",R.repair_delta.length===1&&R.repair_delta[0].path===R.actual_audit_binding.path&&R.repair_delta[0].old.sha===pin(R.old_audit_text).git_blob&&R.repair_delta[0].current.sha===pin(T).git_blob);
for(const [name,ref,meta,text]of[["source",R.actual_source_binding,R.repair,S],["audit",R.actual_audit_binding,R.repair,T],["receipt",R.actual_receipt_binding,R.final,R.current_receipt_text]]){
add("actual complete path "+name,ref.commit===meta.sha&&ref.chain[0].tree===meta.tree.sha&&ref.entry.sha===pin(text).git_blob&&ref.chain.every((x,k)=>k===ref.chain.length-1||x.entry.sha===ref.chain[k+1].tree));
}
const repair=R.repair_document,patch=repair.forward_frame;
add("audit repair complete before and after",repair.complete_before===R.old_audit_text&&repair.complete_after===T);
add("one exact repair inverse",R.old_audit_text.split(patch.before).length===2&&T.split(patch.after).length===2&&R.old_audit_text.replace(patch.before,patch.after)===T&&T.replace(patch.after,patch.before)===R.old_audit_text);
add("only required importer preamble added",patch.after===patch.before+"open DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n");
add("audit imported namespace scope explicit",T.includes("open DecimalDigits FoldedDecimal Lychrel196"));
add("audit strict local options",T.includes("set_option autoImplicit false")&&T.includes("set_option Elab.async false"));
add("source Foundation and old Global only",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
add("audit imports exactly current module",eq([...T.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[C.module]));
add("two public endpoints and two full examples",pub.length===2&&examples.length===2&&A.full_type_count===2&&A.explicit_imported_types===true);
add("sixteen declarations fourteen private",D.length===16&&D.filter(x=>x.private).length===14);
add("no holes custom axioms or unchecked tactics",!/\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^(axiom|constant|opaque)\s/m.test(S+"\n"+T));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])add("explicit strict source option "+option,S.includes("set_option "+option));
const names=["actual196_three_nine_two_incoming_profile","actual196_six_eighteen_four_two_predecessor_profile"],args=["k","W","d","hk","hcanon","hW","h0","h1","h2"],rawBytes=[831,1426],trimBytes=[825,1420],prefixes=[[3,9,2],[6,18,4]];
for(let n=0;n<2;n++){
 const d=pub[n],ep=C.module+"."+names[n],raw=d.raw_type;
 add(ep+" exact endpoint",d.name===names[n]&&A.endpoints[n]===ep);
 add(ep+" entire literal expanded type",raw===examples[n].raw_type&&raw===A.raw_public_types[ep]&&raw===A.raw_expanded_types[ep]);
 add(ep+" entire trimmed type",raw.trim()===A.full_public_types[ep]&&raw.trim()===A.full_expanded_types[ep]);
 add(ep+" measured raw and trimmed intervals",pin(raw).bytes===rawBytes[n]&&pin(raw.trim()).bytes===trimBytes[n]);
 add(ep+" exact9 caller names",eq(P.explicitArguments(raw),args)&&eq(A.argument_order[ep],args)&&A.explicit_argument_counts[ep]===9);
 add(ep+" full applied imported audit",examples[n].body.trim()===ep+" "+args.join(" "));
 add(ep+" source and audit axiom commands",S.includes("#print axioms "+names[n])&&T.includes("#print axioms "+ep));
 add(ep+" no omitted caller guards",raw.includes("(hk : 0 < k)")&&raw.includes("Canonical (orbit 196 k) d W")&&raw.includes("(hW : 4 ≤ W)"));
 add(ep+" exact input prefix",prefixes[n].every((v,k)=>raw.includes("columnSum d W "+k+" = "+v)));
 add(ep+" preserved complete first predecessor",raw.includes("Canonical (orbit 196 (k-1)) r W")&&raw.includes("Admissible W (columnSum r W)")&&raw.includes("nextColumns (columnSum r W) W i = columnSum d W i"));
 add(ep+" seven-digit conclusion",raw.includes("7 ≤ W ∧"));
 add(ep+" no fourth-column or extra history caller",P.explicitArguments(raw).length===9&&!raw.slice(0,raw.indexOf(":\n    7 ≤ W")).includes("columnSum d W 3"));
}
add("exact thirteen accepted private donors",C.donors.length===13);
for(const [key,source] of Object.entries(I.donor_sources)){
 const receipt=JSON.parse(source.acceptance_text),accepted=receipt.accepted.filter(x=>x.source_sha256===source.pin.sha256);
 add("whole accepted donor source "+key,matches(source.text,source.pin));
 add("whole saved donor acceptance "+key,matches(source.acceptance_text,source.acceptance_pin));
 add("exact selected accepted donor "+key,accepted.length===1&&accepted[0].module===source.module&&accepted[0].source_bytes===source.pin.bytes);
 add("selected three donor stages successful "+key,accepted.length===1&&accepted[0].stage_receipts.length===3&&accepted[0].stage_receipts.every(s=>s.status==="PASS")&&receipt.checks_failed===0);
}
for(const d of C.donors){
 const source=I.donor_sources[d.origin],before=P.declarations(source.text).find(x=>x.name===d.name),after=D.find(x=>x.name===d.name);
 add("literal accepted declaration "+d.name,before?.private&&after?.private&&before.whole===d.text&&after.whole===d.text);
 add("donor declaration present exactly once "+d.name,D.filter(x=>x.name===d.name).length===1);
}
const GP=I.global_provider,GS=P.declarations(GP.source).find(x=>x.name===GP.endpoint),GI=JSON.parse(GP.acceptance_text),GM=GI.modules.find(x=>x.module===GP.module);
add("whole Global source pinned",matches(GP.source,GP.pin));
add("whole Global accepted intake pinned",matches(GP.acceptance_text,GP.acceptance_origin));
add("Global full public five-caller type",GS.raw_type===GP.raw_type&&eq(P.explicitArguments(GS.raw_type),["t","d","W","hc","hzero"]));
add("Global exact accepted source and object",GM?.source.sha256===pin(GP.source).sha256&&GM?.object.bytes===133256&&GM?.object.sha256==="aa92855fcc6c9edbcefa2694396ba6b89add412703854735ba6e8d44a744fe13"&&GI.checks_failed===0);
add("Global complete accepted type",GM.full_public_types[GP.module+"."+GP.endpoint]===GS.raw_type.trim());
add("Global application requires outer one",GS.raw_type.includes("(hzero : columnSum d W 0 = 1)")&&GS.raw_type.includes("columnSum d W 1 ≤ 10"));
add("Global no hidden positive clock or width premise",P.explicitArguments(GS.raw_type).length===5&&!GS.raw_type.includes("0 < t")&&!GS.raw_type.includes("(hW"));
add("Foundation whole accepted source pinned",matches(I.foundation.text,I.foundation.pin));
add("Foundation positive-clock bound present",I.foundation.text.includes("numeric196_width_bounds")&&I.foundation.text.includes("2 *"));
const B=pub[0].body,E=pub[1].body,H=D.find(x=>x.name==="growing_three_nine_two_impossible").body;
add("first W4 reflection before actual predecessor",B.indexOf("columnSum_symmetric d W 1")<B.indexOf("actual_predecessor k W d hk hcanon hW5"));
add("first same predecessor called exactly once",(B.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1);
for(let n=0;n<3;n++)add("first exact output join "+n,B.includes("(hcols "+n+" (by omega)).trans h"+n));
add("complete nongrowing second wrap retained",D.find(x=>x.name==="ng_0_1_9").raw_type.includes("x = 9 + 5*a ∧ b = 1"));
add("Global bound applied to SAME supplied actual predecessor",B.includes("(k-1) r L hprev hp0")&&B.includes("have hsecond := hglobal.1"));
add("oldsecond14 eliminated through low2 before third cell",B.indexOf("have hl2 :")<B.indexOf("ng_zero_one_up_to_eight")&&B.includes("hng hl2 hh2 ht2"));
add("actual surviving prefix11911",pub[0].raw_type.includes("= [1,9,11]"));
add("actual low0001 and reflected0110 retained",pub[0].raw_type.includes("= [0,0,0,1]")&&pub[0].raw_type.includes("= [0,1,1,0]"));
add("growing head3 derives old12",H.includes("change p 0 = 12 at hp0"));
add("growing quotient and carry bounds correlated",H.includes("high_transition p L 1")&&H.includes("carry p (L-1) = (p 1 + carry p (L-2))/10")&&H.includes("ha.2.2.1 1"));
add("growing u0 keeps same quotient and old6",H.includes("htrans.symm.trans hu0")&&H.includes("have hp1 : p 1 = 6"));
add("growing u1 keeps same quotient and old15",H.includes("htrans.symm.trans hu1")&&H.includes("have hp1 : p 1 = 15"));
add("growing third lower bound uses SAME delayed remainder",H.includes("5 ≤ (p 1 + carry p (L-2))%10")&&H.includes("growing_emission p L 2"));
add("W5 excludes odd canonical center",B.includes("ha.2.2.2.2 2")&&B.includes("rw [hp2] at hcenter"));
add("W6 compares same carry3",B.includes("carry (columnSum r L) 3 = 0")&&B.includes("carry (columnSum r L) 3 = 1")&&B.includes("hl3n.symm.trans hsame"));
add("second uses actual Foundation clock bound",E.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&E.includes("have hWV : W = V")&&E.includes("have hkprev : 0 < k-1"));
add("second growing excluded by small-second15",E.includes("growing_small_second_bound")&&E.includes("(columnSum r L) L 6")&&E.includes("rw [ht1] at hsmall"));
add("second exact nongrowing cells6 18 4",["L 0 0 0 6","L 1 0 0 18","L 2 0 0 4"].every(t=>E.includes(t)));
add("second composes first public theorem on SAME r",E.includes("actual196_three_nine_two_incoming_profile\n      (k-1) L r hkprev hprev hL hp0 hp1 hp2"));
add("second retained SAME second canonical clock",pub[1].raw_type.includes("Canonical (orbit 196 (k-2)) s W")&&E.includes("have hclock : k-1-1 = k-2"));
add("second full inter-row join retained",pub[1].raw_type.includes("nextColumns (columnSum s W) W i = columnSum r W i"));
add("second both widths actualW",!pub[1].raw_type.includes("∃ L")&&pub[1].raw_type.includes("nextWidth (columnSum s W) W = W"));
add("no false impossibility endpoint",pub.every(d=>!d.raw_type.trim().endsWith(": False")));
const receipt=JSON.parse(R.current_receipt_text);
add("current final receipt complete pin",matches(R.current_receipt_text,R.current_receipt_pin));
add("actual sole documentation and final chain",eq(R.docs.parents.map(x=>x.sha),[R.repair.sha])&&eq(R.final.parents.map(x=>x.sha),[R.docs.sha]));
add("exact corrected documentary set nineteen",R.doc_delta.length===19&&R.doc_delta.filter(x=>!x.old).length===4&&R.doc_delta.filter(x=>x.old).length===15);
add("exact final receipt-only replacement",R.final_delta.length===1&&R.final_delta[0].path===R.actual_receipt_binding.path&&R.final_delta[0].current.sha===pin(R.current_receipt_text).git_blob);
add("thirty current complete files including final",R.current_document_reads.length===29&&R.current_document_reads.every(x=>x.root_complete_read)&&receipt.complete_current_text_reads===29);
add("corrected author reproduction167 no failures",R.author_reproduction.checks_passed===167&&R.author_reproduction.checks_failed===0&&receipt.author_checks.passed===167&&receipt.author_checks.failed===0);
add("prior bad audit explicitly not parsing evidence",receipt.old_audit_not_parsing_evidence===true&&repair.native_failure_observed===false);
add("review authorship and contribution disclosure",R.independence.current_source_author===false&&R.independence.initial_false_blanket_obstruction_proposed_by_reviewer===true&&R.independence.missing_wrap_identified_by_source_author===true);
add("no native original binary accepted proof or scalar census",Object.values(R.operations).every(x=>x===0));
const failures=checks.filter(x=>!x.pass);
return{schema:"p196-root392-independent-checks-v1",status:failures.length?"SOURCE_API_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,blockers:failures.map(x=>x.name),reviewed_commit:R.repair.sha,module:C.module,endpoints:A.endpoints,full_type_count:2,native_acceptance:false,lean_parse_verified:false,original196_status:"UNDECIDED"};
}