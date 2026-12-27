function reviewThirteenSevenZero(I,U,G,P) {
 const checks=[],add=(name,value)=>checks.push({name,pass:!!value}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(t,p)=>{const b=U.utf8encode(t);return b.length===p.bytes&&U.sha256(b)===p.sha256&&G(b,U)===(p.git_blob||p.git_blob_sha1);};
 const S=I.source.content,A=I.audit.content,ds=P.declarations(S),pub=ds.filter(x=>!x.private),ae=P.auditExamples(A),auth=I.author_input,C=auth.candidate,T=I.raw_public_type;
 add("complete actual source",pin(S,I.source_pin)&&I.source.sha===I.source_pin.git_blob);
 add("complete actual audit",pin(A,I.audit_pin)&&I.audit.sha===I.audit_pin.git_blob);
 add("paired source and audit equal authored full bytes",S===C.source&&A===C.audit);
 add("actual published source pair",I.pair_actual.sha===C.source_commit&&C.source_commit==="4b96691b1780e283cb3480f642fe570413027cc0");
 add("actual pair sole e7da parent",eq(I.pair_actual.parents.map(x=>x.sha),["e7da1e6d0211a0778d484a528591741fa580f3a0"]));
 add("exact two source additions",I.pair_delta.length===2&&I.pair_delta.every(x=>!x.old&&[auth.api.source.path,auth.api.audit.path].includes(x.path)));
 for(const f of [{path:auth.api.source.path,pin:I.source_pin},{path:auth.api.audit.path,pin:I.audit_pin}])add("actual paired tree entry "+f.path,I.pair_delta.some(x=>x.path===f.path&&x.current.sha===f.pin.git_blob&&x.current.size===f.pin.bytes));
 add("nine declarations eight private",ds.length===9&&ds.filter(x=>x.private).length===8);
 add("one full endpoint and one literal audit",pub.length===1&&pub[0].name==="actual196_thirteen_seven_zero_incoming_profile"&&ae.length===1);
 add("raw literal source audit equality",pub[0].raw_type===ae[0].raw_type&&T===pub[0].raw_type);
 add("raw832 trimmed826",U.utf8encode(T).length===832&&U.utf8encode(T.trim()).length===826);
 const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 add("exact original nine callers",eq(P.explicitArguments(T),args)&&eq(I.argument_order,args));
 add("direct full application",ae[0].body.trim()===C.endpoint+" "+args.join(" "));
 add("Foundation-only import",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 add("candidate-only audit import",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[C.module]));
 for(const [label,text]of [["source",S],["audit",A]]){
  for(const v of ["open DecimalDigits FoldedDecimal Lychrel196","set_option autoImplicit false","set_option Elab.async false"])add(label+" importer scope "+v,text.includes(v));
  add(label+" full endpoint axiom request",text.includes("#print axioms "+C.endpoint));
 }
 add("no sorry admit unsafe custom axioms or native_decide",!/\b(sorry|admit|sorryAx|unsafe|native_decide)\b|^(axiom|constant|opaque)\s/m.test(S+"\n"+A));
 add("complete exact candidate assembly",S===C.preamble+C.donors.map(d=>d.text).join("")+C.header+C.proof+C.postamble);
 for(const [k,v]of Object.entries(auth.providers)){
  add("complete provider pin "+k,pin(v.text,v.pin));
  add("provider actual binding "+k,v.binding.entry.sha===v.pin.git_blob_sha1&&v.binding.entry.size===v.pin.bytes&&v.binding.commit===v.origin.commit);
 }
 for(const d of C.donors){
  const origin=d.origin==="ThirteenSevenOneZeroObstruction"?auth.providers.thirteen_source:auth.providers.main_source;
  const previous=P.declarations(origin.text).find(x=>x.name===d.name),current=ds.find(x=>x.name===d.name);
  add("literal accepted helper "+d.name,previous?.private&&current?.private&&previous.whole===d.text&&current.whole===d.text);
 }
 add("all8 accepted helpers",C.donors.length===8);
 for(const key of ["thirteen","main"]){
  const r=JSON.parse(auth.providers[key+"_acceptance"].text),src=auth.providers[key+"_source"],selected=r.accepted.filter(x=>x.source_sha256===src.pin.sha256);
  add("unique exact accepted donor "+key,selected.length===1&&selected[0].source_bytes===src.pin.bytes&&eq(selected[0],auth.accepted_entries[key]));
  add("all selected three stages "+key,selected.length===1&&selected[0].stage_receipts.length===3&&selected[0].stage_receipts.every(x=>x.status==="PASS"));
  add("saved receipt valid "+key,r.checks_failed===0&&r.transcript_valid===true);
 }
 add("partial old cohort stays partial",JSON.parse(auth.providers.thirteen_acceptance.text).status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
 add("current327 receipt exact known pin",pin(auth.providers.main_acceptance.text,I.cached_support.main_acceptance_expected_pin));
 add("actual current327 identity",eq(JSON.parse(auth.providers.main_acceptance.text).identity,{head:"a59192b8d1e283a9146cd9af1b2b8018a824d0af",run_id:52038479045,job_id:160901407889,run_attempt:1}));
 add("previous Root complete support cache matched",["thirteen_source_equal","thirteen_receipt_equal","foundation_equal","main_source_equal"].every(k=>I.cached_support[k]));
 const B=pub[0].body;
 for(const x of ["(hk : 0 < k)","Canonical (orbit 196 k) d W","(hW : 4 ≤ W)","columnSum d W 0 = 13","columnSum d W 1 = 7","columnSum d W 2 = 0"])add("exact supplied hypothesis "+x,T.includes(x));
 add("only original row is supplied",P.explicitArguments(T).length===9);
 add("W4 reflection precedes selection",B.indexOf("columnSum_symmetric d W 1")>=0&&B.indexOf("columnSum_symmetric d W 1")<B.indexOf("actual_predecessor k W d hk hcanon hW5"));
 add("one accepted predecessor selection",(B.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1&&!B.includes("canonical_exists"));
 add("all three actual emitted joins",["(hcols 0 (by omega)).trans h0","(hcols 1 (by omega)).trans h1","(hcols 2 (by omega)).trans h2"].every(x=>B.includes(x)));
 add("growth excluded at actual head13",B.includes("growing_outer_at_most_ten (columnSum r L) L ha hg")&&B.includes("rw [ht0] at hsmall"));
 add("same width follows exact recorded step",B.includes("simpa only [nextWidth,if_pos hng] using hstep"));
 add("first same cell13 cut0/0",B.includes("ng_cell (columnSum r L) L 0 0 0 13 ha (by omega) hng hl0 hh0 ht0"));
 add("second same cell7 cut0/1",B.includes("ng_cell (columnSum r L) L 1 0 1 7 ha (by omega) hng hl1 hh1 ht1"));
 add("third same cell0 cut1/1",B.includes("ng_cell (columnSum r L) L 2 1 1 0 ha (by omega) hng hl2 hh2 ht2"));
 add("accepted generic third zero specialization",B.includes("ng_one_one\n    (columnSum r L 2) 0")&&B.includes("change columnSum r L 2 = 9 at hp2")&&B.includes("change carry (columnSum r L) (L-3) = 1 at hh3"));
 add("width5 uses same predecessor central9",B.includes("L-1-2 = 2")&&B.includes("columnSum r L 2 = r 2 + r 2")&&B.includes("rw [hp2] at hcenter"));
 for(const name of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])add("returned exact same-width field "+name,B.includes("simpa only [hwidth] using "+name));
 add("width6 retained",T.includes("6 ≤ W ∧")&&!T.includes("7 ≤ W"));
 add("full canonical actual clock retained",T.includes("Canonical (orbit 196 (k-1)) r W"));
 add("full admissibility and mode retained",T.includes("Admissible W (columnSum r W)")&&T.includes("carry (columnSum r W) W = 0"));
 add("entire next-width and column transport retained",T.includes("nextWidth (columnSum r W) W = W")&&T.includes("nextColumns (columnSum r W) W i = columnSum d W i"));
 add("exact prefix low and reflected cuts retained",T.includes("= [6,13,9]")&&T.includes("= [0,0,1,1]")&&T.includes("= [0,1,1,1]"));
 add("no invalid outer-one application",!S.includes("Actual196OuterOneGlobal")&&!B.includes("actual196_outer_one_tail"));
 add("residual retained no False endpoint",!T.includes("False")&&auth.claim_limit.impossibility_claim===false&&auth.claim_limit.backward_closed_component_claim===false);
 add("complete20 author blobs read",I.document_readbacks.length===20&&I.document_readbacks.every(x=>x.complete));
 add("prepared immutable subtree complete",I.prepared_subtree.sha==="478030be22d89a5b2fb04338479ba7fd443b4c3c"&&I.prepared_subtree.truncated===false);
 add("exact20 prepared additions",I.prepared_document_delta.length===20&&I.prepared_document_delta.every(x=>!x.old&&I.document_readbacks.some(r=>C.prefix+"/"+r.path===x.path&&r.git_blob===x.current.sha&&r.bytes===x.current.size)));
 add("author171 results reproduced separately",I.author_reproduction.checks_passed===171&&I.author_reproduction.checks_failed===0);
 add("no nonexistent author-document commit claimed",I.publication_qualification.author_document_commit===null&&I.publication_qualification.author_request==="404_NO_SHA"&&I.publication_qualification.root_unchanged_assist==="404_NO_SHA");
 add("Root outline R126 source authorship disclosed",I.reviewer==="Root95"&&I.source_author==="R126"&&auth.authorship.symbolic_outline==="Root95"&&auth.authorship.source==="R126");
 add("all review original native scalar ref counters zero",Object.values(I.activity).every(x=>x===0)&&Object.values(auth.activity).every(x=>x===0));
 add("native pending and global undecided",I.native_acceptance===false&&I.original196_status==="UNDECIDED");
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-independent-source-api-checks-v1",status:failures.length?"SOURCE_API_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,native_acceptance:false,lean_parse_verified:false,original196_status:"UNDECIDED"};
}
