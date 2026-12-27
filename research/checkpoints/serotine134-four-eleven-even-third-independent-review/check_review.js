function runReview(I,H,P){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const compact=t=>t.replace(/\s+/g,"");
 const balanced=t=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const ch of t){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)&&stack.pop()!==pairs[ch])return false;}return stack.length===0;};
 const S=I.source.content,A=I.audit.content,ds=P.declarations(S),pubs=ds.filter(d=>!d.private),pub=pubs[0],aud=P.auditExamples(A);
 const map=Object.fromEntries(ds.map(d=>[d.name,d])),T=compact(pub.raw_type),B=compact(pub.body);
 const AI=JSON.parse(I.author_documents["AUTHOR_INPUT.json"].content),CARD=JSON.parse(I.author_documents["SOURCE_CARD.json"].content);
 const AC=JSON.parse(I.author_documents["AUTHOR_CHECKS.json"].content),AR=JSON.parse(I.author_receipt.content);
 const DIAG=JSON.parse(I.author_documents["SAVED_NEW_SCALAR_DIAGNOSTICS.json"].content),LATCH=JSON.parse(I.author_documents["DIAGNOSTIC_LATCH.json"].content);
 const files=[I.source,I.audit,...Object.values(I.author_documents),I.author_receipt];
 ck("fourteen complete candidate file versions",files.length===14&&new Set(files.map(x=>x.path)).size===14);
 for(const f of files){ck("full text identity "+f.path,pinEq(H(f.content),f.pin));ck("actual path/blob identity "+f.path,f.reported_git===H(f.content).git_blob);}
 for(const [name,f]of [["accepted Four source",I.actual_four_donor],["saved Four acceptance",I.actual_four_acceptance],["accepted Five source",I.actual_five_donor],["saved Five acceptance",I.actual_five_acceptance],["current Foundation",I.foundation]]){
  ck(name+" full bytes authenticated",pinEq(H(f.content),f.pin));ck(name+" actual Git blob",f.reported_git===H(f.content).git_blob);
 }
 ck("paired source origin",I.source.commit==="5b3610c79b5a21b925b4a7f8017a43ec315db753"&&I.source.path.endsWith("/sources/FourElevenEvenThirdIncomingProfile.lean.txt"));
 ck("paired audit origin",I.audit.commit===I.source.commit&&I.audit.path.endsWith("/sources/ImportedAudit.lean.txt"));
 ck("source fixed pin",H(S).bytes===19909&&H(S).git_blob==="4807ddb9eb45145b10792527ec1136ae53665563"&&H(S).sha256==="4fca070aa02a45849e245b54258770a434cbe8bbcd20284855a94fc3344c573c");
 ck("audit fixed pin",H(A).bytes===3465&&H(A).git_blob==="c3ec913f781262975aee59c6d45ff577f34aa550"&&H(A).sha256==="8482198719cdc604649a5e90fca459287f7e2be6affd2a2ad80dee34068c2a81");
 ck("Foundation current pin",H(I.foundation.content).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("one public endpoint",pubs.length===1&&pub.name===I.endpoint&&I.full_endpoint===I.module+"."+pub.name);
 ck("seventeen distinct declarations",ds.length===17&&new Set(ds.map(x=>x.name)).size===17&&ds.filter(x=>x.private).length===16);
 ck("one literal imported example",aud.length===1);
 ck("source module exact",S.includes("namespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
 ck("only Foundation import",eq(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 ck("audit imports current module",eq(A.match(/^import .+$/gm),["import "+I.module]));
 for(const[role,text]of [["source",S],["audit",A]]){
  ck(role+" strict explicit synchronous settings",text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false"));
  ck(role+" resource settings unchanged",text.includes("set_option maxRecDepth 100000")&&text.includes("set_option maxHeartbeats 4000000"));
  ck(role+" no linter weakening",!/set_option\s+linter\./.test(text));
  ck(role+" no proof escape or new axiom",!/\b(sorry|admit|native_decide|unsafe|run_tac)\b/.test(text)&&!/^\s*(axiom|opaque|constant)\s/m.test(text));
 }
 for(const d of ds)ck("balanced declaration header "+d.name,balanced(d.raw_type));
 ck("literal raw public/audit equality",pub.raw_type===aud[0].raw_type);
 ck("review raw type exact",pub.raw_type===I.raw_type&&I.trimmed_type===pub.raw_type.trim());
 ck("full raw type balanced",balanced(pub.raw_type)&&balanced(aud[0].raw_type));
 ck("raw2911 trimmed2905",H(pub.raw_type).bytes===2911&&H(pub.raw_type.trim()).bytes===2905);
 ck("raw type fixed digest",H(pub.raw_type).sha256==="0ffd943cbf2b71d8a3811559f6be16821f1eee3abce62b3ea3383ff910425b2b");
 const args=["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"];
 ck("all thirteen ordered callers",eq(P.explicitArguments(pub.raw_type),args)&&eq(I.argument_order,args));
 ck("exact full imported application",aud[0].body.trim()==="by\n  exact "+I.full_endpoint+" "+args.join(" "));
 ck("both endpoint axiom requests",S.includes("#print axioms "+I.endpoint+"\n")&&A.includes("#print axioms "+I.full_endpoint+"\n"));
 ck("author raw complete type maps",eq(CARD.full_public_types,[pub.raw_type])&&eq(CARD.full_expanded_types,[aud[0].raw_type]));
 ck("author source and audit card pins",pinEq(CARD.source,H(S))&&pinEq(CARD.audit,H(A))&&CARD.source.path===I.source.path&&CARD.audit.path===I.audit.path);
 ck("author card exact source origin",CARD.source_commit===I.source.commit&&CARD.module===I.module&&eq(CARD.endpoints,[I.full_endpoint]));
 ck("author full1 and13 callers",CARD.full_statement_count===1&&eq(CARD.explicit_argument_counts,[13])&&eq(CARD.argument_order,args));
 ck("author input exact complete source and audit",AI.source===S&&AI.audit===A&&AI.raw_type===pub.raw_type);
 ck("author actual readbacks agree",AI.source_read.content===S&&AI.source_read.sha===I.source.pin.git_blob&&AI.audit_read.content===A&&AI.audit_read.sha===I.audit.pin.git_blob);
 const expected=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","ng_0_0_4","growing_head_four","ng_four_second","growing_four_second","high_transition"];
 const four=P.declarations(I.actual_four_donor.content),five=P.declarations(I.actual_five_donor.content);
 ck("exact twelve donor identities",eq(AI.helpers.map(x=>x.name),expected)&&eq(I.literal_bindings.map(x=>x.name),expected));
 for(const n of expected){
  const d=(n==="high_transition"?five:four).find(x=>x.name===n),cur=map[n],h=AI.helpers.find(x=>x.name===n);
  ck("complete accepted donor equality "+n,!!d&&cur.whole===d.whole);
  ck("author exact helper content "+n,h.content===cur.whole.trimEnd()+"\n"&&h.content===d.whole.trimEnd()+"\n");
  ck("helper documentary pin "+n,pinEq(H(h.content),h.pin)&&pinEq(CARD.accepted_helpers.find(x=>x.name===n).pin,h.pin));
 }
 for(const[name,src,receipt]of [["FourElevenThirteenAffineIncomingProfile",I.actual_four_donor,I.actual_four_acceptance],["FiveNineNineIncomingProfile",I.actual_five_donor,I.actual_five_acceptance]]){
  const doc=AI.donors[name],N=JSON.parse(receipt.content),rec=N.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency."+name);
  ck(name+" independently retained donor source",doc.source===src.content&&pinEq(doc.source_pin,src.pin));
  ck(name+" independently retained saved acceptance",doc.acceptance===receipt.content&&pinEq(doc.acceptance_pin,receipt.pin)&&doc.acceptance_commit===receipt.commit);
  ck(name+" standalone accepted record",N.transcript_valid===true&&rec?.status==="STANDALONE_ACCEPTED_MODULE"&&N.verified_accepted_modules.includes(rec.module));
  ck(name+" accepted exact source digest",rec.source_sha256===src.pin.sha256&&rec.source_bytes===src.pin.bytes);
  ck(name+" three PASS stages",rec.stage_receipts.length===3&&rec.stage_receipts.every(x=>x.status==="PASS"));
  ck(name+" saved axiom inventory standard",Object.keys(rec.observed_axioms).length>0&&Object.values(rec.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 }
 const N4=JSON.parse(I.actual_four_acceptance.content),R4=N4.accepted.find(x=>x.module.endsWith(".FourElevenThirteenAffineIncomingProfile"));
 ck("repaired accepted Four identity distinct from old eed931",R4.source_sha256==="0259b8dd50abe28f626d545deb31cd1aae5fe7ebaa495f3927e865f2289e8c71"&&R4.source_sha256!=="132fae8ca6a3eceea8c93d4d53a851c9cbb305e82c230e4ac90bf2af85f931b9");
 ck("accepted Four execution source snapshot",R4.original_source_packet_commit==="6268906b87101f310c42e3c0a05b3d94b17aea33"&&N4.identity.run_id===51965385590&&N4.checks_passed===633&&N4.checks_failed===0);
 const oldPublic=four.find(x=>!x.private);
 ck("old public +3c fourth-premise distinction",oldPublic.raw_type.includes("5+5*b+3*c")&&oldPublic.raw_type.includes("(h3 :")&&!S.includes("actual196_four_eleven_thirteen_affine_incoming_profile"));
 ck("new input +2c no fourth premise",T.includes("(h2:columnSumdW2=5+5*b+2*c)")&&!T.includes("(h3:")&&!T.includes("columnSumdW3"));
 ck("positive current canonical width4 caller",T.includes("(hk:0<k)")&&T.includes("(hcanon:Canonical(orbit196k)dW)")&&T.includes("(hW:4≤W)"));
 const clauses=[
 ["current width", "5≤W∧∃r:Nat→Nat,∃L:Nat"],
 ["canonical predecessor","Canonical(orbit196(k-1))rL"],
 ["admissible and parent width","AdmissibleL(columnSumrL)∧5≤L"],
 ["next width","nextWidth(columnSumrL)L=W"],
 ["complete column join","∀i:Nat,i<W→nextColumns(columnSumrL)Li=columnSumdWi"],
 ["NG mode and width","carry(columnSumrL)L=0∧L=W"],
 ["NG columns","[2,5+b,12+3*b+c]"],
 ["NG low cut","=[0,0,0,1]"],
 ["NG reflected cut","=[0,0,1,1-b]"],
 ["NG width5/6","(L=5→b=1∧c=1)∧(L=6→b=0)"],
 ["G mode and width","carry(columnSumrL)L=1∧L+1=W"],
 ["G b0 selector","b=0∧c=1"],
 ["G first columns","[13,7,0]"],
 ["G first low","=[0,1,0,0]"],
 ["G first reflected","=[1,0,0,t]"],
 ["G first width5/6","(L=5→t=0)∧(L=6→t=0)"],
 ["G second columns","[13,16,0]"],
 ["G second low","=[0,1,1,0]"],
 ["G second reflected","=[1,1,0,t]"],
 ["G second width5/6","(L=5→t=1)∧(L=6→t=0)"],
 ["G third minimum width","6≤L∧[columnSumrL0,columnSumrL1,columnSumrL2]=[13,16,9]"],
 ["G third low","=[0,1,1,1]"],
 ["G third reflected","=[1,1,1,1]"],
 ["G b1 bounded witnesses","b=1∧∃zt:Nat,z≤1∧t≤1"],
 ["G b1 columns","[13,18,1+2*c+9*z]"],
 ["G b1 low","=[0,1,1,z]"],
 ["G b1 reflected","=[1,1,z,t]"],
 ["G b1 width5/6","(L=5→z=1∧t=1)∧(L=6→t=z)"]
 ];
 for(const[n,c]of clauses)ck("complete public clause "+n,T.includes(c));
 ck("no stronger-clock or entry premise",!T.includes("k-2")&&!T.includes("First228")&&!T.includes("Entry")&&!T.includes("0<k-1"));
 ck("one actual predecessor selection",(pub.body.match(/\bactual_predecessor k W d/g)||[]).length===1);
 ck("current width proven before predecessor call",pub.body.indexOf("have hW5")<pub.body.indexOf("actual_predecessor k W d")&&B.includes("columnSum_symmetricdW1"));
 ck("typed NG overlap carry identity",B.includes("havehh3n:carry(columnSumrL)2=1-b")&&B.includes("havehh3n:carry(columnSumrL)3=1-b"));
 ck("actual parent reflection for width4",B.includes("columnSum_symmetricrL1")&&B.includes("rw[hp1,hp2]aths"));
 ck("actual central parity uses",(pub.body.match(/ha\.2\.2\.2\.2 2/g)||[]).length===3);
 ck("NG new scalar formula",compact(map.ng_four_even_third.raw_type).includes("x=12+3*b+c∧a=1∧z=1-b"));
 ck("NG bit proof retains full NgCell",map.ng_four_even_third.body.includes("rcases h with")&&map.ng_four_even_third.body.includes("hbCases")&&map.ng_four_even_third.body.includes("hcCases"));
 ck("G full quotient correlations",compact(map.growing_four_even_third.raw_type).includes("_hlow:l=(x+u)/10")&&compact(map.growing_four_even_third.raw_type).includes("_hback:v=(x+t)/10")&&compact(map.growing_four_even_third.raw_type).includes("_hbu:b≤u"));
 ck("G new scalar direction",compact(map.growing_four_even_third.raw_type).includes("_hout:5+5*b+2*c=(x+u)%10+(7+2*b+9*u+v)%10"));
 ck("G wrap branch retained",compact(map.growing_four_even_third.raw_type).includes("u=1∧v=1∧x=9∧l=1∧t=1"));
 ck("G b1 new scalar retained",compact(map.growing_four_even_third.raw_type).includes("b=1∧u=1∧x=1+2*c+9*v∧l=v"));
 ck("accepted second receives reverse equality",map.growing_four_even.body.includes("hb hb1 he1.symm"));
 ck("new third receives forward equality",map.growing_four_even.body.includes("hbu ht2 hb2 he2")&&!map.growing_four_even.body.includes("hb2 he2.symm"));
 ck("actual first reflected quotient retained",compact(map.growing_four_even.body).includes("carryp(L-1)=(p1+carryp(L-2))/10"));
 ck("actual second reflected quotient retained",compact(map.growing_four_even.body).includes("carryp(L-2)=(p2+carryp(L-3))/10"));
 ck("low2 same first reflected bit",compact(map.growing_four_even.body).includes("havehl2:carryp2=carryp(L-1):=ht1.transhl2old"));
 ck("parent clock not reselected",!pub.body.includes("actual_predecessor (k-1)")&&!pub.body.includes("ThirteenEighteen"));
 ck("author checks honestly attributed",AC.checks_passed===62&&AC.checks_failed===0&&AC.lean_compilation_verified===false&&AC.diagnostic_executions_in_this_checker===0);
 ck("saved diagnostics agree across documents",eq(DIAG,AI.diagnostic)&&eq(LATCH,AI.diagnostic_latch)&&eq(LATCH,CARD.diagnostic_latch));
 ck("diagnostic latch closed once",LATCH.state==="CLOSED_SPENT_ONCE"&&LATCH.requests===1&&LATCH.accepted_scalar_retests===0);
 ck("saved NG diagnostic only",DIAG.ng.assignments===304&&DIAG.ng.satisfying_antecedents===4&&DIAG.ng.counterexamples.length===0);
 ck("saved G diagnostic only",DIAG.growing.assignments===1216&&DIAG.growing.satisfying_antecedents===13&&DIAG.growing.counterexamples.length===0);
 ck("diagnostic computational qualification",DIAG.classification==="COMPUTATIONAL_EVIDENCE_ONLY_NOT_LEAN_VERIFICATION"&&DIAG.accepted_scalar_retests===0);
 ck("prepublication equality-direction note retained",I.author_documents["PREPUBLICATION_NOTES.json"].content.includes("he2 instead of he2.symm"));
 const PUBL=I.publication;
 ck("pair actual sole retired FOUR parent",eq(PUBL.pair_metadata.parents.map(x=>x.sha),["7b306e7e3bb4f6fee122f43a09c56490e6e9e9d4"]));
 ck("pair actual two-source delta",PUBL.pair_delta.files.length===2&&PUBL.pair_delta.files.every(x=>x.status==="added")&&eq(PUBL.pair_delta.files.map(x=>x.filename).sort(),[I.source.path,I.audit.path].sort()));
 ck("docs sole pair parent",eq(PUBL.docs_metadata.parents.map(x=>x.sha),[I.source.commit]));
 ck("docs exact eleven additions",PUBL.docs_delta.files.length===11&&PUBL.docs_delta.files.every(x=>x.status==="added")&&eq(PUBL.docs_delta.files.map(x=>x.filename).sort(),Object.values(I.author_documents).map(x=>x.path).sort()));
 ck("final actual sole docs parent",eq(PUBL.final_metadata.parents.map(x=>x.sha),[PUBL.docs_metadata.sha]));
 ck("final actual sole receipt addition",PUBL.final_delta.files.length===1&&PUBL.final_delta.files[0].filename===I.author_receipt.path&&PUBL.final_delta.files[0].status==="added");
 ck("author receipt exact origins",AR.source_pair.sha===I.source.commit&&AR.documentation_commit.sha===PUBL.docs_metadata.sha);
 ck("author receipt binds thirteen prior full files",AR.complete_files.length===13&&AR.complete_files.every(x=>{const f=files.find(y=>y.path===x.path);return f&&pinEq(x,H(f.content))&&x.complete_readback===true&&x.exact_content_match===true;}));
 ck("author returned reproduction attributed",AR.author_returned_byte_reproduction.exact===true&&AR.author_returned_byte_reproduction.passed===62&&AR.author_returned_byte_reproduction.failed===0);
 ck("author receipt native boundary",AR.native_compilation_verified===false&&CARD.native_verified===false&&CARD.source_only===true);
 ck("shared preliminary and lookup contributions disclosed",I.participation.received_root_preliminary_classification===true&&I.participation.accepted_four_receipt_lookup_supplied===true&&I.participation.authored_current_source===false&&I.participation.supplied_current_source_or_scalar_proof===false);
 ck("twenty-two independent mathematical findings",I.findings.length===22&&new Set(I.findings.map(x=>x.id)).size===22);
 ck("no forbidden operations",Object.values(I.operations).every(x=>x===0));
 return {schema:"p196-r134-four-eleven-even-third-independent-checks-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
