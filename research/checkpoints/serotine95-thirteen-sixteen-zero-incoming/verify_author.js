function checkThirteenSixteenZero(I,U,G,P) {
 const checks=[],add=(name,p)=>checks.push({name,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(t,p)=>{const b=U.utf8encode(t);return b.length===p.bytes&&U.sha256(b)===p.sha256&&G(b,U)===p.git_blob;};
 const S=I.source.content,A=I.audit.content,ds=P.declarations(S),pub=ds.filter(x=>!x.private),ae=P.auditExamples(A);
 add("complete source pin",pin(S,I.source.pin));add("complete audit pin",pin(A,I.audit.pin));
 add("both actual paired origins",I.source.commit===I.audit.commit&&I.source.commit===I.pair_actual.sha);
 add("actual sole retirement parent",I.pair_actual.parents.length===1&&I.pair_actual.parents[0].sha==="eefe07e6ab34c097d440bbf875cad86a4a5f7ec1");
 add("exact two paired additions",I.pair_delta.length===2&&I.pair_delta.every(x=>!x.old&&[I.source.path,I.audit.path].includes(x.path)));
 add("source actual path binding",I.pair_delta.some(x=>x.path===I.source.path&&x.current.sha===I.source.pin.git_blob));
 add("audit actual path binding",I.pair_delta.some(x=>x.path===I.audit.path&&x.current.sha===I.audit.pin.git_blob));
 add("both complete original file readbacks",I.pair_readbacks.source_exact&&I.pair_readbacks.audit_exact);
 add("Foundation only",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 add("audit exact candidate import",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.module]));
 add("ten declarations and nine private",ds.length===10&&ds.filter(x=>x.private).length===9);
 add("one complete public endpoint",pub.length===1&&pub[0].name===I.endpoint&&ae.length===1);
 add("entire raw public type equals literal audit",pub[0].raw_type===ae[0].raw_type&&pub[0].raw_type===I.raw_public_type);
 add("raw209 trimmed203 bytes",U.utf8encode(I.raw_public_type).length===209&&U.utf8encode(I.raw_public_type.trim()).length===203);
 const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 add("exact9 explicit callers",eq(P.explicitArguments(I.raw_public_type),args)&&eq(I.argument_order,args));
 add("literal full endpoint application",ae[0].body.trim()==="by\n  exact "+I.module+"."+I.endpoint+" "+args.join(" "));
 add("both complete axiom requests",S.includes("#print axioms "+I.endpoint)&&A.includes("#print axioms "+I.module+"."+I.endpoint));
 add("no holes or custom axioms",!/\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^(axiom|constant|opaque)\s/m.test(S+"\n"+A));
 for(const x of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])add("explicit source option "+x,S.includes("set_option "+x));
 add("complete source assembly",I.source_assembly.header+I.donors.slice(0,6).map(x=>x.content).join("")+I.source_assembly.newBlocks+I.source_assembly.publicBlock+I.source_assembly.footer===S);
 add("seven complete accepted private helpers",I.donors.length===7);
 for(const [key,src] of Object.entries(I.donor_sources)){
  const rec=I.donor_receipts[key],saved=JSON.parse(rec.content),accepted=saved.accepted.filter(x=>x.source_sha256===src.pin.sha256),record=I.selected_accepted_records[key];
  add("complete donor source "+key,pin(src.content,src.pin));add("whole saved acceptance receipt "+key,pin(rec.content,rec.pin));
  add("unique exact accepted source "+key,accepted.length===1&&accepted[0].source_bytes===src.pin.bytes);
  add("all three donor stages accepted "+key,accepted.length===1&&accepted[0].stage_receipts.length===3&&accepted[0].stage_receipts.every(x=>x.status==="PASS"));
  add("receipt zero parser failures "+key,saved.checks_failed===0);
  add("selected actual accepted record "+key,eq(record.record,accepted[0])&&eq(record.identity,saved.identity)&&record.receipt_status===saved.status);
  add("all public donor interfaces inspected "+key,eq(I.public_provider_inspection[key].public_endpoints,P.declarations(src.content).filter(x=>!x.private).map(x=>({name:x.name,raw_type:x.raw_type,argument_order:P.explicitArguments(x.raw_type)}))));
 }
 add("Thirteen partial-cohort status retained",I.selected_accepted_records.Thirteen.receipt_status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
 for(const d of I.donors){
  const old=P.declarations(I.donor_sources[d.source].content).find(x=>x.name===d.name),now=ds.find(x=>x.name===d.name);
  add("literal accepted helper "+d.name,old?.private&&now?.private&&old.whole===d.content&&now.whole===d.content);
  add("complete donor block pin "+d.name,pin(d.content,d.pin));
  add("donor original locator "+d.name,d.source_commit===I.donor_sources[d.source].commit&&d.source_path===I.donor_sources[d.source].path);
 }
 add("Foundation complete source",pin(I.foundation.content,I.foundation.pin));
 const B=pub[0].body,C=ds.find(x=>x.name==="admissible_output_cannot_start_thirteen_sixteen_zero").body;
 for(const text of ["(hk : 0 < k)","Canonical (orbit 196 k) d W","(hW : 4 ≤ W)","columnSum d W 0 = 13","columnSum d W 1 = 16","columnSum d W 2 = 0"])add("explicit caller "+text,I.raw_public_type.includes(text));
 add("no fourth-column or additional history caller",!I.raw_public_type.includes("columnSum d W 3")&&!I.raw_public_type.includes("k-1"));
 add("public conclusion precisely False",I.raw_public_type.trim().endsWith(": False"));
 add("W4 boundary before predecessor",B.indexOf("columnSum_symmetric d W 1")>=0&&B.indexOf("columnSum_symmetric d W 1")<B.indexOf("actual_predecessor k W d hk hcanon hW5"));
 add("all three supplied column joins",["(hcols 0 (by omega)).trans h0","(hcols 1 (by omega)).trans h1","(hcols 2 (by omega)).trans h2"].every(x=>B.includes(x)));
 add("accepted actual predecessor once",(B.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1);
 add("growing mode excluded by accepted output bound",C.includes("growing_outer_at_most_ten p L ha hg")&&C.includes("carry_bounded p L ha.2.2.1 L"));
 add("accepted actual head13 cell",C.includes("ng_0_0_thirteen _ _ _")&&C.includes("ng_cell p L 0 0 0 13"));
 add("second uses exact prior low0/ref1",C.includes("ng_cell p L 1 0 1 16 ha (by omega) hng hl1 hh1 h1"));
 add("third uses exact prior low1/ref0",C.includes("ng_cell p L 2 1 0 0 ha (by omega) hng hl2 hh2 h2"));
 add("new second scalar full conclusion",ds.find(x=>x.name==="ng_0_1_sixteen").raw_type.includes("x = 18 ∧ a = 1 ∧ b = 0"));
 add("accepted third scalar exact impossible cell",ds.find(x=>x.name==="ng_1_0_zero_impossible").raw_type.includes("NgCell x 1 0 0 a b"));
 add("historical two-cell diagnostic code pinned",pin(I.new_scalar_code,I.new_scalar_code_pin));
 add("historical mixed diagnostic closed once",I.new_scalar_latch.state==="CLOSED1_RESULT_SAVED"&&I.new_scalar_latch.invocations===1);
 add("exact historical diagnostic152/1/0",I.new_scalar_diagnostic.assignments===152&&I.new_scalar_diagnostic.antecedents===1&&I.new_scalar_diagnostic.failure_count===0);
 add("unique16 witness and emptyzero cell",eq(I.new_scalar_diagnostic.rows[0].witnesses,[{x:18,a:1,b:0}])&&I.new_scalar_diagnostic.rows[1].witnesses.length===0);
 add("historical mixed diagnostic count preserved",I.operations.new_scalar_diagnostic_invocations===1&&I.operations.accepted_scalar_replays===1&&I.operations.new_scalar_assignments===76&&I.operations.already_accepted_scalar_assignments===76);
 add("no accepted proof native original binary or ref action",["accepted_proof_replays","native_runs","Lean_invocations","original_endpoint_requests","binary_reads","ref_mutations"].every(k=>I.operations[k]===0));
 add("no scalar rerun after discovery",I.provenance_correction.diagnostic.invocations_after_discovery===0&&I.provenance_correction.diagnostic.invocations_before_discovery===1);
 add("source and audit unchanged by provenance correction",I.provenance_correction.source_changed===false&&I.provenance_correction.audit_changed===false&&I.provenance_correction.actual_accepted_helpers===7);
 add("native and P196 status honest",I.native_acceptance===false&&I.original196_status==="UNDECIDED");
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-source-author-static-checks-v1",status:failures.length?"AUTHOR_STATIC_BLOCKED":"AUTHOR_SOURCE_STATIC_PASS_NATIVE_PENDING",module:I.module,source_commit:I.source.commit,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,full_type_count:1,explicit_argument_count:9,new_scalar_diagnostic_executions:1,native_acceptance:false,lean_parse_verified:false,original196_status:"UNDECIDED"};
}