function reviewThreeSixNineIndependent(I,U,G,P) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const count=(s,x)=>s.split(x).length-1;
 const balanced=s=>{const st=[];for(const c of s){if("([{".includes(c))st.push(c);else if(")]}".includes(c)){const q=st.pop();if("([{".indexOf(q)!==")]}".indexOf(c))return false;}}return st.length===0;};
 const C=I.candidate,E=I.evidence,doc=n=>I.documents.find(x=>x.name===n),J=n=>JSON.parse(doc(n).text);
 const A=JSON.parse(I.author.input_text),R=J("REUSE_AND_DEPENDENCY_BINDINGS.json"),B=J("API_BINDINGS.json"),K=J("CORRECTIONS.json"),S=J("SOURCE_ASSEMBLY.json");
 const D=P.declarations(C.source.text),D0=P.declarations(I.initial_source.text),d=D.find(x=>x.name===C.endpoint),a=P.auditExamples(C.audit.text);
 const endpoint=C.module+"."+C.endpoint;
 for(const [key,v] of [["source",C.source],["audit",C.audit],["initial source",I.initial_source],["author final receipt",I.author_receipt]]){
  ck(key+" complete byte identity",eq(pin(v.text),v.pin)&&v.returned_git===v.pin.git_blob);
 }
 ck("fixed candidate source13394/SHA",C.source.pin.bytes===13394&&C.source.pin.sha256==="8193994f3dd6eaeca065e36ca567d644b479c37f340ce4b8895718249aad6e96");
 ck("fixed literal audit1498/SHA",C.audit.pin.bytes===1498&&C.audit.pin.sha256==="1739f650c4ba4d69e6f04aaff0f9d52c0920145177f9d1626594f01721ad4914");
 ck("exact16 declarations/one public",D.length===16&&D.filter(x=>!x.private).length===1&&!!d);
 ck("complete raw audit equality",a.length===1&&a[0].raw_type===d.raw_type);
 ck("exact raw998/trim992",pin(d.raw_type).bytes===998&&pin(d.raw_type.trim()).bytes===992);
 ck("both complete types balanced",balanced(d.raw_type)&&balanced(a[0].raw_type));
 ck("nine callers and original guards",eq(P.explicitArguments(d.raw_type),["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 ck("audit exact public term application",a[0].body.includes(endpoint+"\n    k W d hk hcanon hW h0 h1 h2"));
 ck("audit correct import and namespace scope",C.audit.text.startsWith("import "+C.module+"\n")&&C.audit.text.includes("open DecimalDigits FoldedDecimal Lychrel196"));
 ck("exact Foundation plus Global imports",eq(C.source.text.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 ck("strict source and audit options",[C.source.text,C.audit.text].every(x=>x.includes("set_option autoImplicit false")&&x.includes("set_option Elab.async false")));
 ck("no proof escape or linter relaxation",!/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b|set_option\s+linter/.test(C.source.text.replace(/#print axioms [^\n]*/g,"")));
 ck("author API current paired origins",B.source_commit===C.pair&&B.audit_commit===C.pair);
 ck("author API exact source/audit pin",B.source.sha256===C.source.pin.sha256&&B.source.git_blob_sha===C.source.pin.git_blob&&B.audit.sha256===C.audit.pin.sha256&&B.audit.git_blob_sha===C.audit.pin.git_blob);
 ck("all four API type maps exact",B.raw_public_types[endpoint]===d.raw_type&&B.raw_expanded_types[endpoint]===a[0].raw_type&&B.full_public_types[endpoint]===d.raw_type.trim()&&B.full_expanded_types[endpoint]===a[0].raw_type.trim());
 ck("full1 and complete9 argument map",B.full_type_count===1&&B.explicit_argument_counts[endpoint]===9&&eq(B.argument_order[endpoint],P.explicitArguments(d.raw_type)));
 ck("no extra current fourth premise",!d.raw_type.slice(0,d.raw_type.indexOf("6 ≤ W")).includes("columnSum d W 3"));
 ck("current width4 reflection before predecessor",d.body.indexOf("rw [hi,h1,h2] at hs")<d.body.indexOf("actual_predecessor k W d hk hcanon hW5"));
 ck("one SAME predecessor extraction",count(d.body,"actual_predecessor k W d hk hcanon hW5")===1&&d.body.includes("⟨r,L,hprev,ha,hL,hstep,hcols⟩"));
 ck("all three emitted targets from same join",[0,1,2].every(i=>d.body.includes("(hcols "+i+" (by omega)).trans h"+i)));
 ck("both mode alternatives explicitly handled",d.body.includes("by_cases hng : carry (columnSum r L) L = 0")&&d.body.includes("have hg : carry (columnSum r L) L = 1 := by omega"));
 for(const row of I.documents)ck("complete author document "+row.name,eq(pin(row.text),row.pin)&&row.returned_git===row.pin.git_blob);
 ck("complete476502 author input identity",eq(pin(I.author.input_text),I.author.input_pin)&&I.author.input_pin.bytes===476502);
 for(const q of I.author.input_ranges)ck("complete author input range "+q.path,eq(pin(I.author.input_text.slice(q.start,q.end)),q.pin)&&q.returned_git===q.pin.git_blob);
 ck("five ordered input ranges cover whole",I.author.input_ranges.length===5&&I.author.input_ranges[0].start===0&&I.author.input_ranges.at(-1).end===I.author.input_text.length&&I.author.input_ranges.every((q,i)=>i===0||q.start===I.author.input_ranges[i-1].end));
 ck("returned author85 checks reproduced exactly",I.author.returned_reproduction_exact===true&&I.author.returned_reproduction.checks_passed===85&&I.author.returned_reproduction.checks_failed===0&&eq(I.author.returned_reproduction,J("AUTHOR_CHECKS.json")));
 ck("author embeds exact current source and audit",A.files.source.content===C.source.text&&A.files.audit.content===C.audit.text);
 const bindings={donor_generic:R.accepted_generic_source.pin,donor_small:R.accepted_small_ng_source.pin,donor_affine:R.accepted_affine_source.pin,accepted_five:R.accepted_generic_source.receipt_pin,accepted_four:R.accepted_small_ng_source.receipt_pin,global_source:R.direct_public_provider.source_pin,global_record:R.direct_public_provider.acceptance_pin,global_intake:R.direct_public_provider.intake_pin};
 const fileMap={donor_generic:"generic_source",donor_small:"small_source",donor_affine:"affine_source",accepted_five:"generic_result",accepted_four:"small_result",global_source:"global_source",global_record:"global_acceptance",global_intake:"global_intake"};
 for(const [key,v] of Object.entries(E)){
  ck("independently fetched complete "+key,eq(pin(v.text),v.pin)&&v.returned_git===v.pin.git_blob);
  ck("declared accepted pin "+key,eq(v.pin,bindings[key]));
  ck("complete actual author binding "+key,v.text===A.files[fileMap[key]].content&&v.returned_git===A.files[fileMap[key]].sha);
 }
 ck("exact twelve reused private declarations",R.private_literal_donor_count===12&&R.literal_donors.length===12);
 for(const donor of R.literal_donors){
  const original=Object.values(E).find(e=>e.origin.commit===donor.origin.commit&&e.origin.path===donor.origin.path);
  const x=D.find(x=>x.name===donor.name),y=original&&P.declarations(original.text).find(x=>x.name===donor.name);
  ck("whole accepted source for "+donor.name,!!original&&eq(original.pin,donor.whole_source_pin));
  ck("literal accepted private block "+donor.name,!!x&&x.private&&!!y&&y.private&&x.whole===y.whole&&x.whole===donor.text);
 }
 const accepted5=JSON.parse(E.accepted_five.text),accepted4=JSON.parse(E.accepted_four.text);
 for(const [label,declared,result,source] of [["generic",R.accepted_generic_source,accepted5,E.donor_generic],["small",R.accepted_small_ng_source,accepted4,E.donor_small],["affine",R.accepted_affine_source,accepted5,E.donor_affine]]){
  const record=result.accepted.find(x=>x.module===declared.selected_saved_record.module);
  ck(label+" actual selected acceptance record",eq(record,declared.selected_saved_record));
  ck(label+" accepted whole-source digest",record.source_sha256===source.pin.sha256&&record.source_bytes===source.pin.bytes);
  ck(label+" all3 accepted receipts",record.status==="STANDALONE_ACCEPTED_MODULE"&&record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
 }
 ck("saved donor results independently valid",accepted5.checks_failed===0&&accepted4.checks_failed===0&&accepted5.checks_passed===531&&accepted4.checks_passed===429);
 const global=JSON.parse(E.global_record.text),intake=JSON.parse(E.global_intake.text),gi=intake.modules.find(x=>x.module===global.module),gp=P.declarations(E.global_source.text).find(x=>x.name==="actual196_outer_one_tail");
 ck("Global actual accepted source and record",global.status==="STANDALONE_ACCEPTED_MODULE"&&global.source_sha256===E.global_source.pin.sha256&&global.source_bytes===3700&&global.stage_receipts.length===3&&global.stage_receipts.every(x=>x.status==="PASS"));
 ck("Global public exact five caller API",eq(P.explicitArguments(gp.raw_type),["t","d","W","hc","hzero"])&&gp.raw_type.includes("columnSum d W 1 ≤ 10 ∧"));
 ck("Global has no extra clock or width guard",!gp.raw_type.slice(0,gp.raw_type.indexOf("columnSum d W 1")).includes("0 < t")&&!gp.raw_type.slice(0,gp.raw_type.indexOf("columnSum d W 1")).includes("≤ W"));
 ck("Global prior actual518 intake",intake.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&intake.checks_passed===518&&intake.checks_failed===0);
 ck("Global saved intake source and selected-record hashes",gi.source.sha256===E.global_source.pin.sha256&&gi.source.git_blob===E.global_source.pin.git_blob&&gi.accepted_module.sha256===E.global_record.pin.sha256);
 ck("Global object metadata only unchanged",gi.object.bytes===133256&&gi.object.sha256===global.object.sha256&&gi.object.git_blob===R.direct_public_provider.original_object_metadata.git_blob&&I.operations.binary===0);
 ck("NG head exact accepted cell",d.body.includes("ng_cell (columnSum r L) L 0 0 0 3")&&d.body.includes("ng_zero_zero (columnSum r L 0) 3"));
 ck("NG second exact accepted upper cell",d.body.includes("ng_cell (columnSum r L) L 1 0 1 6")&&d.body.includes("ng_zero_one_up_to_eight (columnSum r L 1) 6"));
 ck("NG canonical outer1 and second13 explicit",d.body.includes("have hp0n : columnSum r L 0 = 1")&&d.body.includes("have hp1n : columnSum r L 1 = 13"));
 ck("Global applied directly to SAME row",d.body.includes(R.direct_public_provider.endpoint+"\n        (k-1) r L hprev hp0n")&&d.body.includes("have hbound := hglobal.1"));
 const second=D.find(x=>x.name==="growing_three_six_second_scalar"),third=D.find(x=>x.name==="growing_three_six_nine_third_scalar"),growth=D.find(x=>x.name==="incoming_three_six_nine_g");
 ck("exact two new symbolic scalars",eq(R.new_private_scalar_proofs,[second.name,third.name]));
 ck("second scalar exact reflected quotient",second.raw_type.includes("(_hback : u = (x+v)/10)")&&second.raw_type.includes("(_hout : 6 = (x+1)%10+(12+u)%10)")&&second.raw_type.includes("x = 3+9*u"));
 ck("second scalar bounded u and v split",second.body.includes("rcases huCases with rfl | rfl")&&second.body.includes("rcases hvCases with rfl | rfl")&&second.body.includes("Nat.reduceMod] at * <;> omega"));
 ck("third scalar exact next reflected quotient",third.raw_type.includes("(_hback : v = (x+t)/10)")&&third.raw_type.includes("(_hout : 9 = (x+u)%10+(3+9*u+v)%10)")&&third.raw_type.includes("x = 6+9*v"));
 ck("third scalar all u v t cases normalized",["u","v","t"].every(x=>third.body.includes("rcases h"+x+"Cases with rfl | rfl"))&&third.body.includes("Nat.reduceMod] at * <;> omega"));
 ck("growth bits defined on same cuts",growth.body.includes("let u := carry p (L-1)")&&growth.body.includes("let v := carry p (L-2)")&&growth.body.includes("let t := carry p (L-3)"));
 ck("growth all three cut bounds from same admissibility",["1","2","3"].every(x=>growth.body.includes("ha.2.2.1 (L-"+x+") (Nat.sub_le L "+x+")")));
 ck("growth accepted head leaves reflected u free",growth.body.includes("growing_head_small _ _ _ 3")&&growth.body.includes("change p 0 = 12 at hp0")&&!growth.body.includes("have hu0"));
 ck("second emission and quotient use same u v",growth.body.includes("change 6 = (p 1+1)%10 + (12+u)%10 at he1")&&growth.body.includes("change u = (p 1+v)/10 at hback1")&&growth.body.includes("hu hv hback1 he1"));
 ck("accepted second low-carry supplier exact premises",growth.body.includes("affine_low_carry 3 u 1 (by decide) (by decide) hu (by decide)"));
 ck("third emission and quotient use same u v t",growth.body.includes("change 9 = (p 2+u)%10 + (3+9*u+v)%10 at he2")&&growth.body.includes("change v = (p 2+t)/10 at hback2")&&growth.body.includes("hu hv ht hback2 he2"));
 ck("accepted third low-carry supplier exact premises",growth.body.includes("affine_low_carry 6 v u (by decide) (by decide) hv hu"));
 ck("all scalar/carry facts returned on same p",growth.body.includes("⟨u,v,t,hu,hv,ht,hp0,hp1,hp2,hl1,hl2,hl3,rfl,rfl,rfl⟩"));
 ck("G width from exact same step",d.body.includes("have hwidth : L+1 = W")&&d.body.includes("simpa only [nextWidth,if_neg hng] using hstep"));
 ck("L4 reflection uses actual source second/third",d.body.includes("columnSum_symmetric r L 1")&&d.body.includes("rw [hi,hp1,hp2] at hs"));
 ck("L5 source center parity retained",d.body.includes("columnSum r L 2 = r 2 + r 2")&&d.body.includes("rw [hp2] at hcenter")&&d.body.includes("have hv0 : v = 0 := by omega"));
 ck("L5 same-cut t=u direction",d.body.includes("have hi3 : L-3 = 2")&&d.body.includes("exact ⟨hv0,hcut.symm.trans hl2⟩"));
 ck("L6 same-cut t=v direction",d.body.includes("have hi : L-3 = 3")&&d.body.includes("exact hcut.symm.trans hl3"));
 ck("full output same canonical clock",d.raw_type.includes("Canonical (orbit 196 (k-1)) r L"));
 ck("full output exact width and universal column joins",d.raw_type.includes("nextWidth (columnSum r L) L = W")&&d.raw_type.includes("nextColumns (columnSum r L) L i = columnSum d W i"));
 ck("full output growth and width minimum",d.raw_type.includes("6 ≤ W ∧")&&d.raw_type.includes("Admissible L (columnSum r L) ∧ 5 ≤ L")&&d.raw_type.includes("carry (columnSum r L) L = 1 ∧ L+1 = W"));
 ck("full output every affine branch and bit",d.raw_type.includes("∃ u v t : Nat, u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1")&&d.raw_type.includes("[12,3+9*u,6+9*v]"));
 ck("full output both exact carry arrays",d.raw_type.includes("] = [0,1,u,v]")&&d.raw_type.includes("] = [1,u,v,t]"));
 ck("full output both corners without false u0",d.raw_type.includes("(L = 5 → v = 0 ∧ t = u) ∧ (L = 6 → t = v)")&&!d.raw_type.includes("u = 0"));
 ck("full witness assembly preserves all fields",d.body.includes("⟨hW6,r,L,hprev,ha,hL5,hstep,hcols,hg,hwidth,u,v,t,hu,hv,ht,?_,?_,?_,hfive,hsix⟩"));
 const corr=K.source_separator_correction;
 ck("exact one-byte separator decrease",I.initial_source.pin.bytes-C.source.pin.bytes===1);
 ck("complete source separator forward inverse",I.initial_source.text.replace(corr.old,corr.new)===C.source.text&&C.source.text.replace(corr.new,corr.old)===I.initial_source.text);
 ck("unique exact separator frames",count(I.initial_source.text,corr.old)===1&&count(C.source.text,corr.new)===1);
 ck("initial corrected declaration order identical",eq(D.map(x=>x.name),D0.map(x=>x.name)));
 for(const x of D){const old=D0.find(y=>y.name===x.name);ck("unchanged initial theorem type "+x.name,x.raw_type===old.raw_type);if(x.name!=="affine_low_carry")ck("unchanged initial whole declaration "+x.name,x.whole===old.whole);}
 ck("affine correction changes separator only",D.find(x=>x.name==="affine_low_carry").whole.trimEnd()===D0.find(x=>x.name==="affine_low_carry").whole.trimEnd());
 ck("all initial proof tokens unchanged",C.source.text.replace(/\s/g,"")===I.initial_source.text.replace(/\s/g,""));
 ck("withdrawn preliminary reflected-cut error recorded",K.preliminary_cut_correction.withdrawn==="reflected10uv/L5u=v0"&&K.preliminary_cut_correction.corrected==="reflected1uvt/L5v0 and t=u/L6t=v");
 ck("complete source assembly exact",S.header+S.declarations.map(x=>x.whole).join("")+S.footer===C.source.text);
 ck("actual corrected pair sole initial parent",I.metadata.pair.sha===C.pair&&I.metadata.pair.parents.length===1&&I.metadata.pair.parents[0].sha===I.initial_source.origin.commit);
 ck("actual docs sole corrected pair",I.metadata.docs.sha===C.docs&&I.metadata.docs.parents.length===1&&I.metadata.docs.parents[0].sha===C.pair);
 ck("actual final sole docs",I.metadata.final.sha===C.final&&I.metadata.final.parents.length===1&&I.metadata.final.parents[0].sha===C.docs);
 ck("correction exact one source modification",I.deltas.correction.files.length===1&&I.deltas.correction.files[0].filename===C.source.origin.path&&I.deltas.correction.files[0].status==="modified");
 ck("docs exact20 additions",I.deltas.docs.files.length===20&&I.deltas.docs.files.every(x=>x.status==="added"&&x.filename.startsWith(C.prefix+"/")&&!x.filename.startsWith(C.prefix+"/sources/")));
 ck("author final exact receipt-only addition",I.deltas.final.files.length===1&&I.deltas.final.files[0].status==="added"&&I.deltas.final.files[0].filename===I.author_receipt.origin.path);
 ck("prior template roles explicitly disclosed",I.disclosure.includes("R134 previously authored")&&I.disclosure.includes("Root95 authored this ThreeSixNine"));
 ck("author and reviewer diagnostic/proof runs remain zero",R.new_scalar_diagnostic_runs===0&&R.accepted_proof_executions===0&&Object.values(I.operations).every(x=>x===0));
 ck("native and P196 remain pending",B.native_acceptance===false&&I.original196_status==="UNDECIDED");
 return {schema:"p196-three-six-nine-independent-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,blockers:checks.filter(x=>!x.pass).map(x=>x.name),author_checks_attributed:85,native_acceptance:false,lean_parse_verified:false,new_scalar_diagnostics:0,accepted_proof_reexecutions:0,original196_status:"UNDECIDED"};
}
