function reviewThreeNineFour(Q,H,parse){
 const checks=[],C=(id,ok,evidence=null)=>checks.push({id,status:ok?"PASS":"FAIL",evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(t,p)=>["bytes","sha256"].every(k=>H(t)[k]===p[k])&&H(t).git_blob===(p.git_blob||p.git_blob_sha1);
 const D=Q.documents,M=JSON.parse(D["AUTHOR_INPUTS_MANIFEST.json"]),A=JSON.parse(M.parts.map(x=>D[x.path]).join(""));
 const S=parse(Q.source),B=parse(Q.audit),pub=S.declarations.find(x=>!x.private),fqn=A.module+"."+A.endpoint;
 C("current full source identity",pin(Q.source,Q.identity.source));
 C("current full audit identity",pin(Q.audit,Q.identity.audit));
 C("source actual paired path",Q.pair_bindings.source.commit===Q.identity.pair&&Q.pair_bindings.source.entry.sha===H(Q.source).git_blob);
 C("audit actual paired path",Q.pair_bindings.audit.commit===Q.identity.pair&&Q.pair_bindings.audit.entry.sha===H(Q.audit).git_blob);
 C("author input current source equality",A.source.text===Q.source&&A.audit.text===Q.audit);
 C("fourteen declarations thirteen private one public",S.declarations.length===14&&S.declarations.filter(x=>x.private).length===13&&S.declarations.filter(x=>!x.private).length===1);
 C("actual public endpoint",pub.name==="actual196_three_nine_four_incoming_profile"&&A.endpoint===pub.name);
 C("exact two source imports",eq(S.imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 C("sole audit import",eq(B.imports,[A.module]));
 C("explicit source namespace",Q.source.includes("namespace "+A.module+"\n")&&Q.source.endsWith("end "+A.module+"\n"));
 function balanced(t){const stack=[],pair={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==pair[c])return false;}return stack.length===0;}
 for(const[k,t]of [["source",Q.source],["audit",Q.audit]]){
  C(k+" imports own open names",t.includes("open DecimalDigits FoldedDecimal Lychrel196"));
  C(k+" autoImplicit false",t.includes("set_option autoImplicit false"));
  C(k+" Elab.async false",t.includes("set_option Elab.async false"));
  C(k+" no holes or alternate execution",!/\b(sorry|admit|unsafe|native_decide|run_tac)\b/.test(t));
  C(k+" no introduced axioms",!/^\s*(?:private\s+)?axiom\b/m.test(t));
 }
 C("complete raw type balanced",balanced(pub.raw));
 C("one imported example",B.examples.length===1);
 C("literal complete source audit type equality",B.examples[0].raw===pub.raw);
 C("843 raw and837 trimmed bytes",H(pub.raw).bytes===843&&H(pub.raw.trim()).bytes===837);
 C("nine exact caller order",eq(S.argumentsOf(pub.raw),["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 C("direct complete audit term",Q.audit.includes(fqn+"\n    k W d hk hcanon hW h0 h1 h2"));
 C("sole simple source axiom print",eq(S.axioms,[A.endpoint]));
 C("sole full audit axiom print",eq(B.axioms,[fqn]));
 C("document raw and trimmed type exact",A.api.endpoints[0].raw_type===pub.raw&&A.api.endpoints[0].trimmed_type===pub.raw.trim());
 C("same source audit origin identities",A.api.source_origin_commit===Q.identity.pair&&A.api.audit_origin_commit===Q.identity.pair);
 C("raw and trimmed type pins",pin(pub.raw,A.api.endpoints[0].raw_type_pin)&&pin(pub.raw.trim(),A.api.endpoints[0].trimmed_type_pin));
 for(const part of M.parts)C("complete author part "+part.index,pin(D[part.path],part));
 C("seven complete parts whole identity",M.parts.length===7&&pin(M.parts.map(x=>D[x.path]).join(""),M.whole));
 for(const[path,t]of Object.entries(D)){const e=Q.document_entries.find(x=>x.path===path);C("actual document path "+path,!!e&&e.type==="blob"&&H(t).git_blob===e.sha&&H(t).bytes===e.size);}
 const originalSources={FiveNineNine:parse(A.evidence.fivenine_source.text),TwoElevenThirteenR1:parse(A.evidence.donor_small.text)};
 const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition","growing_head_small","ng_0_1_9","ng_zero_zero","ng_zero_one_up_to_eight"];
 C("exact twelve donor names",eq(A.donors.map(x=>x.name),donorNames));
 for(const d of A.donors){
  const old=originalSources[d.origin].declarations.find(x=>x.name===d.name),now=S.declarations.find(x=>x.name===d.name);
  C("literal complete donor "+d.name,old?.private===true&&now?.private===true&&old.whole===now.whole&&now.whole===d.text);
  C("donor exact text identity "+d.name,pin(d.text,d.pin));
  const origin=d.origin==="FiveNineNine"?A.evidence.fivenine_source:A.evidence.donor_small;
  C("donor whole source origin "+d.name,d.source_origin.commit===origin.origin.commit&&d.source_origin.path===origin.origin.path&&pin(origin.text,d.whole_source_pin)&&d.accepted_native===true);
 }
 for(const[key,e]of [...Object.entries(A.evidence),["template",A.template]]){
  const actual=Q.origin_reads[key];
  C("complete actual evidence identity "+key,pin(e.text,e.pin)&&actual.complete_read&&actual.exact&&pin(e.text,actual.pin));
  C("actual evidence Git path "+key,actual.binding.commit===e.origin.commit&&actual.binding.path===e.origin.path&&actual.binding.entry.sha===H(e.text).git_blob);
 }
 const accept=(key,sourceKey,tail)=>{
  const r=JSON.parse(A.evidence[key].text),m=r.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency."+tail),s=A.evidence[sourceKey];
  C("saved accepted receipt "+tail,r.checks_failed===0&&r.transcript_valid===true&&m?.status==="STANDALONE_ACCEPTED_MODULE");
  C("accepted whole source tie "+tail,m?.source_bytes===H(s.text).bytes&&m?.source_sha256===H(s.text).sha256);
  C("three saved native stages "+tail,m?.stage_receipts.length===3&&m.stage_receipts.every(x=>x.status==="PASS"));
 };
 accept("fivenine_acceptance","fivenine_source","FiveNineNineIncomingProfile");
 accept("accepted_four","donor_small","TwoElevenThirteenAffineIncomingProfile");
 const global=JSON.parse(A.evidence.global_record.text),intake=JSON.parse(A.evidence.global_intake.text),gt=parse(A.evidence.global_source.text).declarations.find(x=>x.name==="actual196_outer_one_tail");
 C("accepted Global full source tie",global.source_bytes===H(A.evidence.global_source.text).bytes&&global.source_sha256===H(A.evidence.global_source.text).sha256);
 C("accepted Global three stages",global.status==="STANDALONE_ACCEPTED_MODULE"&&global.stage_receipts.length===3&&global.stage_receipts.every(x=>x.status==="PASS"));
 C("Global successful saved intake only",intake.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&intake.checks_failed===0);
 C("actual Global five caller API",eq(parse(A.evidence.global_source.text).argumentsOf(gt.raw),["t","d","W","hc","hzero"]));
 C("Global actual second bound ten",gt.raw.includes("columnSum d W 1 ≤ 10"));
 C("Global needs no positive predecessor clock",!gt.raw.includes("0 < t")&&!gt.raw.includes("4 ≤ W"));
 C("SAME Global public application",pub.body.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n      (k-1) r L hprev hp0")&&pub.body.includes("have hsecond := hglobal.1"));
 const growth=S.declarations.find(x=>x.name==="growing_three_nine_four_impossible"),oldGrowth=parse(A.template.text).declarations.find(x=>x.name==="growing_three_nine_two_impossible");
 C("neighbor template explicitly native pending",A.template.status.includes("NATIVE_PENDING")&&A.adaptations.neighboring_status.includes("NATIVE_PENDING"));
 C("new growth proof body equals disclosed template",growth.body===oldGrowth.body);
 C("new growth third premise is exactly four",growth.raw.includes("nextColumns p L 2 = 4")&&!growth.raw.includes("nextColumns p L 2 = 2"));
 C("growing reflected quotient retained",growth.body.includes("carry p (L-1) = (p 1 + carry p (L-2))/10"));
 C("growing binary reflected case split",growth.body.includes("rcases huCases with hu0 | hu1"));
 C("correlated second six and fifteen retained",growth.body.includes("have hp1 : p 1 = 6")&&growth.body.includes("have hp1 : p 1 = 15"));
 C("delayed third contribution at least five",growth.body.includes("have hdelayed : 5 ≤ (p 1 + carry p (L-2))%10"));
 C("actual emitted third contradiction",growth.body.includes("growing_emission p L 2")&&growth.body.includes("simp only [Nat.reduceSub,h2] at he2"));
 for(const key of ["growing","public"]){
  const d=A.adaptations[key];let t=d.before;
  for(const f of d.frames){const positions=[];let at=0;while((at=t.indexOf(f.before,at))>=0){positions.push(at);at+=f.before.length;}
   C(key+" forward occurrence frame "+d.frames.indexOf(f),eq(positions,f.before_positions)&&positions.length===f.occurrences);
   for(const at of positions.slice().reverse())t=t.slice(0,at)+f.after+t.slice(at+f.before.length);
  }
  C(key+" complete forward frame",t===d.after);
  for(const f of d.frames.slice().reverse())for(const at of f.after_positions.slice().reverse()){C(key+" inverse context "+d.frames.indexOf(f)+"/"+at,t.slice(at,at+f.after.length)===f.after);t=t.slice(0,at)+f.before+t.slice(at+f.after.length);}
  C(key+" complete inverse frame",t===d.before);
  C(key+" complete before after pins",pin(d.before,d.before_pin)&&pin(d.after,d.after_pin));
 }
 const expectedFields=["Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i","[1,9,12]","[0,0,0,1]","[0,1,1,0]"];
 expectedFields.forEach((f,i)=>C("SAME public field "+i,pub.raw.includes(f)));
 C("current only positive clock and width four",pub.raw.includes("(hk : 0 < k)")&&pub.raw.includes("(hW : 4 ≤ W)")&&!pub.raw.includes("2 ≤ k")&&!pub.raw.includes("3 ≤ k"));
 C("no fourth premise",!pub.raw.includes("columnSum d W 3"));
 C("current width four reflection before predecessor",pub.body.indexOf("rw [hi,h1,h2] at hs")<pub.body.indexOf("actual_predecessor k W"));
 C("one canonical predecessor selection",pub.body.split("actual_predecessor k W").length===2);
 C("complete NG mode cover before cells",pub.body.includes("have hng : carry (columnSum r L) L = 0")&&pub.body.includes("growing_three_nine_four_impossible"));
 C("same width from actual nextWidth",pub.body.includes("simpa only [nextWidth,if_pos hng] using hstep"));
 C("head cell exact output three",pub.body.includes("L 0 0 0 3 ha"));
 C("second cell x9 wrap kept",pub.body.includes("ng_0_1_9")&&pub.body.includes("have hp1nine : columnSum r L 1 = 9"));
 C("third cell exact output four yields twelve",pub.body.includes("L 2 0 1 4 ha")&&pub.body.includes("change columnSum r L 2 = 12"));
 C("width five retained no odd-center transplant",pub.raw.includes("5 ≤ W ∧ W ≠ 6")&&!pub.raw.includes("7 ≤ W")&&!pub.body.includes("hnot5")&&!pub.body.includes("columnSum_center"));
 C("width six exact shared carry contradiction",pub.body.includes("have hsame : carry (columnSum r L) 3 = 0")&&pub.body.includes("have hl3n : carry (columnSum r L) 3 = 1")&&pub.body.includes("have hbad : (1 : Nat) = 0 := hl3n.symm.trans hsame")&&pub.body.includes("cases hbad"));
 for(const n of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])C("same width final transport "+n,pub.body.includes("simpa only [hwidth] using "+n));
 const assembled=A.assembly.header+A.assembly.literal_blocks.map(x=>x.text).join("")+A.assembly.new_growing_row_proof+A.assembly.new_public_profile+A.assembly.footer;
 C("complete assembly equals actual source",assembled===Q.source);
 C("actual source pair metadata",Q.metadata.pair.sha===Q.identity.pair&&Q.metadata.pair.parents.length===2);
 C("source pair two exact additions",Q.original_deltas.pair.files.length===2&&Q.original_deltas.pair.files.every(x=>x.status==="added"));
 C("author24 exact document additions",Q.original_deltas.documents.files.length===24&&Q.original_deltas.documents.files.every(x=>x.status==="added"));
 C("old author final sole receipt addition",Q.original_deltas.receipt.files.length===1&&Q.original_deltas.receipt.files[0].status==="added");
 C("current correction document parent",Q.metadata.correction_documents.parents.length===1&&Q.metadata.correction_documents.parents[0].sha===Q.identity.original_final);
 C("current correction final parent",Q.metadata.correction_final.parents.length===1&&Q.metadata.correction_final.parents[0].sha===Q.identity.current_documents);
 const correction=JSON.parse(Q.correction.note.text);
 C("documentary factory correction exact original",correction.old_runner===D["reproduce.mjs"]&&correction.new_runner===Q.correction.runner);
 C("factory correction forward and inverse",correction.old_runner.replace(correction.before,correction.after)===correction.new_runner&&correction.new_runner.replace(correction.after,correction.before)===correction.old_runner);
 C("only two bytes added in runner",H(correction.new_runner).bytes===H(correction.old_runner).bytes+2);
 C("actual current runner identity",pin(Q.correction.runner,Q.correction.runner_pin));
 C("corrected runner reproduces author208",Q.author_runner_reproduction.output.checks_passed===208&&Q.author_runner_reproduction.output.checks_failed===0&&Q.author_runner_reproduction.current.exitCode===0);
 C("original runner error preserved",Q.author_runner_reproduction.original.error==="TypeError: U.utf8encode is not a function");
 C("correction does not edit candidate",Q.correction_deltas.documents.files.length===2&&Q.correction_deltas.documents.files.every(x=>x.path.endsWith("reproduce.mjs")||x.path.endsWith("REPRODUCER_FACTORY_CORRECTION.json"))&&Q.correction_deltas.receipt.files.length===1&&Q.correction_deltas.receipt.files[0].path.endsWith("/PUBLICATION_READBACK.json"));
 C("reviewer pin-order correction disclosed",Q.reviewer_corrections.some(x=>x.candidate_changed===false)&&Q.reviewer_corrections.some(x=>x.schema==="p196-reviewer-origin-projection-correction-v1"&&x.candidate_source_changed===false&&x.candidate_audit_changed===false));
 C("prior donor and template authorship disclosed",Q.independence.current_source_authored_by_reviewer===false&&Q.independence.prior_392_template_authored_by_reviewer===true&&Q.independence.accepted_five_nine_donor_source_authored_by_reviewer===true);
 C("no prohibited actions",Object.values(Q.authority).every(x=>x===0));
 C("source native status remains pending",A.native_status==="NATIVE_PENDING"&&A.api.native_accepted===false);
 const failed=checks.filter(x=>x.status==="FAIL");return{schema:"p196-r126-three-nine-four-independent-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed_checks:failed,module:A.module,endpoint:fqn,raw_public_type:pub.raw,raw_audit_type:B.examples[0].raw,full_public_type:pub.raw.trim(),full_expanded_type:B.examples[0].raw.trim(),argument_order:S.argumentsOf(pub.raw),source_imports:S.imports,audit_imports:B.imports,raw_type_pin:H(pub.raw),trimmed_type_pin:H(pub.raw.trim()),native_acceptance:false,authority:Q.authority};
}
