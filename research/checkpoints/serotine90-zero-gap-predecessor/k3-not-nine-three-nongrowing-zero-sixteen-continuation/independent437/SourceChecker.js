function verifyZeroSixteenPeer437(I,U) {
 const checks=[]; const add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const norm=x=>x.replace(/\s+/g,"");
 const id=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const sameRecord=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const unparen=s=>{s=s.trim();for(;;){if(s[0]!=="(")return s;let d=0,close=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){close=i;break;}}if(close!==s.length-1)return s;s=s.slice(1,-1).trim();}};
 const firstAnd=s=>{s=unparen(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("Missing top-level conjunction");};
 try {
  add("input schema",I.schema==="p196-zero-sixteen-selected-source-peer437-input-v1");
  for(const[k,w]of Object.entries(I.evidence))add("whole evidence "+k,sameRecord(id(w),w.record),w.record.computed_git_blob);
  const A=JSON.parse(I.evidence.author_input.body),M=JSON.parse(A.pool[A.roles.map].body),V=JSON.parse(A.pool[A.roles.inverse].body),Man=JSON.parse(I.evidence.manual.body),L=JSON.parse(I.evidence.late_closure.body);
  add("exact author input pin",I.evidence.author_input.record.computed_git_blob==="9e6067e4fe1b8b8d84905cc27c67156b10ff0fd8");
  add("34 complete author bodies",Object.keys(A.pool).length===34&&A.complete_body_count===34);
  for(const[pin,w]of Object.entries(A.pool))add("whole pooled body "+pin,id(w).computed_git_blob===pin&&sameRecord(id(w),w.record));
  add("all author roles resolve",Object.values(A.roles).every(pin=>A.pool[pin]!==undefined));
  const S=A.pool[A.roles.source].body,B=A.pool[A.roles.audit].body,parent=A.pool[A.roles.parent_source].body;
  add("selected source literal",A.roles.source==="8cae47cd26591a8718f941764d3bbefc48911176"&&sameRecord(I.selected.source,A.pool[A.roles.source].record));
  add("selected audit literal",A.roles.audit==="1e9bf63f6d0fcc733a08805fe007d6ede378a446"&&sameRecord(I.selected.audit,A.pool[A.roles.audit].record));
  const P=Function(I.evidence.source_parser.body+";return parseDH16Declaration;")(),AP=Function(I.evidence.audit_parser.body+";return parseZeroSixteenAudits437;")();
  const name="global_not_nine_three_nongrowing_zero_sixteen_continuation",D=P(S,name),PD=P(parent,"global_not_nine_three_nongrowing_zero_eleven_fourth_profile"),audits=AP(B),conj=firstAnd(D.result);
  add("literal original8 header",D.header===PD.header&&D.header===M.original_header&&D.args.length===8);
  add("whole parent result retained",norm(unparen(conj[0]))===norm(unparen(PD.result)));
  add("map whole parent matches selected",norm(unparen(M.whole_parent_type))===norm(unparen(PD.result)));
  add("one original parent application",norm(D.proof).split(norm(M.original_parent_call)).length-1===1&&D.proof.includes("refine ⟨hParent,?_⟩"));
  add("three complete direct-term audits",audits.length===3&&audits.map(x=>x.args.length).join(",")==="8,16,17");
  const fullHeader=M.original_header+"\n"+M.returned_binders;
  const partialHeader=fullHeader.replace(/\s*\(hGSixteen : columnSum g W 2=16\)\s*$/,"");
  const headers=[D.header,partialHeader,fullHeader];
  const results=[D.result,"columnSum g W 2=16 →\n"+M.new_result,M.new_result];
  const call=name+" t ell W d e g hCommon hK3";
  const proofs=[call,"("+call+").2 p L hHistory hEleven hcU hcT hcR hZero","("+call+").2 p L hHistory hEleven hcU hcT hcR hZero hGSixteen"];
  audits.forEach((a,i)=>{add("audit"+i+" full header",norm(a.header)===norm(headers[i]));add("audit"+i+" complete result",norm(a.result)===norm(results[i]));add("audit"+i+" exact application",norm(a.proof)===norm(proofs[i]));});
  add("complete axiom query retained unrun",B.includes("#print axioms "+name));
  add("new payload literal in public result",norm(conj[1]).endsWith(norm(M.new_result)));
  add("no new caller guard or room",D.args.join(",")==="t,ell,W,d,e,g,hCommon,hK3"&&norm(D.proof).includes(norm("intro "+M.same_returned_operands)));
  add("U2 eleven internally derived",D.proof.includes("rcases hBase.2 with hTen | hEleven2")&&D.proof.includes("sixteen_ten_set_conflict")&&D.proof.includes("(hSets.1 hTen) hGSixteen"));
  add("SAME width orientation",D.proof.includes("have hWL : W=L := hWidth.symm.trans hWidthZero")&&D.proof.includes("have hEll : L+1=ell :="));
  add("actual canonical clock",D.proof.includes("DecimalWidthGrowth.numeric196_width_bounds (t-7)")&&D.proof.includes("fourth_predecessor_clock t ht")&&D.proof.includes("DecimalPrefixObstruction.canonical_columns_agree"));
  add("finite actual map and growing width",D.proof.includes("have hActualMap : ∀ i, i<L → nextColumns A N i=u i")&&D.proof.includes("have hWidthA : N+1=L")&&D.proof.includes("nextWidth,hAGrow,Nat.one_ne_zero,if_false"));
  add("interior through five supplied",["hIN3","hIN4","hIN5"].every(n=>D.proof.includes("have "+n))&&D.proof.includes("have hN6 : 6≤N"));
  add("actual E guard transport",D.proof.includes("hProfile.three (by rfl) i hi")&&D.proof.includes("simpa only [backCarry,sixteen_back_index] using h"));
  add("actual E guards two three four",["hGuardAt 2 hEI2","hGuardAt 3 hEI3","hGuardAt 4 hEI4"].every(x=>D.proof.includes(x)));
  add("17 complete literal copies",M.literal_copies.length===17);
  for(const c of M.literal_copies)add("literal declaration "+c.name,P(S,c.name).declaration===P(A.pool[c.donor].body,c.name).declaration&&P(S,c.name).declaration===c.body.trim());
  add("literal incoming outer span",S.includes(M.additional_literal_span.body)&&A.pool[M.additional_literal_span.donor].body.includes(M.additional_literal_span.body));
  const names=[...S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),copyNames=new Set(M.literal_copies.map(x=>x.name));
  const fresh=names.filter(x=>!copyNames.has(x));
  add("47 fresh declarations manually covered",fresh.length===47&&Man.declarations.length===47&&fresh.every(n=>Man.declarations.some(x=>x.name===n)));
  for(const m of Man.declarations)add("manual exact declaration "+m.name,P(S,m.name).declaration===m.complete_declaration&&m.assessment.trim().length>0);
  add("manual substantive topics present",Man.topics.length===17&&Man.topics.every(t=>t.topic&&t.assessment));
  const offsets=[
   "a N 1 1 6 1 ha","a N 2 6 5 (backCarry a N 1) ha",
   "A N 3 5 7 (backCarry A N 2) hA",
   "A N 3 5 8 (backCarry A N 2) hA",
   "A N 3 5 6 (backCarry A N 2) hA",
   "A N 4 6 8 (backCarry A N 3) hA"];
  offsets.forEach((o,i)=>add("exact positive offset call "+i,norm(S).includes(norm("physical_matched_growing_offset "+o))));
  const off=P(A.pool[A.roles.IncomingOffsetExistingFull14].body,"physical_matched_growing_offset");
  add("offset full14 inlet retained",off.args.length===14&&off.header.includes("(hOffset : 1≤c ∧ c≤8)")&&off.header.includes("(hRoom : 0<i ∧ i<L)"));
  add("offset scoped admission held",A.roles.IncomingOffsetExistingAdmission==="388e436397c3bc1986c3d479c1d6fbd05248e394");
  const payload=norm(M.new_result);
  const fields=[
   "columnSum a N 2=5+9*backCarry (columnSum a N) N 2","carry (columnSum a N) 3=backCarry (columnSum a N) N 2",
   "columnSum a N 3=6+9*backCarry (columnSum a N) N 3","carry (columnSum a N) 4=backCarry (columnSum a N) N 3",
   "columnSum a N 4=8+9*backCarry (columnSum a N) N 4","carry (columnSum a N) 5=backCarry (columnSum a N) N 4",
   "u 2=11 ∧ T u L 2=3 ∧ R u L 2=7",
   "u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9",
   "u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9",
   "E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0",
   "backCarry E ell 3=0","carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1",
   "E 3=6 ∧ E 4=9","E 3=7 ∧ E 4=0","backCarry E ell 4=0 ∧ backCarry E ell 5≤1"];
  fields.forEach((x,i)=>add("retained profile field "+i,payload.includes(norm(x))));
  for(const k of [3,4,5])add("low100 at "+k,payload.includes(norm("carry u "+k+"=1 ∧ carry (T u L) "+k+"=0 ∧ carry (R u L) "+k+"=0")));
  for(const[k,b]of [[3,[1,0,1]],[4,[1,1,1]],[5,[0,1,1]]])add("reflected tuple at "+k,payload.includes(norm("backCarry u L "+k+"="+b[0]+" ∧ backCarry (T u L) L "+k+"="+b[1]+" ∧ backCarry (R u L) L "+k+"="+b[2])));
  add("all conclusion constructors retained",D.proof.includes("hA2,hAL3,hMatchSix.1,hMatchSix.2")&&D.proof.includes("hMatchEight.1,hMatchEight.2,hUEleven")&&D.proof.includes("hGL3,hGL4,hGL5,hEPhases"));
  add("three preliminary rows retained before elimination",D.proof.includes("rcases hRows3 with hZeroRow | hNineRow | hThirteenRow"));
  add("two physical incoming eliminations explicit",D.proof.includes("sixteen_bounds_conflict")&&D.proof.includes("sixteen_e_conflict"));
  add("U4 sixteen elimination uses coefficient bound",D.proof.includes("(hA.2.2.1 4 hIN4)")&&D.proof.includes("sixteen_incoming_sixteen")&&D.proof.includes("sixteen_next_conflict"));
  add("public scalar omega zero",!/\bomega\b/.test(D.proof));
  add("no least-index dependency added",!/\bNat\.find\b/.test(S));
  add("creation inverse declared counts",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3);
  for(const[pin,w]of Object.entries(V.pool))add("inverse complete body "+pin,sameRecord(id(w),w.record)&&w.record.computed_git_blob===pin);
  for(const p of V.pairs){
   const before=V.pool[p.before.computed_git_blob],after=V.pool[p.after.computed_git_blob],f=p.stages,r=p.reverse;
   add("creation forward "+p.role,sameRecord(before.record,p.before)&&sameRecord(after.record,p.after)&&before.body===""&&f.length===1&&f[0].at_utf8===0&&f[0].delete===""&&f[0].insert===after.body);
   add("creation reverse "+p.role,r.length===1&&r[0].at_utf8===0&&r[0].delete===after.body&&r[0].insert===""&&after.body.slice(r[0].delete.length)==="");
   add("creation selected join "+p.role,p.after.computed_git_blob===A.roles[p.role]);
  }
  add("late parent peer whole body",sameRecord(id(L.parent_peer),L.parent_peer.record)&&L.parent_peer.record.computed_git_blob==="8d8fd7f54f1722a94d3ff81fd05a5560616dfc36");
  add("late parent index whole body",sameRecord(id(L.parent_peer_index),L.parent_peer_index.record)&&L.parent_peer_index.record.computed_git_blob==="0a1a47c2cfea0fde6fb79501eae343c5990a17a9");
  const AR=JSON.parse(I.evidence.author_review.body),AC=JSON.parse(I.evidence.author_checks.body),H=JSON.parse(A.pool[A.roles.history].body);
  add("closed author49 record reused",AR.source_comparison.counts.total===49&&AR.source_comparison.counts.passed===49&&AR.source_comparison.counts.failed===0&&AR.source_comparison.entries===1&&AR.source_comparison.whole_replays===0);
  add("complete author result matches report",sameRecord(I.evidence.author_checks.record,AR.source_comparison.result));
  add("author input is same frozen input",sameRecord(I.evidence.author_input.record,AR.source_comparison.input));
  add("original preparation retained",H.events.every(e=>e.outcome==="ABORTED_BEFORE_DISPATCH")&&H.source_comparisons_before_intent===0&&L.qualification.includes("pending-parent"));
  add("source-only operation boundary",Object.values(I.operations).every(x=>x===0)&&I.reported_boundary.native==="UNRUN");
  return {schema:"p196-zero-sixteen-independent437-checks-v1",status:checks.every(c=>c.ok)?"PASS_SOURCE_ONLY_NATIVE_UNRUN":"FAIL_SOURCE_ONLY",selected:I.selected,total:checks.length,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,limitations:"Byte/interface observations plus separately recorded manual source review; no Lean elaboration or native acceptance.",operations:{new_source_comparison_entries:1,author_replays:0,ancestor_replays:0,native:0,finite_search:0}};
 } catch(error) {
  return {schema:"p196-zero-sixteen-independent437-checks-v1",status:"ERROR_SOURCE_ONLY",selected:I.selected,total_returned:checks.length,passed_returned:checks.filter(c=>c.ok).length,failed_returned:checks.filter(c=>!c.ok).length,error:String(error),checks,qualification:"No unseen tail observation receives credit; this whole checker must not be rerun."};
 }
}
