function reviewSixElevenCurrent(files,carrier,handoff,readback,retained221,parserFactory,H) {
  const p=new Function(parserFactory)(),checks=[];
  function small(v){const s=JSON.stringify(v);return s?.length>700?{whole_value:H.fingerprint(s)}:v;}
  function ck(label,a,b){const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({label,pass,actual:small(a),expected:small(b)});if(!pass)throw Object.assign(Error(label),{checks});}
  function pin(o){return{bytes:o.bytes,sha256:o.sha256,git_blob_sha1:o.git_blob_sha1,mode:o.mode};}
  ck("complete candidate paths",carrier.files.length,35);
  ck("complete carrier manifest paths unique",new Set(carrier.files.map(x=>x.path)).size,35);
  for(const row of carrier.files){ck("whole source member "+row.path,H.fingerprint(row.content),pin(row));const r=readback.bodies.find(x=>x.path===row.path);ck("saved complete readback member "+row.path,pin(r),pin(row));}
  for(const[path,binding]of Object.entries(handoff.source_bindings))ck("operative exact source pin "+path,H.fingerprint(files[path]),binding);
  const core=files["draft/SixElevenFutureSupport.lean"],ca=files["draft/SixElevenFutureSupportAudit.lean"],w=files["draft/OneEightLow111Q4FifteenSixFutureFilter.lean"],wa=files["draft/OneEightLow111Q4FifteenSixFutureFilterAudit.lean"],old=files["reference/OneEightLow111Q4FifteenCurrentSixReturn.lean"],olda=files["reference/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean"];
  const cn="same_six_eleven_future_successor_support",wn="same_low111_one_q_four_fifteen_six_future_filter",on="same_low111_one_q_four_fifteen_current_six_return";
  const cs=p.signature(core,cn,"theorem"),cas=p.signature(ca,"literal_"+cn,"theorem"),ws=p.signature(w,wn,"theorem"),was=p.signature(wa,"literal_"+wn,"theorem"),os=p.signature(old,on,"theorem"),oas=p.signature(olda,"literal_"+on,"theorem");
  ck("generic arity14",cs.groups.flatMap(x=>x.names).length,14);
  ck("generic literal arity14",cas.groups.flatMap(x=>x.names).length,14);
  ck("wrapper original arity26",ws.groups.flatMap(x=>x.names).length,26);
  ck("wrapper full literal arity26",was.groups.flatMap(x=>x.names).length,26);
  ck("core imports accepted Foundation only",core.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]);
  ck("wrapper exact imports",w.match(/^import .+$/gm),["import OneEightLow111Q4FifteenCurrentSixReturn","import SixElevenFutureSupport"]);
  ck("source and audit scope flags",handoff.public_arities,[14,26]);
  ck("current source-only native qualification",handoff.no_native_authority,true);
  ck("parent wrapper remains source-only",handoff.source_only_original26_wrapper_chain,true);
  ck("unchanged old221 source custody",files["reference/OneEightLow111FifteenSixReduction.lean"],retained221["draft/OneEightLow111FifteenSixReduction.lean"]);
  ck("unchanged old221 audit custody",files["reference/OneEightLow111FifteenSixReductionAudit.lean"],retained221["draft/OneEightLow111FifteenSixReductionAudit.lean"]);
  ck("unchanged old26 source custody",old,retained221["draft/OneEightLow111Q4FifteenCurrentSixReturn.lean"]);
  ck("unchanged old26 audit custody",olda,retained221["draft/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean"]);
  ck("genuine parent main authority",H.fingerprint(files["reference/parent_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1,"336ec7602105ecefedd3aa377616c2c50492e562");
  ck("genuine parent descriptor authority",H.fingerprint(files["reference/parent_peer/PEER_COMPLETE.json"]).git_blob_sha1,"64264f06b4676d199d7d05e60b2d488188c71e72");
  ck("genuine parent whole readback authority",H.fingerprint(files["reference/parent_peer/PEER_READBACK.json"]).git_blob_sha1,"191f26ef09204ae0d810448329f99b28717211d0");
  ck("actual221 admission body",H.fingerprint(files["reference/accepted221/ROOT_COMPONENT_ADMISSION.json"]),handoff.parent_native_authority.generic221_core);
  ck("actual205 admission body",H.fingerprint(files["reference/accepted205/ROOT_COMPONENT_ADMISSION.json"]),handoff.parent_native_authority.copied205_helpers);
  const nd=p.define("SixElevenFutureSuccessorPorts",core),fd=p.define("FifteenSixFutureFilter",w);
  ck("generic binder names",cs.groups.map(x=>x.names),cas.groups.map(x=>x.names));
  for(let i=0;i<cs.groups.length;i++)ck("full generic14 input group "+i,p.normalized(cs.groups[i].type),p.normalized(cas.groups[i].type));
  ck("full corrected generic14 literal result",p.normalized(cs.result),p.normalized(cas.result));
  ck("full generic14 literal proof application",cas.body.replace(/\s+/g," ").trim(),"by exact "+[cn,...cs.groups.flatMap(x=>x.names)].join(" "));
  ck("exact original26 source telescope",ws.groups,os.groups);
  ck("exact original26 full literal telescope",was.groups,oas.groups);
  const wr=p.parse(ws.result),o=p.parse(os.result),war=p.parse(was.result),oa=p.parse(oas.result);
  ck("new named result outer conjunction",wr.k+":"+wr.op,"op:∧");
  ck("whole original26 named conclusion retained",p.normalizedNode(wr.left),p.normalizedNode(o));
  ck("new full literal result outer conjunction",war.k+":"+war.op,"op:∧");
  ck("whole original26 literal conclusion retained",p.normalizedNode(war.left),p.normalizedNode(oa));
  ck("current named guarded appendix",wr.right.k+":"+wr.right.op,"op:→");
  ck("old named guard retained",p.normalizedNode(wr.right.left),p.normalizedNode(o.right.left));
  ck("current full literal guarded appendix",war.right.k+":"+war.right.op,"op:→");
  ck("same whole literal q4 guard",p.normalizedNode(war.right.left),p.normalizedNode(oa.right.left));
  ck("exact new source appendix endpoint",p.normalizedNode(wr.right.right),p.normalized("Q4FifteenSixFutureFirstReturn P U W L (i+2)"));
  const news=p.signature(w,"Q4FifteenSixFutureFirstReturn","def"),olds=p.signature(old,"Q4FifteenCurrentSixFirstReturn","def"),np=p.parse(news.body),op=p.parse(olds.body);
  ck("same selected source existential binders",np.names,op.names);
  ck("new source selected parent is grouped whole",np.body.k+":"+np.body.op,"op:∧");
  ck("complete SAME selected source parent",p.normalizedNode({...np,body:np.body.left}),p.normalizedNode(op));
  const nq=war.right.right,oq=oa.right.right;
  ck("new full literal existential",nq.k+":"+nq.q,"quant:∃");
  ck("old full literal existential",oq.k+":"+oq.q,"quant:∃");
  ck("new full literal selected parent is grouped whole",nq.body.k+":"+nq.body.op,"op:∧");
  ck("complete SAME selected literal parent/base0/run retained",p.normalizedNode({...nq,body:nq.body.left}),p.normalizedNode(oq));
  ck("new complete literal selected appendix expansion",p.normalizedNode({...np,body:np.body.right}),p.normalizedNode({...nq,body:nq.body.right}));
  ck("original26 exact full audit application",was.body.replace(/\s+/g," ").trim(),"by exact "+[wn,...ws.groups.flatMap(x=>x.names)].join(" "));
  for(const[role,text,name,extra]of[["core",core,cn,false],["core audit",ca,cn,true],["wrapper",w,wn,false],["wrapper audit",wa,wn,true]])ck(role+" exact query order",text.match(/^#(?:check|print axioms) .+$/gm),extra?["#check "+name,"#print axioms "+name,"#check literal_"+name,"#print axioms literal_"+name]:["#check "+name,"#print axioms "+name]);
  for(const[role,text]of[["core",core],["core audit",ca],["wrapper",w],["wrapper audit",wa]]){
    ck(role+" no sorry/axiom/unsafe/native tactics",/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(text),false);
    ck(role+" strict autoImplicit flag",text.includes("set_option autoImplicit false"),true);
    ck(role+" existing recursion option",text.includes("set_option maxRecDepth 2048"),true);
  }
  const correction=JSON.parse(files["history/CARRY_ALTERNATIVE_CORRECTION.json"]);let recovered=core;
  for(const op of [...correction.operations].reverse()){ck("exact carry-correction inverse selector "+op.label,recovered.split(op.after).length,2);recovered=recovered.replace(op.after,op.before);}
  ck("whole rejected scalar preimage preserved",recovered,files["history/PRE_CARRY_CORRECTION_SixElevenFutureSupport.lean"]);
  ck("rejected optional overclaim preimage pin",H.fingerprint(recovered),correction.source_before);
  ck("current corrected optional source pin",H.fingerprint(core),correction.source_after);
  ck("wrapper source unchanged by scalar correction",H.fingerprint(w),correction.wrapper_source_unchanged);
  ck("complete current generic audit correction pin",H.fingerprint(ca),correction.audit_after);
  ck("complete current wrapper audit correction pin",H.fingerprint(wa),correction.wrapper_audit_after);
  ck("given helper counterexample b9",[((9+1)%10+(9+0)%10),9%10+(9+1)%10],[9,9]);
  ck("given helper counterexample b14",[((14+1)%10+(14+0)%10),9%10+(9+1)%10],[9,9]);
  ck("no fixed generic incoming C premise",cs.groups.some(g=>/carry .* C .*=\s*0/.test(g.type)&&g.names.some(n=>/Low|Bit/.test(n))),false);
  ck("same selected original witness proof",w.includes("obtain ⟨finish,base,data⟩ := previous.2 qFour\n  refine ⟨finish,base,data,?_⟩"),true);
  ck("retained real C alternative in corrected ports",nd.body.includes("C j=9 ∧ carry C ((L+1)-(j+1))=1"),true);
  ck("current Q14 derived from actual U15 guard",w.includes("have qFourteen : Q n=14 := by\n    rcases branches with ⟨fourteen,_⟩ | ⟨_fifteen,lower,_⟩"),true);
  ck("B11 is derived internally",w.includes("have bEleven : B m=11 := by"),true);
  ck("exact generic14 SAME-m application",w.includes("same_six_eleven_future_successor_support Q L m hQ hB\n    (by omega) hcQ hcB hcC hsmall qSix ql bEleven bl"),true);
  ck("original guard index restored",w.includes("simpa only [indexM] using filtered"),true);
  ck("no Root225 dependency",/^import .*225|^import .*TripleNine.*Finite/m.test(core+"\n"+w),false);
  for(const name of["row_bit","row_high","row_low","row_ng","row_grow"])ck("accepted205 exact copied helper "+name,p.block(core,name,"theorem"),p.block(files["reference/NineSevenNineFutureExclusion.lean"],name,"theorem"));
  return {schema:"p196-six-eleven-independent-current-source-checks-v1",status:"ALL_CURRENT_COMPARISONS_PASS_SOURCE_ONLY",checks,count:checks.length,parser_provenance:"Reviewer-owned bounded Lean contract parser; candidate author tools and197-check suite never executed.",full_contracts:{generic14:true,wrapper26_parent_and_selected_appendix:true},native:0,old_suites:0,author_suites:0};
}
