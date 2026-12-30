function reviewIncomingPreimage(input,H){
 const checks=[],proofRecords=[];
 const check=(id,ok,details=null)=>{checks.push({id,pass:!!ok,...(details===null?{}:{details})});if(!ok)throw Error(id);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function declarations(text){
  const starts=[...text.matchAll(/^(?:(?:private|noncomputable)\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];
  return starts.map((m,i)=>{
   let tail=text.slice(m.index,i+1<starts.length?starts[i+1].index:text.length);
   const stop=tail.search(/\n(?:\/--|\/-|#print axioms|end\b)/);if(stop>=0)tail=tail.slice(0,stop);
   const full=tail.trim(),p=full.indexOf(":=");
   return {name:m[1],full,type:p<0?full:full.slice(0,p).trimEnd(),body:p<0?null:full.slice(p+2).trim(),full_pin:H.pin(full),type_pin:H.pin(p<0?full:full.slice(0,p).trimEnd()),body_pin:p<0?null:H.pin(full.slice(p+2).trim())};
  });
 }
 for(const [label,rec] of Object.entries(input.sources)){
  check("source-pin:"+label,samePin(H.pin(rec.text),rec.pin));
 }
 const finite=input.sources.finite.text,actual=input.sources.actual.text;
 const finiteDecl=declarations(finite),actualDecl=declarations(actual);
 check("finite-two-complete-declarations",equal(finiteDecl.map(r=>r.name),["preimage_closed","preimage_unique"]));
 check("actual-one-complete-declaration",equal(actualDecl.map(r=>r.name),["caps_phase21_ten_one_six_nine_preimage"]));
 check("finite-std-only",equal([...finite.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["Std"]));
 check("actual-direct-imports",equal([...actual.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.W20ScalarT240.Terminal21IncomingTwoColumnActual","P196.W20ScalarT240.Terminal21TenOneSixNinePreimageFinite"]));
 check("actual-open-physical-namespace",actual.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport\n"));
 for(const [label,s] of [["finite",finite],["actual",actual]]){
  check(label+"-autoImplicit-false",s.includes("set_option autoImplicit false"));
  check(label+"-async-false",s.includes("set_option Elab.async false"));
  check(label+"-no-proof-bypass",!/\b(?:sorry|admit|unsafe|native_decide|axiom)\s/.test(s.replace(/^#print axioms .+$/gm,"")));
 }
 const finiteType="theorem preimage_closed :\n    ∀ a d : Fin 19, ∀ c : Fin 2,\n      ((a.val+(d.val+c.val)/10)/10=1 ∧\n       (a.val+1)%10+(a.val+(d.val+c.val)/10)%10=6 ∧\n       (d.val+(a.val+1)/10)%10+(d.val+c.val)%10=9) →\n      a.val=12 ∧ d.val=14 ∧ c.val=0";
 check("finite-exact-bounded-claim",finiteDecl[0].type===finiteType);
 check("finite-direct-kernel-proof-source",finiteDecl[0].body==="by\n  decide +kernel");
 check("nat-wrapper-exact-claim",finiteDecl[1].type==="theorem preimage_unique\n    (a d c : Nat) (ha : a<19) (hd : d<19) (hc : c<2)\n    (hK : (a+(d+c)/10)/10=1)\n    (hx : (a+1)%10+(a+(d+c)/10)%10=6)\n    (hy : (d+(a+1)/10)%10+(d+c)%10=9) :\n    a=12 ∧ d=14 ∧ c=0");
 check("nat-wrapper-exact-composition",finiteDecl[1].body==="by\n  exact preimage_closed ⟨a,ha⟩ ⟨d,hd⟩ ⟨c,hc⟩ ⟨hK,hx,hy⟩");
 const expectedActual="theorem caps_phase21_ten_one_six_nine_preimage\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)\n    (h21 : (rows.getD (b+21) []).take 10=[9,5,13,6,8,7,9,13,12,10])\n    (hK : highCarry (b+21) (rows.getD (b+21) []) 10=1)\n    (hx : (rows.getD (b+22) []).getD 10 0=6)\n    (hy : (rows.getD (b+22) []).getD 11 0=9) :\n    (rows.getD (b+21) []).take 12=[9,5,13,6,8,7,9,13,12,10,12,14] ∧\n    highCarry (b+21) (rows.getD (b+21) []) 12=0 ∧\n    lowCarry (b+21) (rows.getD (b+21) []) 12=1";
 check("actual-entire-public-contract",actualDecl[0].type===expectedActual);
 check("actual-no-later-guard",!/\b(?:h27|h36|h45|survivor|phase53)\b/.test(actual));
 check("same-Q-R",actual.includes("let Q := rows.getD (b+21) []\n  let R := rows.getD (b+22) []"));
 check("same-source-coefficients-carry",actual.includes("let a := Q.getD 10 0\n  let d := Q.getD 11 0\n  let c := highCarry (b+21) Q 12"));
 check("same-actual-target-coordinates",actual.includes("let K := highCarry (b+21) Q 10\n  let x := R.getD 10 0\n  let y := R.getD 11 0"));
 check("full-bridge-call",actual.includes("Terminal21IncomingTwelfth.caps_phase21_incoming_twelfth\n    width rows hc b hb hw12 10 h21"));
 check("full-two-output-call",actual.includes("Terminal21IncomingTwoColumnActual.incoming_twelfth_output_formula 10 a d c"));
 check("both-formula-orientations",actual.includes("exact formula.1.symm.trans outx")&&actual.includes("exact formula.2.symm.trans outy"));
 check("bounded-nat-wrapper-call",actual.includes("a d c (by omega) (by omega) (by omega)\n    (carry10.symm.trans hK) (first.trans hx) (second.trans hy)"));
 check("prefix-preserving-substitution",actual.includes("simpa only [ha12,hd14] using prefix12"));
 check("actual-low-port-from-definition",actual.includes("change (norm (Q.take 12) (leftLow (b+21) (cut (b+21)))).2=1\n    rw [fixed]\n    rcases hb with rfl | rfl | rfl <;> decide"));
 check("return-exact-three-conjuncts",actual.includes("exact ⟨fixed,hc0,low⟩"));
 const sourceByPin=Object.fromEntries(Object.values(input.sources).map(r=>[r.pin.git_blob,r]));
 check("complete-api-count",input.api.records.length===11);
 const fullAPIs=[];
 for(const r of input.api.records){
  const src=sourceByPin[r.source.git_blob];check("api-source:"+r.name,!!src&&samePin(src.pin,r.source));
  check("api-complete-body-present:"+r.name,src.text.includes(r.full));
  check("api-full-pin:"+r.name,samePin(H.pin(r.full),r.full_pin));
  check("api-type-pin:"+r.name,samePin(H.pin(r.type),r.type_pin));
  check("api-body-pin:"+r.name,samePin(H.pin(r.body),r.body_pin));
  const start=new RegExp("^(?:private )?"+r.kind+" "+r.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b","m");
  check("api-declaration-start:"+r.name,start.test(r.full));
  const n=src.text.split(r.full).length-1;check("api-unique-complete-occurrence:"+r.name,n===1);
  check("api-type-leading-full:"+r.name,r.full.startsWith(r.type));
  fullAPIs.push(r);
 }
 const identity=input.identity.records;check("identity-one-record",identity.length===1);
 for(const r of identity){
  const got=actualDecl.find(d=>d.name===r.name);check("identity-entire-full:"+r.name,got?.full===r.full);
  check("identity-entire-type:"+r.name,got?.type===r.type);check("identity-entire-body:"+r.name,got?.body===r.body);
  for(const kind of ["full","type","body"])check("identity-pin:"+kind,samePin(H.pin(r[kind]),r[kind+"_pin"]));
 }
 check("finite-exact-prints",equal([...finite.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["preimage_closed","preimage_unique"]));
 check("actual-exact-print",equal([...actual.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["caps_phase21_ten_one_six_nine_preimage"]));
 for(const r of input.packetFiles){
  const got=input.packetSources[r.git_blob];check("packet-full-pin:"+r.path,!!got&&samePin(got.pin,r)&&samePin(H.pin(got.text),r));
 }
 check("packet-file-count",input.packetFiles.length===12);
 check("not-invoked-status",input.status.status==="NOT_INVOKED"&&input.status.subject_invocations===0&&input.status.object===null&&input.status.native_acceptance===false);
 check("handoff-source",samePin(input.handoff.source,input.sources.actual.pin));
 check("handoff-index",samePin(input.handoff.index,input.indexPin));
 check("handoff-actual-bridge",samePin(input.handoff.dependencies.actual_relation,input.sources.bridge.pin));
 check("handoff-formula",samePin(input.handoff.dependencies.formula,input.sources.formula.pin));
 check("handoff-finite",samePin(input.handoff.dependencies.finite,input.sources.finite.pin));
 return {schema:"p196-semantic-ten-one-six-nine-preimage-full-review-v1",status:"SOURCE_MATH_API_REVIEW_PASS_NOT_INVOKED",counts:{checks:checks.length,subject_declarations:3,public_theorems:3,axiom_prints:3,complete_called_APIs:11,packet_files:12,closed_finite_domain_cases:722},checks,subject_declarations:[...finiteDecl.map(r=>({module:"Terminal21TenOneSixNinePreimageFinite",...r})),...actualDecl.map(r=>({module:"Terminal21TenOneSixNinePreimageActual",...r}))],complete_called_APIs:fullAPIs,source_pins:Object.fromEntries(Object.entries(input.sources).map(([k,v])=>[k,v.pin])),packet_files:input.packetFiles,qualification:{subject_execution:"NOT_INVOKED",model_or_formula_reexecution:false,finite_decision_evaluated:false,cap_existence_claim:false,review_scope:"Complete source, public statements, SAME-row composition and exact retained API/packet identities; not kernel acceptance."}};
}
