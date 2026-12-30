function checkSixStepAuthor(I){
 const observations=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail=null)=>observations.push({name,pass:!!pass,detail});
 const R=(0,eval)(I.reader+"\nmakeTypeReader()");
 const E=(0,eval)(I.listAdapter+"\nexpandListLiterals");
 const H=(0,eval)(I.hash+"\n({fingerprint})");
 const defs={Canonical:R.defFrom(I.foundation,"Canonical")};
 const norm=a=>R.normalizer(defs)(a);
 const source=E(R.strip(I.source)),audit=E(R.strip(I.audit));
 const declared=I.names.map(n=>R.declaration(source,n));
 for(let j=0;j<I.names.length;j++){
  const a=declared[j],b=R.declaration(audit,a.name+"_literal"),arity=j===0?6:10;
  check("public complete arity "+a.name,a.groups.length===arity&&b.groups.length===arity);
  for(let i=0;i<arity;i++)check("literal full input "+a.name+" / "+a.groups[i].name,a.groups[i].name===b.groups[i].name&&same(norm(a.groups[i].ast),norm(b.groups[i].ast)));
  check("full result "+a.name,same(norm(a.resultAst),norm(b.resultAst)));
  check("literal direct application "+a.name,b.body==="by\n  exact P196.Direct196Nongrowth.FiveNineEightSixStepHeadRestriction."+a.name+"\n    "+a.groups.map(g=>g.name).join(" "));
 }
 const parent=R.declaration(E(R.strip(I.parent)),"actual_five_nine_eight_same_four_step_flat_restriction"),wrapper=declared[1];
 for(let i=0;i<10;i++)check("original598 parent caller "+parent.groups[i].name,parent.groups[i].name===wrapper.groups[i].name&&same(parent.groups[i].ast,wrapper.groups[i].ast));
 const target=R.parse(E("wordPrefix (columnSum h (L-1)) 4=[2,16,18,4]"));
 let contractions=0;
 function contract(a){
  if(Array.isArray(a)&&a[0]==="op"&&a[1]==="∧"&&same(a[2],target)){contractions++;return target;}
  return Array.isArray(a)?a.map(x=>Array.isArray(x)?contract(x):x):a;
 }
 const contracted=contract(wrapper.resultAst);
 check("entire previous result preserved by one same-h strengthening",contractions===1&&same(contracted,parent.resultAst));
 const raw=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("missing "+n);const t=s.slice(m.index),e=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(t.slice(m[0].length));return t.slice(0,e?m[0].length+e.index:t.length).trim();};
 check("zero-credit exact image helper",raw(I.source,"image_prefix")===raw(I.parent,"image_prefix"));
 check("zero-credit exact canonical-columns helper",raw(I.source,"same_canonical_columns")===raw(I.source292,"same_canonical_columns"));
 check("exact three imports",same([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Actual196FiveNineEightFourteenEightObstructionCore","P196.Direct196Nongrowth.Earlier100Prefix1072","P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo"]));
 check("explicit required NoOverflow namespace",I.source.includes("open SevenColumn (NoOverflow prefixPredecessors noOverflowPred)"));
 check("qualified admissibility and ZeroReturn API calls",I.source.includes("NormalizationBridge.canonical_admissible")&&!/\b(?<!\.)canonical_admissible\b/.test(R.strip(I.source))&&I.source.includes("Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive"));
 check("reserved prefix name not used as binder",!/\b(?:have|let|intro|theorem)\s+prefix\b|\(prefix\s*:/.test(R.strip(I.source)));
 check("no proof admissions or external decision shortcut",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(I.source)));
 check("core-supported contradiction proof",!/\bby_contra\b|\bNat\.strong_induction_on\b/.test(R.strip(I.source)));
 const queries=s=>[...R.strip(s).matchAll(/^#(?:check|print axioms) .+$/gm)].map(x=>x[0]);
 check("exact source 4 query inventory",same(queries(I.source),I.names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 check("exact full audit 4 query inventory",same(queries(I.audit),I.names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 check("strict native envelope options unchanged",["autoImplicit false","Elab.async false","maxRecDepth 16000","maxHeartbeats 4000000"].every(x=>I.source.includes("set_option "+x)&&I.audit.includes("set_option "+x))&&!/set_option\s+linter\./.test(I.source));
 const generic=raw(I.source,"actual_two_sixteen_eighteen_four_history"),attached=raw(I.source,"actual_five_nine_eight_same_six_step_head_restriction");
 const proof=raw(I.source,"actual_ten_seven_eleven_zero_impossible");
 const structures=[
 ["four early states are explicit actual integer models",I.source.includes("[[6,9,1],[7,8,8],[5,7,6,1],[6,3,4,7]]")],
 ["bounded digit certificate uses Fin widths",I.source.includes("∀ s : Fin 4, ∀ i : Fin (earlyWidth s.val)")],
 ["early value and head certificates retained",I.source.includes("value (earlyDigits s.val) (earlyWidth s.val)=orbit 196 s.val")&&I.source.includes("columnSum (earlyDigits s.val) (earlyWidth s.val) 0≠10")],
 ["canonical uniqueness derives actual age4",I.source.includes("same_canonical_columns (orbit 196 t) d (earlyDigits t)")&&I.source.includes("private theorem actual_head_ten_time_four")],
 ["first actual predecessor is exact t-1",generic.includes("ZeroGapASecondActual.previous_columns t L d positive canonical")],
 ["complete first prefix forced by actual relation",generic.includes("prefixPredecessors [2,16,18,4]=[[1,8,9,2]]")],
 ["first nongrowth derived from actual outer carry",generic.includes("have outerRow : carry q K=(q 0+carry q (K-1))/10")&&generic.includes("have flatP : carry q K=0")],
 ["first width restored exactly",generic.includes("have sameWidth : K=L")],
 ["second actual predecessor is exact earlier time",generic.includes("ZeroGapASecondActual.previous_columns (t-1) L p positiveP canP")],
 ["second growth forced by actual head1",generic.includes("no_overflow_outer_ge_two a K admissibleR zero")&&generic.includes("have outputOne : nextColumns a K 0=1")],
 ["second width L-1 is derived",generic.includes("have grownWidth : K=L-1")],
 ["all six necessary raw prefixes initially retained",generic.includes("[[10,7,2,0],[10,7,11,0],[10,7,11,9],\n       [10,16,2,0],[10,16,11,0],[10,16,11,9]]")],
 ["time6 follows actual head10 age4",generic.includes("actual_head_ten_time_four (t-2) (L-1) r canR ten")&&generic.includes("have timeSix : 6≤t")],
 ["accepted1072 exact earlier-time application",generic.includes("Earlier100Prefix1072.actual196_after_four_no_prefix_ten_seven_two\n      (t-2) (L-1) r earlierTime canR")],
 ["accepted10162 exact earlier-time application",generic.includes("Earlier100PrefixTenSixteenTwo.actual196_after_four_no_prefix_ten_sixteen_two\n      (t-2) (L-1) r earlierTime canR")],
 ["new107110 exclusion uses same actual predecessor",proof.includes("prefixPredecessors [10,7,11,0]=[[5,3,15,9]]")&&proof.includes("ZeroGapASecondActual.previous_columns t L d")],
 ["accepted5311 consumes derived time>=3",proof.includes("Earlier100Prefix5311.actual196_after_three_no_prefix_five_three_eleven_or_fifteen\n    (t-1) K e (by omega) canE")],
 ["three precise surviving prefixes remain",generic.includes("exact Or.inl row")&&generic.includes("exact Or.inr (Or.inl row)")&&generic.includes("exact Or.inr (Or.inr row)")],
 ["parent called exactly once",attached.split("actual_five_nine_eight_same_four_step_flat_restriction").length===2],
 ["same e/f and all old fields retained",attached.includes("timeBound,bitSum,e,f,canE,flatE,mapE,relation,\n    canF,growF,mapF,options,headF,refined,?_")],
 ["same selected g/h preserved",attached.includes("obtain ⟨timeFour,g,h,canG,flatG,mapG,gCases,canH,flatH,mapH,headH⟩")&&attached.includes("timeFour,g,h,canG,flatG,mapG,gCases,canH,flatH,mapH,headH,\n    timeTen,p,r")],
 ["original f3=2 remains a conclusion guard",attached.includes("intro qTwo")&&attached.includes("fourStep qTwo")],
 ["actual fifth11/16 guard retained in full result",attached.includes("[5,13,17,10,11]")&&attached.includes("[5,13,17,10,16]")],
 ["new t-5 and t-6 times normalized explicitly",attached.includes("(t-4)-1=t-5")&&attached.includes("(t-4)-2=t-6")],
 ["second width L-2 and all full maps retained",attached.includes("(L-1)-1=L-2")&&attached.includes("timeTen,p,r,canP',flatP,mapP,headP,canR',growR',mapR',headR'")],
 ["time10 is derived, not a caller input",attached.includes("have timeTen : 10≤t")&&!wrapper.groups.some(g=>/10\s*≤\s*t/.test(g.type))]
 ];
 for(const [name,pass]of structures)check(name,pass);
 const receipts=I.provider_receipts;
 for(const [n,p]of Object.entries(I.providers)){
  check("whole source provider "+n,same(H.fingerprint(p.body),p.pin));
  check("accepted source SHA join "+n,receipts[n].source_sha256===p.pin.sha256);
  check("actual source/replay/audit gates retained "+n,receipts[n].gates.every(x=>x.returncode===0)&&receipts[n].gates.length===3);
 }
 check("actual607 source path agrees with accepted manifest",I.manifest607.files.some(x=>x.git_sha===I.providers.ten162.pin.git_blob_sha1&&x.sha256===I.providers.ten162.pin.sha256));
 check("Prefix original definition is exact",R.defFrom(I.prefixSource,"Prefix").raw.body==="3 ≤ L ∧ q 0 = a ∧ q 1 = b ∧ q 2 = c");
 check("source and audit exact current pins",same(H.fingerprint(I.source),I.sourcePin)&&same(H.fingerprint(I.audit),I.auditPin));
 check("current parent exact whole source",H.fingerprint(I.parent).git_blob_sha1==="41821b95c569f4b8b3faf979ba3599fe6e488e48");
 check("current parent genuine115/18 peer bound",I.parentPeer.current_source?.git_blob_sha1==="41821b95c569f4b8b3faf979ba3599fe6e488e48"||JSON.stringify(I.parentPeer).includes("41821b95c569f4b8b3faf979ba3599fe6e488e48"));
 check("retained DATA tables are not reexecuted by checker",!/\binv\s*\(/.test(checkSixStepAuthor.toString()));
 return {schema:"p196-six-step-head-restriction-current-author-comparisons-v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",count:observations.length,observations,original_orbit_screen:0,old_suite:0,native:0,provider:0};
}
