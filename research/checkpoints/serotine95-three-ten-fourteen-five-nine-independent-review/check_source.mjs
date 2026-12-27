export default function reviewFiveNine(input,hash){
  const checks=[]; const check=(name,passed)=>checks.push({name,passed:!!passed});
  const norm=s=>s.replace(/\s/g,"");
  const rename=(s,m)=>s.replace(/\b[a-zA-Z_][a-zA-Z0-9_]*\b/g,x=>Object.hasOwn(m,x)?m[x]:x);
  const extract=(s,name)=>{const st=s.indexOf("theorem "+name);if(st<0)throw Error(name);const a=st+("theorem "+name).length,b=s.indexOf(":= by",a),raw=s.slice(a,b),sep=raw.indexOf(") :\n");return{raw,arguments:raw.slice(0,sep+1),conclusion:raw.slice(sep+4).trim(),proof:s.slice(b,s.indexOf("\ntheorem ",b)<0?s.length:s.indexOf("\ntheorem ",b))};};
  const src=input.source,aud=input.audit,name="actual196_three_ten_fourteen_five_nine_continuations",ep="P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations."+name;
  const t=extract(src,name),as=aud.indexOf("\nexample")+"\nexample".length,ar=aud.slice(as,aud.indexOf(":= by",as));
  check("current source exact bytes/hash",hash(src).git_blob==="e142a4f240f27e3f035d469d2e1da47455e1dab8"&&hash(src).bytes===25256);
  check("current audit exact bytes/hash",hash(aud).git_blob==="3efd1764986434a4fb506523e3b89f037f9cc085"&&hash(aud).bytes===16751);
  check("full public and imported audit raw type identical",t.raw===ar&&hash(t.raw).bytes===16214);
  check("full nine explicit caller order",aud.endsWith("    k W a d ha hcanon h0 h1 h2\n"));
  check("one public endpoint and one private composition helper",(src.match(/^theorem /gm)||[]).length===1&&(src.match(/^private theorem /gm)||[]).length===1);
  check("audit imports current module once",aud.split("\n")[0]==="import P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations");
  check("strict source options retained",src.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
  check("full axiom print in source and audit",src.includes("#print axioms "+name)&&aud.includes("#print axioms "+ep));
  const executable=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no proof holes or local axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(executable));
  const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations","P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile"];
  check("direct imports exact",JSON.stringify((src.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===JSON.stringify(expectedImports));
  const pat=" = [0,0,0,1-c9]",cut1=t.raw.indexOf(pat)+pat.length,next1=t.raw.indexOf("\n          (u = 0 → e = 1 →",cut1);
  const a2=t.raw.indexOf("[carry (columnSum s14 (M-1)) (M-1)"),pat2=" = [0,0,0,0]",cut2=t.raw.indexOf(pat2,a2)+pat2.length,next2=t.raw.indexOf("\n          (u = 1 →",cut2);
  const inserted1=t.raw.slice(cut1,next1),inserted2=t.raw.slice(cut2,next2);
  const inverse=t.raw.slice(0,cut1)+") ∧"+t.raw.slice(next1,cut2)+") ∧"+t.raw.slice(next2);
  check("two type insertion inverses recover entire finite interface",inverse===input.priorRawType&&hash(inverse).bytes===8443);
  check("prior interface bound to genuine finite report",input.priorReview.raw_public_types[input.priorReview.endpoints[1]]===inverse&&input.priorReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&input.priorReview.checks_failed===0);
  const api={},mp={k:"(k-6)",W:"N9",d:"s9",r:"r7",L:"N7",a:"a7",b:"b7",h:"h7"};
  for(const tail of ["two","three","seven","eight"]){const module=["two","three"].includes(tail)?"FiveNineSmallIncomingProfile":"FiveNineUpperSmallIncomingProfile";api[tail]=extract(input.suppliers[module],"actual196_five_nine_"+tail+"_incoming_profile");}
  const tr={};for(const tail of ["two","three","seven","eight"])tr[tail]=rename(api[tail].conclusion,mp).replaceAll("((k-6)-1)","(k-7)");
  const expected1=" ∧ (b9 = 0 → c9 = 0 → "+tr.two+") ∧ (b9 = 1 → c9 = 0 → "+tr.three+") ∧ (b9 = 0 → c9 = 1 → 8 ≤ W ∧ "+tr.seven+") ∧ (b9 = 1 → c9 = 1 → "+tr.eight+")) ∧";
  check("four guarded arms exact accepted API transport including every alias",norm(expected1)===norm(inserted1));
  const nine1=extract(input.suppliers.FiveNineNineIncomingProfile,"actual196_five_nine_nine_incoming_profile"),nine2=extract(input.suppliers.FiveNineNineIncomingProfile,"actual196_fourteen_four_five_selected_growth");
  const sel=rename(nine2.conclusion,{k:"(k-1)",W:"L",d:"r",r:"p",s:"q",h:"j"}).replaceAll("((k-1)-1)","(k-2)").replaceAll("((k-1)-2)","(k-3)");
  const helper=extract(src,"five_nine_nine_history"),enh=nine1.conclusion.slice(0,-2)+" ∧ 9 ≤ B ∧ "+sel+"))";
  check("helper preserves both incoming modes and exactly extends growing mode",norm(enh)===norm(helper.conclusion));
  const mapped=rename(enh,{k:"(k-6)",W:"(M-1)",B:"W",d:"s14",r:"r7",L:"N7",a:"a7",b:"b7",h:"h7",p:"p7",q:"q7",j:"j7"}).replaceAll("((k-6)-1)","(k-7)").replaceAll("((k-6)-2)","(k-8)").replaceAll("((k-6)-3)","(k-9)");
  check("nine branch exact helper transport onto SAME s14",norm(" ∧ "+mapped+") ∧")===norm(inserted2));
  for(const tail of ["two","three","seven","eight"]){
    const mod=["two","three"].includes(tail)?"FiveNineSmallIncomingProfile":"FiveNineUpperSmallIncomingProfile";
    check("SAME s9 caller "+tail,src.includes(mod+".actual196_five_nine_"+tail+"_incoming_profile\n          (k-6) N9 s9 (by omega) hcanS9 hN5 hs0 hs1 htail"));
  }
  check("helper first call uses caller canonical witness",src.includes("FiveNineNineIncomingProfile.actual196_five_nine_nine_incoming_profile\n      k W d (by omega) hcanon hW h0 h1 h2"));
  check("helper selected call uses exact returned r at clock k-1",src.includes("FiveNineNineIncomingProfile.actual196_fourteen_four_five_selected_growth\n        (k-1) L a b r (by omega) hcanR hL5 ha hb hr0 hr1 hr2"));
  check("SAME s14 helper caller retains width equation",src.includes("(k-6) (M-1) W s14 (by omega) hcanS14 (by omega) (by omega) hs0 hs1 hs2"));
  check("baseline complete tuple is forwarded before extensions",src.includes("hcorner5,hcorner6,?_⟩")&&src.includes("hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,?_,?_,hbranch8⟩"));
  check("source uses accepted composition without added scalar classifiers",!/\b(?:fin_cases|interval_cases|omega_unbounded|native_decide)\b/.test(executable)&&!/^private (?:lemma|theorem) (?!five_nine_nine_history)/m.test(executable));
  for(const m of Object.keys(input.suppliers)){
    const receipt=input.receipts[m==="FiveNineNineIncomingProfile"?"three":"six"],r=receipt.accepted.find(x=>x.module.endsWith("."+m)),p=hash(input.suppliers[m]);
    check(m+" exact source accepted",r&&r.source_bytes===p.bytes&&r.source_sha256===p.sha256&&r.status==="STANDALONE_ACCEPTED_MODULE");
    check(m+" original three stages accepted",r&&r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS")&&r.old_module_builds===0&&r.old_module_replays===0);
    check(m+" only standard axioms in both endpoints",r&&r.endpoints.length===2&&r.endpoints.every(ep=>JSON.stringify([...r.observed_axioms[ep]].sort())===JSON.stringify(["Classical.choice","Quot.sound","propext"].sort())));
    check(m+" no invented canonical key",r&&r.canonical_replay_key===null);
  }
  check("author API current full raw type agrees",input.authorApi.raw_public_types[ep]===t.raw&&input.authorApi.raw_expanded_types[ep]===ar);
  check("author current status remains native pending",input.authorApi.native_acceptance===false);
  check("actual source commit has sole verified finite-review parent",input.sourceCommit.sha==="298d8394a579c180a4909a2d88c16bad3b8dced7"&&input.sourceCommit.parents.length===1&&input.sourceCommit.parents[0].sha==="82abc73381dc023456263b4a355615b5e6a875ff");
  check("actual pair has precisely source/audit additions",input.sourceDelta.length===2&&input.sourceDelta.every(x=>x.before===null&&x.after.type==="blob"));
  check("author seal changes no existing body",input.authorDelta.length===39&&input.authorDelta.every(x=>x.before===null&&x.after));
  check("author final exact sole parent",input.authorFinal.sha==="3c97ce7e3d1961faee58058505a60aab9d30d9d9"&&input.authorFinal.parents.length===1&&input.authorFinal.parents[0].sha==="649b914ad4c62526939b552cdfdbd75b8a0bf1b1");
  const passed=checks.filter(x=>x.passed).length;
  return{schema:"p196-root95-five-nine-independent-checks-v1",status:passed===checks.length?"SOURCE_API_PASS_NATIVE_PENDING":"FAIL",checks_passed:passed,checks_failed:checks.length-passed,checks,source_pin:hash(src),audit_pin:hash(aud),public_raw_type_pin:hash(t.raw),prior_raw_type_pin:hash(inverse),raw_public_type:t.raw,raw_audit_type:ar,explicit_argument_count:9,full_type_count:1,api_transport:{four_arms:expected1,helper:enh,nine_arm:" ∧ "+mapped+") ∧"},native_acceptance:false,original_requests:0,accepted_proof_reexecutions:0};
};
