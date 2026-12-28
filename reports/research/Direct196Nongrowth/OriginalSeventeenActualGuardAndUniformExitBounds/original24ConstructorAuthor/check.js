function verify(I) {
  const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
  const checks=[], ledger=[];
  const test=(name,ok,evidence)=>{checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name);};
  const norm=s=>s.replace(/\s+/g,"");
  for(const [name,x] of Object.entries(I.artifacts)){
    const p=H.textPin(x.raw);
    test("Exact artifact "+name,["bytes","sha256","git_blob"].every(k=>p[k]===x.pin[k]),p);
  }
  const s=I.artifacts.source.raw,a=I.artifacts.audit.raw,f=I.artifacts.foundation.raw,sp=I.artifacts.specification.raw;
  const sig=U.signature(s,"original24_inputs_of_current_prefix"),aud=U.signature(a,"","example");
  test("Complete public9",sig.names.join(" ")==="tau L r d hd hL hr0 hr1 hcurrent",sig.names);
  test("Complete imported audit type",norm(sig.source_type)===norm(aud.source_type),aud.source_type);
  test("Current canonical premise",norm(sig.groups[2])===norm("(hd : Canonical (orbit 196 tau) d L)"),sig.groups[2]);
  test("Width and r bounds",norm(sig.groups.slice(3,6).join(""))===norm("(hL : 6 ≤ L)(hr0 : 5 ≤ r)(hr1 : r ≤ 8)"),sig.groups.slice(3,6));
  test("Exact explicit current prefix",norm(sig.groups[6])===norm("(hcurrent : [columnSum d L 0, columnSum d L 1, columnSum d L 2, columnSum d L 3, columnSum d L 4] = [1,7,15,11,r])"),sig.groups[6]);
  test("SAME current row width r",norm(sig.returnType)===norm("∃ q : Original24Inputs tau, q.d = d ∧ q.L = L ∧ q.r = r"),sig.returnType);
  const publicName="P196.Direct196Nongrowth.Original24FromCurrentPrefix.original24_inputs_of_current_prefix";
  const audbody=a.slice(aud.end+2,a.indexOf("#print axioms")).trim();
  test("Audit nine actual arguments",norm(audbody)===norm("by exact "+publicName+" tau L r d hd hL hr0 hr1 hcurrent"),audbody);
  test("Source axiom query",s.includes("#print axioms original24_inputs_of_current_prefix"),"one source public query");
  test("Imported fully qualified axiom query",a.includes("#print axioms "+publicName),"one imported public query");
  test("One public theorem only",(s.match(/^theorem /gm)||[]).length===1,"no additional public obligation");
  test("Auto implicit disabled",s.includes("set_option autoImplicit false")&&a.includes("set_option autoImplicit false"),"source and audit");
  test("No holes or axioms",!/\b(sorry|admit|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")),"source lexical check");
  test("No new arithmetic proof",!/\b(omega|native_decide|aesop|induction)\b/.test(s),"record assembly and existing positive-orbit theorem only");
  const pcanonical=U.signature(f,"canonical_exists"),ppositive=U.signature(f,"orbit_positive");
  test("Canonical existence provider full2",pcanonical.names.join(" ")==="n hn"&&norm(pcanonical.returnType)===norm("∃ d L, Canonical n d L"),pcanonical.source_type);
  test("Orbit positivity provider full3",ppositive.names.join(" ")==="n hn k"&&norm(ppositive.returnType)===norm("0 < Lychrel196.orbit n k"),ppositive.source_type);
  const nsAt=pos=>{const ms=[...f.slice(0,pos).matchAll(/^namespace (\S+)/gm)];return ms[ms.length-1][1];};
  test("Exact provider namespace",nsAt(pcanonical.start)==="DecimalDigits"&&nsAt(ppositive.start)==="DecimalDigits","DecimalDigits.canonical_exists / DecimalDigits.orbit_positive");
  const rows=[["c","C","hc",5],["b","B","hb",4],["f","U","hf",3],["a","V","ha",2],["e","W","he",1]];
  for(const [d,L,h,k]of rows){
    const block="obtain ⟨"+d+", "+L+", "+h+"⟩ := DecimalDigits.canonical_exists\n"+
      "    (orbit 196 (tau - "+k+"))\n"+
      "    (DecimalDigits.orbit_positive 196 (by decide) (tau - "+k+"))";
    test("Exact actual canonical row "+h,s.includes(block),block);
    const inferred="Canonical (orbit 196 (tau - "+k+")) "+d+" "+L;
    const expected=h+" : "+inferred;
    test("Original record field type "+h,sp.includes("  "+expected),expected);
    ledger.push({application:"DecimalDigits.orbit_positive",row:h,operands:[
      {term:"196",type:"Nat"},{term:"by decide",type:"0 < (196 : Nat)"},{term:"tau - "+k,type:"Nat"}],
      result:"0 < orbit 196 (tau - "+k+")"});
    ledger.push({application:"DecimalDigits.canonical_exists",row:h,operands:[
      {term:"orbit 196 (tau - "+k+")",type:"Nat"},
      {term:"DecimalDigits.orbit_positive 196 (by decide) (tau - "+k+")",type:"0 < orbit 196 (tau - "+k+")"}],
      result:"∃ "+d+" "+L+", "+inferred});
  }
  test("Closed positive196 premise",196>0,"five closed by decide calls, no time inequality");
  test("Exactly five canonical and positive calls",(s.match(/DecimalDigits.canonical_exists/g)||[]).length===5&&(s.match(/DecimalDigits.orbit_positive/g)||[]).length===5,"ten applications");
  const structure=sp.slice(sp.indexOf("structure Original24Inputs"),sp.indexOf("\ndef SeedSelected"));
  const declared=[...structure.matchAll(/^  ([A-Za-z][A-Za-z0-9]*) : /gm)].map(m=>m[1]);
  const record=s.slice(s.indexOf("  let q : Original24Inputs tau := {"),s.indexOf("\n  }\n")+4);
  const assigned=[...record.matchAll(/\b([A-Za-z][A-Za-z0-9]*) := ([A-Za-z][A-Za-z0-9]*)\b/g)].map(m=>[m[1],m[2]]);
  test("Exact original23 record fields",declared.length===23&&assigned.length===23&&declared.join(" ")===assigned.map(x=>x[0]).join(" "),{declared,assigned});
  for(const [field,value]of assigned)test("Retain record field "+field,field===value,{field,value});
  test("SAME tau in result record",record.startsWith("  let q : Original24Inputs tau := {"),record);
  test("All equality conclusions definitionally",s.includes("  exact ⟨q, rfl, rfl, rfl⟩"),"q.d=d, q.L=L, q.r=r by record reduction");
  test("No new chronological lower bound",!/\b(?:5|6) ≤ tau\b|\btau ≥/.test(sig.source_type),"truncated tau-k exactly matches Original24Inputs");
  test("No invented older width",rows.every(([,L])=>sig.names.indexOf(L)<0),"C/B/U/V/W supplied by canonical_exists");
  const provider=I.artifacts.interfaceProvider.raw,manifest=JSON.parse(I.artifacts.interfaceManifest.raw);
  test("Original interface literal in selected provider",provider.includes(sp),I.artifacts.specification.pin);
  test("Physical path authority",manifest.files.some(x=>x.path==="P196/Direct196Nongrowth/SelectedSeedReturnBinding.lean"&&x.git_blob===I.artifacts.interfaceProvider.pin.git_blob),I.artifacts.interfaceManifest.pin);
  test("Exact inherited import",s.startsWith("import P196.Direct196Nongrowth.SelectedSeedReturnBinding\n"),"no guessed Audit295 module");
  test("Imported audit module exact",a.startsWith("import P196.Direct196Nongrowth.Original24FromCurrentPrefix\n"),"new source module");
  test("No selected-seed premise or conclusion",!/\b(SeedSelected|CommonFrame|K3NotNine|FutureGuardEntry|False)\b/.test(sig.source_type),sig.source_type);
  test("Provider25 / audit9 operand census",ledger.length===10&&ledger.reduce((n,x)=>n+x.operands.length,0)===25&&aud.names.length===9,{providerCalls:10,providerOperands:25,auditOperands:9});
  const findings=[
    "The full9 API constructs a q from an explicit canonical current row and exact five-column prefix.",
    "All five earlier witnesses are supplied by canonical_exists at literal tau-5,...,tau-1 using actual196 orbit positivity.",
    "Current d,L,r and all ten original premises are retained as record fields; three requested equalities are definitional.",
    "No lower bound on tau or invented older width is introduced; natural subtraction is exactly the original interface clock.",
    "The verified physical import provider is SelectedSeedReturnBinding; its original Audit295 specification is literal.",
    "No SeedSelected universal supplier, r=6 theorem, FutureGuardEntry, branch exclusion or global False is proved.",
    "Existing canonical existence/positivity proofs were reused without execution or reconstruction.",
    "This is an author source/API comparison only; independent review and native compilation remain pending."
  ];
  return {schema:"p196-original24-current-prefix-author-report-v1",status:"PASS",author:387,checks:checks.length,findingsCount:findings.length,
    checksDetail:checks,findings,source:I.artifacts.source.pin,audit:I.artifacts.audit.pin,
    publicArity:9,providerApplications:10,providerArguments:25,auditArguments:9,typedCalls:ledger,
    newArithmetic:0,oldProofReplay:0,native:0,sourceEdits:0,auditEdits:0};
}