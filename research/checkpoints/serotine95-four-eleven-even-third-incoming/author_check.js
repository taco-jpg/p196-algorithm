function checkFourEvenAuthor(I,U,G) {
 const checks=[];const check=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 function declarations(s){const ms=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_0-9]+)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length).trimEnd()]));}
 function raw(s,start){const a=s.indexOf(start)+start.length;const b=s.indexOf(":= by",a);if(a<start.length||b<a)throw Error("type");return s.slice(a,b);}
 const src=I.source,aud=I.audit,a=declarations(src),short=I.short;
 check("source complete readback and pin",I.source_read.content===src&&I.source_read.sha===I.source_pin.git_blob&&same(pin(src),I.source_pin));
 check("audit complete readback and pin",I.audit_read.content===aud&&I.audit_read.sha===I.audit_pin.git_blob&&same(pin(aud),I.audit_pin));
 check("one public endpoint",same([...src.matchAll(/^theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]),[short]));
 check("only Foundation direct source import",same(src.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("exact new-module audit import",same(aud.match(/^import .+$/gm),["import "+I.module]));
 check("source exact full type",raw(src,"theorem "+short)===I.raw_type);
 check("audit exact full type",raw(aud,"example")===I.raw_type);
 check("all13 explicit audit callers",aud.includes(I.module+"."+short+" k W b c d hk hcanon hW hbb hcb h0 h1 h2"));
 check("both axiom requests",src.includes("#print axioms "+short)&&aud.includes("#print axioms "+I.module+"."+short));
 check("proof escapes absent",!(/\b(?:sorry|admit|native_decide|unsafe)\b/.test(src+"\n"+aud)));
 check("new axiom declarations absent",!(/^\s*(?:axiom|opaque)\s/m.test(src+"\n"+aud)));
 check("strict synchronous explicit context",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&aud.includes("set_option autoImplicit false")&&aud.includes("set_option Elab.async false"));
 check("12 distinct literal accepted helpers",I.helpers.length===12&&new Set(I.helpers.map(x=>x.name)).size===12);
 for(const h of I.helpers){
  const donor=I.donors[h.donor];const d=declarations(donor.source);
  check("literal accepted helper "+h.name,a[h.name]===d[h.name]&&a[h.name]===h.content.trimEnd()&&same(pin(h.content),h.pin));
 }
 for(const[name,d]of Object.entries(I.donors)){
  const ar=JSON.parse(d.acceptance),r=ar.accepted.find(x=>x.module===d.module);
  check(name+" complete source identity",same(pin(d.source),d.source_pin));
  check(name+" complete saved record identity",same(pin(d.acceptance),d.acceptance_pin));
  check(name+" saved accepted partition",ar.transcript_valid===true&&ar.verified_accepted_modules.includes(d.module)&&r?.status==="STANDALONE_ACCEPTED_MODULE");
  check(name+" exact accepted source",r?.source_sha256===d.source_pin.sha256&&r?.source_bytes===d.source_pin.bytes);
  check(name+" compile replay audit all PASS",r?.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS"));
  check(name+" axiom lists allowed",Object.keys(r?.observed_axioms??{}).length>0&&Object.values(r.observed_axioms).every(xs=>xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
 }
 const T=I.raw_type;
 check("positive actual canonical input",T.includes("(hk : 0 < k)")&&T.includes("Canonical (orbit 196 k) d W"));
 check("new third coefficient2",T.includes("(h2 : columnSum d W 2 = 5+5*b+2*c)"));
 check("no fourth column input",!T.includes("(h3 :")&&!T.includes("columnSum d W 3"));
 check("SAME actual predecessor and admissibility",T.includes("Canonical (orbit 196 (k-1)) r L")&&T.includes("Admissible L (columnSum r L)"));
 check("current and parent minimum widths",T.includes("5 ≤ W ∧ ∃ r")&&T.includes("Admissible L (columnSum r L) ∧ 5 ≤ L"));
 check("width and complete column transition",T.includes("nextWidth (columnSum r L) L = W")&&T.includes("nextColumns (columnSum r L) L i = columnSum d W i"));
 check("exact nongrowing prefix and cuts",T.includes("[2,5+b,12+3*b+c]")&&T.includes("= [0,0,0,1]")&&T.includes("= [0,0,1,1-b]"));
 check("nongrowing overlap restrictions",T.includes("(L = 5 → b = 1 ∧ c = 1) ∧ (L = 6 → b = 0)"));
 check("nongrowing width equality retained",T.includes("carry (columnSum r L) L = 0 ∧ L = W"));
 check("growing width equality retained",T.includes("carry (columnSum r L) L = 1 ∧ L+1 = W"));
 check("all three b0 growing prefixes retained",["[13,7,0]","[13,16,0]","[13,16,9]"].every(x=>T.includes(x)));
 check("b1 growing branch retained",T.includes("(b = 1 ∧ ∃ z t : Nat")&&T.includes("[13,18,1+2*c+9*z]"));
 check("b1 growing complete cuts and overlap",T.includes("= [0,1,1,z]")&&T.includes("= [1,1,z,t]")&&T.includes("(L = 5 → z = 1 ∧ t = 1) ∧ (L = 6 → t = z)"));
 check("ng new scalar exact formula",a.ng_four_even_third.includes("x = 12+3*b+c ∧ a = 1 ∧ z = 1-b"));
 check("growing new scalar exact b1 formula",a.growing_four_even_third.includes("b = 1 ∧ u = 1 ∧ x = 1+2*c+9*v ∧ l = v"));
 check("accepted second generic helper used",a.growing_four_even.includes(":= growing_four_second"));
 check("new scalar equality direction matches emission",a.growing_four_even.includes("hbu ht2 hb2 he2")&&!a.growing_four_even.includes("hb2 he2.symm"));
 check("growing L4 eliminated by SAME parent reflection",a[short].includes("columnSum_symmetric r L 1")&&a[short].includes("rcases hbranches with"));
 check("actual center parity retained",a[short].includes("ha.2.2.2.2 2 (by omega) (by omega)"));
 check("no extra predecessor clock",!T.includes("k-2")&&!T.includes("(hk : 2 ≤ k)")&&!T.includes("First228")&&!T.includes("Entry"));
 check("new scalar diagnostics closed once",I.diagnostic_latch.state==="CLOSED_SPENT_ONCE"&&I.diagnostic_latch.requests===1&&I.diagnostic_latch.accepted_scalar_retests===0);
 check("ng saved diagnostic complete",I.diagnostic.ng.assignments===304&&I.diagnostic.ng.satisfying_antecedents===4&&I.diagnostic.ng.counterexamples.length===0);
 check("growing saved diagnostic complete",I.diagnostic.growing.assignments===1216&&I.diagnostic.growing.satisfying_antecedents===13&&I.diagnostic.growing.counterexamples.length===0);
 check("pair sole inactive accepted FOUR parent",same(I.pair.parents.map(x=>x.sha),["7b306e7e3bb4f6fee122f43a09c56490e6e9e9d4"]));
 check("pair exact two source additions",I.pair_delta.changes.length===2&&I.pair_delta.changes.every(x=>!x.old&&x.path.startsWith(I.prefix+"/sources/")));
 const passed=checks.filter(x=>x.pass).length;return {schema:"p196-four-eleven-even-third-author-checks-v1",status:passed===checks.length?"SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING":"SOURCE_CHECKS_FAILED",checks_passed:passed,checks_failed:checks.length-passed,checks,module:I.module,endpoint:I.module+"."+short,source:I.source_pin,audit:I.audit_pin,full_statement_count:1,explicit_argument_count:13,raw_type_bytes:U.utf8encode(T).length,trimmed_type_bytes:U.utf8encode(T.trim()).length,literal_accepted_helper_count:12,diagnostic_executions_in_this_checker:0,accepted_proofs_reexecuted:0,native_actions:0,lean_compilation_verified:false,original196_status:"UNDECIDED"};
}
