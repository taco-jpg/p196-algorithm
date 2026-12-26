function reviewBaseTwoGuardedPair(H,inputs) {
 const P=x=>H.pinText(x),J=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),white=s=>s.replace(/\s+/g," ").trim();
 const packet=JSON.parse(inputs.packet_raw),f=packet.files,checks=[];
 const check=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const pinEq=(name,raw,pin)=>check(name,same(P(raw),pin3(pin)));
 const raw=path=>{if(typeof f[path]?.content!=="string")throw Error("Missing exact file "+path);return f[path].content;};
 const declaration=(source,name)=>{
  const match=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(source);if(!match)throw Error("Missing declaration "+name);
  const tail=source.slice(match.index),next=/\n(?:private theorem |theorem |def |#print axioms|end )/.exec(tail);
  return (next?tail.slice(0,next.index):tail).trimEnd()+"\n";
 };
 const parts=(decl,name)=>{
  const body=decl.indexOf(" := by\n");if(body<0)throw Error("Proof boundary "+name);
  const head=decl.slice(0,body),begin=head.indexOf("\n")+1,sep=head.indexOf(" :\n",begin);if(sep<0)throw Error("Public type boundary "+name);
  return {header:head,arguments:head.slice(begin,sep),goal:head.slice(sep+3),proof:decl.slice(body+7)};
 };
 const binderNames=args=>Array.from(args.matchAll(/\(([^():]+?)\s*:/g)).flatMap(m=>m[1].trim().split(/\s+/));
 const unparen=text=>{
  let s=text.trim();
  while(s[0]==="("&&s.at(-1)===")"){let depth=0,encloses=true;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0&&i!==s.length-1){encloses=false;break;}}if(!encloses)break;s=s.slice(1,-1).trim();}
  return s;
 };
 const dropLets=text=>{const lines=unparen(text).split("\n");while(lines.length&&lines[0].trimStart().startsWith("let "))lines.shift();return lines.join("\n").trim();};
 const conjuncts=text=>{const s=dropLets(text),out=[];let depth=0,start=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="∧"&&depth===0){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;};
 const authority={};for(const[name,a]of Object.entries(inputs.authority_raws)){authority[name]=JSON.parse(a);}
 const ids={guarded_packet:"81c78fae3855c40cbd141819b39a0d65237beb1e",incoming_packet:"88db57160b4392e86b747bcf7e9e34f83eb41a39",guarded_review:"74d982f73aff915fd981cc79da0a6f58edbc9f98",incoming_review:"8be4e5d371bb65ea42f7c8bc6c2d946a5c4613f4",eight_one_review:"42d2dab1ef2fe2aee806be277840cd3c8e25c431",nine_following_review:"e32c6d56319d5d8634c66bafdbc1c4a1f4ba53a1"};
 check("Exact current357204-byte immutable source packet",P(inputs.packet_raw).git_blob==="2e7fc4e7e190ac7f3ed13413600b73ae89dfde11"&&P(inputs.packet_raw).bytes===357204&&P(inputs.packet_raw).sha256==="7d351cf5c37518b226084b4087f207c00db356dfc9367d6ca856e7f61464c925");
 check("Complete30-file current corpus",Object.keys(f).length===30);
 for(const[path,record]of Object.entries(f)){pinEq("Exact current file "+path,record.content,record);check("Safe current path "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===".."||x==="."));}
 for(const[name,id]of Object.entries(ids))check("Direct immutable authority read "+name,P(inputs.authority_raws[name]).git_blob===id&&inputs.actual_readbacks[name]===true);
 check("Nested incoming packet equals separately fetched original",raw("context/BaseTwo.SOURCE_PACKET.json")===inputs.authority_raws.incoming_packet);
 check("Raw prior incoming review equals separately fetched authority",raw("context/BaseTwoReview.json")===inputs.authority_raws.incoming_review);
 check("Raw guarded pair review equals separately fetched authority",raw("context/GuardedPairReview.json")===inputs.authority_raws.guarded_review);
 const base=authority.incoming_packet,guarded=authority.guarded_packet;
 const baseSource=base.files["ElevenFiveFourMirroredBaseTwoIncoming.lean.txt"].content,guardedSource=guarded.files["ElevenFiveFourMirroredSevenFiveReturn.lean.txt"].content;
 for(const[label,parent]of [["incoming",base],["guarded",guarded]])for(const[path,record]of Object.entries(parent.files))pinEq("Exact supplied "+label+" parent file "+path,record.content,record);
 check("Guarded source context equals actual parent packet",raw("context/GuardedPair.lean.txt")===guardedSource);
 check("EightOne source context equals actual incoming parent corpus",raw("context/EightOne.lean.txt")===base.files["context/EIGHT_ONE_INCOMING.lean.txt"].content);
 const reviewSpecs=[["incoming_review",73,18,baseSource],["guarded_review",99,19,guardedSource],["eight_one_review",128,20,raw("context/EightOne.lean.txt")],["nine_following_review",116,20,raw("context/NineFollowing.lean.txt")]];
 for(const[name,count,findings,source]of reviewSpecs){
  const r=authority[name];pinEq("Review binds exact parent source "+name,source,r.source);
  check("Actual prior source review passed "+name,(r.check_count??r.checks_passed)===count&&r.checks.length===count&&r.checks.every(x=>name==="guarded_review"?x.passed===true:x.pass===true)&&(r.finding_count??r.findings_count)===findings);
  check("Prior review remains source-only "+name,r.status.includes("NATIVE_PENDING"));
 }
 pinEq("Actual incoming review packet authority",inputs.authority_raws.incoming_packet,authority.incoming_review.packet);
 pinEq("Actual guarded review packet authority",inputs.authority_raws.guarded_packet,authority.guarded_review.packet);
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseTwoReturn",name="physical_base_two_nine_pair",endpoint=module+"."+name;
 const source=raw("ElevenFiveFourMirroredBaseTwoReturn.lean.txt"),audit=raw("ImportedAudit.lean.txt");
 const c=JSON.parse(raw("CONSTRUCTION.json")),m=JSON.parse(raw("ENDPOINTS.json")),api=JSON.parse(raw("API_LOOKUP.json")),provenance=JSON.parse(raw("PROVENANCE.json"));
 const decl=declaration(source,name),pub=parts(decl,name),basePub=parts(declaration(baseSource,"physical_base_two_incoming_rows"),"base"),pairPub=parts(declaration(guardedSource,"physical_eight_seventeen_nine_pair"),"pair");
 check("Exact current source15718/8a2d",P(source).bytes===15718&&P(source).sha256==="8a2d13631ed9e16a76ac098900634388d99808c0076a8266d55b7624bb39a40f");
 check("Exact current audit5576/7638",P(audit).bytes===5576&&P(audit).sha256==="76389c6848d8d47b03629dfe7fe2d070fe23bf257fde7cf0c638adcf975a3694");
 check("One public endpoint with correct module",packet.module===module&&packet.full_endpoints===1&&same(m.endpoints,[endpoint])&&(source.match(/^theorem /gm)||[]).length===1);
 const imports=["P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseTwoIncoming"];
 check("Two exact literal public imports",same(source.match(/^import (.+)$/gm).map(x=>x.slice(7)),imports)&&same(m.imports,imports)&&same(c.imports,imports));
 check("Both open namespaces occur in imported project closure",source.includes("open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\n")&&source.includes("open P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseTwoIncoming\n")&&baseSource.includes("import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming"));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Unchanged strict source/audit option "+option,source.includes("set_option "+option+"\n")&&audit.includes("set_option "+option+"\n"));
 check("No added axiom unchecked proof or unavailable tactic",!/\b(?:sorry|admit|native_decide|unsafe|axiom|by_contra)\b/.test(source));
 check("No existential replacement of actual rows",!/[∃]|Classical\.choose|\bchoose\b/.test(pub.header+pub.proof));
 const argsExpected=["a","e","u","A","E","L","k","ha","he","hu","hEA","hLE","hag","heg","hae","heu","hRoom","hAPrevious","hALow","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hUNine"];
 check("All31 actual-row argument names/order exact",same(binderNames(pub.arguments),argsExpected));
 const specialized=basePub.arguments.replace("(hRoom : k+1<A)","(hRoom : k+2<A)").replace("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)");
 check("Only documented guarded-pair argument specialization",pub.arguments===specialized&&same(c.argument_delta,[["(hRoom : k+1<A)","(hRoom : k+2<A)"],["(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)"]]));
 for(const arg of argsExpected)check("Actual original public binder retained "+arg,binderNames(pub.arguments).includes(arg));
 check("No added terminal room or successor-nine assumption",!/\(h[^:]*:\s*(?:q|p|k\+3).*<A/.test(pub.arguments)&&!pub.arguments.includes("u (k+2)=9")&&!pub.arguments.includes("q+1<A")&&!pub.arguments.includes("hQ9"));
 check("Explicit original two-column room and first U9 preserved",pub.arguments.includes("(hRoom : k+2<A)")&&pub.arguments.includes("(hUNine : u (k+1)=9)"));
 check("Whole incoming goal copied from actual public source",c.incoming_goal===basePub.goal);
 check("Whole guarded pair goal copied from actual public source",c.pair_goal===pairPub.goal);
 const terminal=`    let p := k+1
    let q := p+1
    let alpha := carry a (A-k)
    let beta := carry a (A-p)
    let gamma := carry a (A-q)
    let delta := carry a (A-(q+1))
    let low := carry a (q+1)
    a q≤18 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧ low≤1 ∧
    a q+carry a q+a p+gamma=e q+10*beta+10*low ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e q=0 ∧
      a p=9 ∧ beta=0 ∧ carry a q=1 ∧ alpha=1 ∧ gamma=0 ∧
      e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧ a q=7 ∧ low=0) ∨
     (e p=10 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
      a p=8+9*beta ∧ carry a q=beta ∧
      ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
        a q=0 ∧ gamma=0 ∧ low=0) ∨
       (e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
        a q=9 ∧ gamma=1 ∧ low=1 ∧ beta=1 ∧ delta=1) ∨
       (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧
        a q=18 ∧ gamma=1 ∧ low=1) ∨
       (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧
        a q=9 ∧ gamma=0 ∧ low=0 ∧ beta=0 ∧ delta=0))))`;
 check("Every terminal A/E/carry field matches independent literal",c.terminal_goal===terminal);
 const goal="    ("+basePub.goal+") ∧\n    ("+pairPub.goal+") ∧\n"+terminal;
 check("Complete public goal retains both entire parents",pub.goal===goal&&c.goal===goal);
 const pairParts=conjuncts(pairPub.goal),point=conjuncts(pairParts[0]),second=conjuncts(pairParts[2]),incomingParts=conjuncts(basePub.goal);
 check("Pair outer conjunction has first point, E frame, second context",pairParts.length===3);
 check("First Q9 is actual fourth all-nine conjunct",point.length===10&&point[3]==="Q p=9"&&pub.proof.includes("hPair.1.2.2.2.1"));
 check("First actual six next cuts retained",["carry u (L-(p+1))=1","carry T (L-(p+1))=0","carry R (L-(p+1))=1","carry u (p+1)=0","carry T (p+1)=1","carry R (p+1)=0"].every(x=>pairPub.goal.includes(x)));
 check("Second all-nine point and actual six cuts retained",["u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9","carry u (L-(q+1))=1","carry T (L-(q+1))=0","carry R (L-(q+1))=1","carry u (q+1)=0","carry T (q+1)=1","carry R (q+1)=0"].every(x=>pairPub.goal.includes(x)));
 check("Second full context is correct hPair projection",second.length===10&&pub.proof.includes("have hSecondCopy := hPair.2.2"));
 check("Incoming classification is exact eleventh conjunction",incomingParts.length===11&&incomingParts[10].startsWith("BaseTwoIncomingCases")&&pub.proof.includes("hIncoming.2.2.2.2.2.2.2.2.2.2"));
 const pairCall="ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair e u E L k he hu hLE heg heu hqE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine";
 const incomingCall="ElevenFiveFourMirroredBaseTwoIncoming.physical_base_two_incoming_rows a e u A E L k ha he hu hEA hLE hag heg hae heu hpA hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQFirst";
 check("Exact23-argument pair API call",white(pub.proof).includes(pairCall)&&binderNames(pairPub.arguments).length===23);
 check("Exact31-argument incoming API call",white(pub.proof).includes(incomingCall)&&binderNames(basePub.arguments).length===31);
 check("First Q9 obtained before incoming call",pub.proof.indexOf("have hQFirst")<pub.proof.indexOf(incomingCall.split(" ")[0])&&pub.proof.includes("nextColumns (nextColumns (nextColumns u L) L) L p=9"));
 check("Both complete parents returned directly",pub.proof.includes("refine ⟨hIncoming,hPair,?_⟩"));
 check("Same p/q local definitions are unchanged",pub.proof.startsWith("  let p := k+1\n  let q := p+1\n"));
 const copy=JSON.parse(raw("COPY_MANIFEST.json"));
 check("Twelve exact private copies, two genuinely new private lemmas",copy.count===12&&copy.entries.length===12&&(source.match(/^private theorem /gm)||[]).length===14);
 for(const entry of copy.entries){
  const helper=raw("copied/"+entry.name+".lean.txt"),origin=raw(entry.origin.path);
  pinEq("Copied declaration pin "+entry.name,helper,entry);
  pinEq("Copied source corpus pin "+entry.name,origin,entry.origin.source);
  check("Whole copied declaration exact in current source "+entry.name,declaration(source,entry.name)+"\n"===helper);
  check("Whole copied declaration exact in origin source "+entry.name,declaration(origin,entry.name)+"\n"===helper);
 }
 check("Copied blocks assembled without inserted proof changes",c.copied_helpers===copy.entries.map(x=>raw("copied/"+x.name+".lean.txt")).join(""));
 for(const[context,reviewName]of [["context/GuardedPair.lean.txt","guarded_review"],["context/EightOne.lean.txt","eight_one_review"],["context/NineFollowing.lean.txt","nine_following_review"]])pinEq("Independent review authority for helper corpus "+context,raw(context),authority[reviewName].source);
 const expectedNew=`private theorem terminal_seven_from_zero_back
    (a inner low : Nat)
    (hBack : 0=(a+inner)/10)
    (hBalance : a+10=17+10*low) :
    a=7 ∧ low=0 := by
  omega

private theorem cancel_eight_balance
    (a back e low offset : Nat)
    (hE : e=8+offset)
    (hBalance : a+back+8=e+10*low) :
    a+back=offset+10*low := by
  omega

`;
 check("Both new private arithmetic statements/proofs exact",raw("new/TERMINAL_ARITHMETIC.lean.txt")===expectedNew&&c.new_helpers===expectedNew&&source.includes(expectedNew));
 check("New arithmetic uses only local Nat constraints",!expectedNew.includes("Admissible")&&!expectedNew.includes("carry ")&&!expectedNew.includes("by_contra")&&(expectedNew.match(/  omega\n/g)||[]).length===2);
 const mathCertificate={division_zero_bound:"0=(a+inner)/10 gives a+inner<10, hence a<=9.",balance:"a+10=17+10*low gives a=7+10*low.",contradiction_for_positive_low:"low>=1 gives a>=17>9.",conclusion:"low=0, a=7.",cancellation:"Substitute e=8+offset into a+back+8=e+10*low; cancel8 on both sides."};
 check("Terminal-seven integer constants",17-10===7&&7+10===17&&17>9&&10-1===9);
 const proofRequirements=[
 ["Existing room derives p<A, q<A and q<E","obtain ⟨hpA,hqA,hqE⟩ := pair_room_a A E k hEA hRoom"],
 ["Terminal low carry uses non-strict q+1<=A","(Nat.succ_le_of_lt hqA)"],
 ["Actual A column bound at same q","have hAQ : a q≤18 := ha.2.2.1 q hqA"],
 ["Actual reflected beta bound","carry_bounded a A ha.2.2.1 (A-p) (Nat.sub_le A p)"],
 ["Actual reflected gamma bound","carry_bounded a A ha.2.2.1 (A-q) (Nat.sub_le A q)"],
 ["Actual reflected delta bound","carry_bounded a A ha.2.2.1 (A-(q+1)) (Nat.sub_le A (q+1))"],
 ["Actual SAME A-to-E balance returned","have hBalance := incoming_column_balance a e A E p ha hEA hag hae hqA"],
 ["Same balance retained with five bounds","refine ⟨hAQ,hBeta,hGamma,hDelta,hLow,hBalance,?_⟩"],
 ["E cover is exact already-derived E8/E17","rcases hSecondCases with hEight | hSeventeen"],
 ["E next cuts use actual E equality","have hECuts := e_cut_values (e q) (carry e (E-q))"],
 ["All five incoming disjuncts handled","rcases hCases with hOne | hTen | hTwelve | hThirteen | hFourteen"],
 ["E1 uses actual A growth at q","have hGrowth := growth_identity a A q ha hag (Nat.zero_lt_succ p) hqA"],
 ["A growth alias explicitly normalized","change nextColumns a A q+10*carry a (A-p)="],
 ["Actual A-to-E agreement at q","rw [hae q hqE] at hGrowth"],
 ["Actual beta0/A9/gamma0 substitute into growth","rw [hAPBackZero,hAPOne,hAQBackZero] at hGrowthSmall"],
 ["E1 terminal lower bound uses actual output","have hLower := low_nine_previous_bound (e q) (output a q) hGrowthSmall"],
 ["E1 terminal E17 selected from whole parent cover","have hTerminalEq := next_e_large (e q) hLower hECover"],
 ["Actual E17 reflected/low cuts retained","have hTerminalCuts := hECuts.2 hTerminalEq"],
 ["Actual terminal reflected A quotient","have hBackQ := back_equation a A q ha hqA"],
 ["Zero reflected A quotient from actual gamma0","hAQBackZero.symm.trans hBackQ"],
 ["Terminal A balance aliases normalized","change a q+carry a q+a p+carry a (A-q)="],
 ["Terminal A1/A9/beta0/gamma0/E17 rewrite","rw [hAPLowOne,hAPOne,hAPBackZero,hAQBackZero,hTerminalEq] at hMismatch"],
 ["Explicit typed local terminal balance","have hTerminalBalance : a q+10=17+10*carry a (q+1) := hMismatch"],
 ["Isolated new terminal-seven lemma instantiated at actual q","(a q) (carry a (A-(q+1))) (carry a (q+1)) hBackZero hTerminalBalance"],
 ["E10 uses existing regular offset8 data","have hAData := regular_incoming_data a e A E p 8 ha hEA hag hae"],
 ["E10 actual balance is explicitly typed at q","a q+carry a (A-q)+8=e q+10*carry a (q+1) := hShifted"],
 ["E8 offset cancels to actual zero balance","(a q) (carry a (A-q)) (e q) (carry a (q+1)) 0 hEight.1 hShiftedAtQ"],
 ["E17 offset cancels to actual nine balance","(a q) (carry a (A-q)) (e q) (carry a (q+1)) 9 hSeventeen.1 hShiftedAtQ"],
 ["Existing actual low/reflected quotient hypotheses used","hAQ hPreviousBound hInnerBound hActualBack hActualLow hZeroBalance"],
 ["Existing nine case uses exact same actual hypotheses","hAQ hPreviousBound hInnerBound hActualBack hActualLow hNineBalance"],
 ["High A9 family assigned to second terminal branch","exact Or.inr (Or.inl ⟨hEight.1,hEight.2.1,hEight.2.2,hNineA⟩)"],
 ["Low A9 family assigned to fourth terminal branch","exact Or.inr (Or.inr (Or.inr"],
 ["A18 family assigned to third terminal branch","exact Or.inr (Or.inr (Or.inl"],
 ["U12 branch excludes only via retained first U9","nine_not_other (u p) hUNine (Or.inl hTwelve.1)"],
 ["U13 branch excludes only via retained first U9","nine_not_other (u p) hUNine (Or.inr (Or.inl hThirteen.1))"],
 ["U14 branch excludes only via retained first U9","nine_not_other (u p) hUNine (Or.inr (Or.inr hFourteen.1))"]
 ];
 for(const[label,text]of proofRequirements)check(label,pub.proof.includes(text));
 check("No broad arithmetic tactic in public composition",!/\bomega\b|\bdecide\b|\bby_contra\b/.test(pub.proof));
 check("Current construction public source components exact",c.arguments===pub.arguments&&c.proof===pub.proof&&c.name===name&&c.module===module);
 const parentAudit=base.files["ImportedAudit.lean.txt"].content;
 const parentExample=parentAudit.slice(parentAudit.indexOf("example\n"),parentAudit.lastIndexOf("\n#print axioms")).trimEnd()+"\n";
 const parentExpanded=parts(parentExample,"incoming expanded example");
 check("Expanded retained incoming goal from actual original full audit",c.expanded_incoming_goal===parentExpanded.goal);
 const expandedGoal="    ("+parentExpanded.goal+") ∧\n    ("+pairPub.goal+") ∧\n"+terminal;
 check("Current expanded complete goal retains both full parent goals",c.expanded_goal===expandedGoal);
 const example="example\n"+pub.arguments+" :\n"+expandedGoal+" := by\n  exact "+endpoint+" "+argsExpected.join(" ")+"\n";
 check("Single full literal example exact, all31 arguments explicit",m.type_examples.length===1&&m.type_examples[0]===example);
 const expectedHeader="import "+module+"\n"+c.opens;
 check("Complete audit header uses current exact scope",m.audit_header===expectedHeader);
 const renderedBatch=expectedHeader+m.type_examples.join("\n")+"\n#print axioms "+endpoint+"\n";
 const renderedSingle=expectedHeader+example+"\n#print axioms "+endpoint+"\n";
 check("Both independent full1 audit renderers exact",renderedBatch===audit&&renderedSingle===audit);
 check("Full audit contains no named predicate shortcut",!audit.includes("MirroredInletFourRows u L p")&&!audit.includes("BaseTwoIncomingCases (a p)"));
 check("Exactly one source axiom inspection",source.split("#print axioms "+endpoint).length-1===1);
 check("Exactly one full audit axiom inspection",audit.split("#print axioms "+endpoint).length-1===1&&(audit.match(/^example$/gm)||[]).length===1);
 const reconstructed=imports.map(x=>"import "+x+"\n").join("")+"\n"+c.comment+"\nnamespace "+module+"\n"+c.opens+c.copied_helpers+c.new_helpers+"theorem "+name+"\n"+pub.arguments+" :\n"+goal+" := by\n"+pub.proof+"\n#print axioms "+endpoint+"\nend "+module+"\n";
 check("Whole source independently reconstructed from exact parent/API parts",reconstructed===source);
 for(const[descriptor,value]of [[m.source,source],[m.audit,audit],[c.source,source],[c.audit,audit],[provenance.source,source],[provenance.audit,audit]])pinEq("Current metadata pin "+descriptor.git_blob,value,descriptor);
 check("Documented incoming31/pair23 API matches actual declarations",api.incoming_supplier.arguments===basePub.arguments&&api.paired_supplier.arguments===pairPub.arguments&&api.incoming_supplier.whole_goal===basePub.goal&&api.paired_supplier.whole_goal===pairPub.goal);
 const findings=[
  "Both complete public parent conclusions are retained at the same a/e/u rows, widths A/E/L, k and derived p=k+1, q=p+1.",
  "This is explicitly guarded by first U_p=9 and k+2<A. These premises are retained honestly; no unconditional or one-column version is claimed.",
  "The31-argument incoming interface is specialized only by the documented stronger two-column room and first U9 guard; its first Q9 requirement is derived from the existing pair.",
  "The existing23-argument pair receives k+2<E derived from E=A+1 and the stated room; no added q+1<A or next-U9 premise appears.",
  "hPair.1.2.2.2.1 is exactly first Q9. hPair.2.2 is the complete second-column context. The incoming .2 projection chain reaches the eleventh and final classification field.",
  "All first and second U/T/R/Q nine values plus both sets of six actual next cuts remain in the returned complete pair.",
  "The terminal bounds use actual admissible A columns and actual carries. q+1<=A suffices for the last low carry bound, so equality at the boundary is permitted.",
  "All twelve private helper copies are byte-exact against their source corpora; the independently read prior reviews bind those exact corpus hashes.",
  "The only new private lemmas isolate terminal-seven arithmetic and cancellation of an eight offset. No additional model classification or carry assignment search is introduced.",
  "The E1 incoming branch retains A_p=9, beta=0, low_q=1, alpha=1 and gamma=0 from the whole original incoming result.",
  "SAME A growth at q then gives E_q=output(a,q)+9. Nonnegativity excludes the E8 alternative from the retained E8-or17 cover.",
  "The actual zero reflected A carry at q supplies (A_q+delta)/10=0. The real column balance gives A_q+10=17+10*low, forcing low0 and A7.",
  "The E1 terminal result keeps E17 with actual E-back1/E-low1 and every preceding A correlation; it does not choose a new witness.",
  "The E10 first-column frame is A_p=8+9*beta with A-low_q=beta. Existing regular incoming data returns both actual quotient recurrences and the offset8 balance.",
  "E_q=8 reduces that balance to A_q+gamma=10*low. The exact existing zero-base classifier gives A0 or A9 with beta=delta=1.",
  "E_q=17 reduces it to A_q+gamma=9+10*low. The exact existing nine-base classifier gives A18 or A9 with beta=delta=0.",
  "Both opposite A9 correlations are retained: high A9 at E8 has gamma=low=1; low A9 at E17 has gamma=low=0.",
  "The U12/U13/U14 incoming branches are eliminated only against the explicit first U9 premise; their whole parent classification remains returned intact.",
  "Local q aliases are normalized explicitly before the crucial growth and balance rewrites; the final A7 balance has an explicit local type.",
  "The full1 audit expands both imported predicates while preserving all terminal fields, all31 arguments and the complete two-point conclusion.",
  "Necessary five terminal families are asserted conditionally. No complete-word realization, infinite continuation, global contradiction or new induction is claimed.",
  "This is independent mathematical/source/API review only. No Lean/checker/AST/native run or original receipt acquisition was performed; actual compilation and observed axioms remain pending."
 ];
 const terminalFamilies=[
  {first_e:1,terminal_e:17,terminal_a:7,gamma:0,low:0,beta:0,alpha:1,preceding_a:9,preceding_low:1},
  {first_e:10,terminal_e:8,terminal_a:0,gamma:0,low:0},
  {first_e:10,terminal_e:8,terminal_a:9,gamma:1,low:1,beta:1,delta:1},
  {first_e:10,terminal_e:17,terminal_a:18,gamma:1,low:1},
  {first_e:10,terminal_e:17,terminal_a:9,gamma:0,low:0,beta:0,delta:0}
 ];
 return {schema:"p196-base-two-guarded-pair-independent-source-review-v1",status:"PASS_INDEPENDENT_FULL1_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"/root/verification_route",source_author:"/root/direct196_frontier",packet:P(inputs.packet_raw),module,endpoints:[endpoint],source:P(source),audit:P(audit),metadata:P(raw("ENDPOINTS.json")),full_endpoint_type:pub.header,public_arguments:pub.arguments,public_argument_names:argsExpected,public_proof:pub.proof,full_expanded_example:example,full_type_examples:[example],full_audit:audit,retained_incoming_goal:basePub.goal,retained_pair_goal:pairPub.goal,terminal_goal:terminal,terminal_families:terminalFamilies,new_private_arithmetic:expectedNew,arithmetic_certificate:mathCertificate,copied_helpers:copy.entries,authorities:Object.fromEntries(Object.entries(inputs.authority_raws).map(([n,r])=>[n,{...P(r),actual_raw_readback:true}])),file_pins:Object.fromEntries(Object.entries(f).map(([p,r])=>[p,pin3(r)])),checks_passed:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,source_corrections_requested:[],execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,python_ast:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,ref_mutations:0},limitations:["Source/API review does not establish a compiled object or canonical acceptance.","Upstream source reviews are exact dependency authorities, not new native receipts.","No actual post-target axiom output has been observed; the literal full audit is preserved for the future native route."]};
}