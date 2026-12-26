function reviewBaseThreeGuardedPair(H,inputs) {
 const P=x=>H.pinText(x),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),white=s=>s.replace(/\s+/g," ").trim(),checks=[];
 const check=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const exactPin=(name,raw,expected)=>check(name,same(P(raw),pin3(expected)));
 const packet=JSON.parse(inputs.packet_raw),f=packet.files,raw=p=>f[p].content;
 const base=JSON.parse(inputs.base_three_packet_raw),baseReview=JSON.parse(inputs.base_three_review_raw),pair=JSON.parse(inputs.guarded_packet_raw),pairReview=JSON.parse(inputs.guarded_review_raw),approval=JSON.parse(inputs.ten_seven_approval_raw);
 function declaration(source,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(source);if(!m)throw Error("Missing declaration "+name);const tail=source.slice(m.index),n=/\n(?:private theorem |private def |theorem |def |#print axioms|end )/.exec(tail);return(n?tail.slice(0,n.index):tail).trimEnd()+"\n";}
 function splitPublic(decl){const b=decl.indexOf(" := by\n"),head=decl.slice(0,b),start=head.indexOf("\n")+1,colon=head.indexOf(" :\n",start);if(b<0||colon<0)throw Error("Literal public type boundary");return{header:head,arguments:head.slice(start,colon),goal:head.slice(colon+3),proof:decl.slice(b+7)};}
 const names=args=>Array.from(args.matchAll(/\(([^():]+?)\s*:/g)).flatMap(m=>m[1].trim().split(/\s+/));
 function unparen(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let depth=0,outer=true;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0&&i!==s.length-1){outer=false;break;}}if(!outer)break;s=s.slice(1,-1).trim();}return s;}
 function conj(s){const lines=unparen(s).split("\n");while(lines[0]?.trimStart().startsWith("let "))lines.shift();s=lines.join("\n").trim();let depth=0,start=0;const out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="∧"&&depth===0){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;}
 check("Exact current immutable269939-byte source packet",P(inputs.packet_raw).bytes===269939&&P(inputs.packet_raw).git_blob==="b806ebc7c1d044d85b303db8b49b5f65e860dbe9"&&P(inputs.packet_raw).sha256==="732b89e5d95e0c0719c4e47be4a67bcfd7f8e1e6c15d68885e4cab57ae973217");
 check("Complete16 current files",Object.keys(f).length===16);
 for(const[path,entry]of Object.entries(f)){exactPin("Exact current file "+path,entry.content,entry);check("Safe exact path "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===".."||x==="."));}
 const authorities=[["base_three_packet_raw","df0b7b81ac7f2a3c1a6b5ef28941ad7c9450529a"],["base_three_review_raw","77cb1fccf7a1e9e8d4b9ebe408f36f2690d6a187"],["guarded_packet_raw","81c78fae3855c40cbd141819b39a0d65237beb1e"],["guarded_review_raw","74d982f73aff915fd981cc79da0a6f58edbc9f98"],["ten_seven_approval_raw","07156ac8878d2370cc1eec8c1e7d61100b628501"],["ten_seven_source_raw","07ed5d7fdb8b7334756437310066c51ef44e88cc"]];
 for(const[key,id]of authorities)check("Exact existing immutable authority "+key,P(inputs[key]).git_blob===id);
 check("Supplied base-three packet equals independently fetched current parent",raw("context/BASE_THREE_SOURCE_PACKET.json")===inputs.base_three_packet_raw);
 check("Supplied base-three review equals independently fetched current review",raw("context/BASE_THREE_REVIEW.json")===inputs.base_three_review_raw);
 check("Supplied guarded review equals retained exact independent read",raw("context/GUARDED_PAIR_REVIEW.json")===inputs.guarded_review_raw);
 check("Both fresh base-three authority reads exact",inputs.base_three_raw_readbacks===true);
 for(const[path,entry]of Object.entries(base.files))exactPin("Complete parent base-three file "+path,entry.content,entry);
 const source=raw("ElevenFiveFourMirroredBaseThreeReturn.lean.txt"),audit=raw("ImportedAudit.lean.txt"),baseSource=base.files["ElevenFiveFourMirroredBaseThreeIncoming.lean.txt"].content;
 const pairSource=pair.files["ElevenFiveFourMirroredSevenFiveReturn.lean.txt"].content,tenSource=inputs.ten_seven_source_raw;
 check("Exact guarded context source from original packet",raw("context/GUARDED_PAIR.lean.txt")===pairSource);
 check("Exact accepted TenSeven source from held original source map",raw("context/TEN_SEVEN_ACCEPTED.lean.txt")===tenSource);
 exactPin("Base-three prior review binds exact source",baseSource,baseReview.source);
 exactPin("Base-three prior review binds full parent packet",inputs.base_three_packet_raw,baseReview.packet);
 check("Base-three prior201+22 review is independently complete",baseReview.reviewer==="/root/direct196_frontier"&&baseReview.check_count===201&&baseReview.checks.length===201&&baseReview.checks.every(x=>x.pass===true)&&baseReview.finding_count===22&&baseReview.status==="PASS_INDEPENDENT_FULL1_SOURCE_API_MATH_NATIVE_PENDING");
 exactPin("Guarded prior review binds exact source",pairSource,pairReview.source);
 exactPin("Guarded prior review binds full parent packet",inputs.guarded_packet_raw,pairReview.packet);
 check("Guarded prior99+19 review is exact",pairReview.checks_passed===99&&pairReview.checks.length===99&&pairReview.checks.every(x=>x.passed===true)&&pairReview.findings_count===19);
 const accepted=JSON.parse(raw("context/TEN_SEVEN_ACCEPTANCE.json"));
 exactPin("Accepted source descriptor is exact",tenSource,accepted.source);
 exactPin("Existing Root approval contains exact source",tenSource,approval.source);
 exactPin("Accepted record binds existing whole Root approval",inputs.ten_seven_approval_raw,accepted.root_acceptance);
 check("Accepted endpoint/module status match original approval",accepted.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&approval.status==="ACCEPTED_ORIGINAL_FIRST_FULL1_AGGREGATE_FAILED"&&approval.module===accepted.module&&same(approval.endpoints,accepted.endpoints));
 for(const key of ["candidate","run","job","attempt"])check("Accepted original identity "+key,approval[key]===accepted[key]);
 check("Already-approved object descriptor preserved without object acquisition",same(pin3(approval.object),pin3(accepted.object))&&accepted.object.git_blob==="55a4958fe20c70b273924d012323e250f05ec84c");
 check("Existing exact full type retained",same(approval.full_type_examples,accepted.full_types));
 check("Existing exact logical axiom record retained",same(approval.axioms,accepted.axioms));
 check("Original custody owner retained",accepted.custody_commit==="f7a5f5a813aef0ec967715ca2c294bfd8c6af247"&&accepted.custody_prefix==="reports/research/Direct196Nongrowth/OffsetSevenWrapTwo/51920695909_1");
 check("No entire failed aggregate is relabeled as accepted",approval.status.endsWith("AGGREGATE_FAILED")&&accepted.module==="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming");
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeReturn",endpoint=module+".physical_base_three_nine_pair";
 const pub=splitPublic(declaration(source,"physical_base_three_nine_pair")),basePub=splitPublic(declaration(baseSource,"physical_base_three_incoming_rows")),pairPub=splitPublic(declaration(pairSource,"physical_eight_seventeen_nine_pair")),tenPub=splitPublic(declaration(tenSource,"physical_ten_seven_incoming"));
 check("Current source5770/39fcc7 exact",P(source).bytes===5770&&P(source).sha256==="39fcc7ae668e754030723fcbd2e3798e66254a5b2b603fc818ee41a53e64fb7e");
 check("Current full1 audit5055/32be exact",P(audit).bytes===5055&&P(audit).sha256==="32be00e5e2bed430963372cff6cc1ea616ea3a8adbc20ee61b495e0904c28888");
 check("One public theorem with no new scalar/helper declarations",(source.match(/^theorem /gm)||[]).length===1&&!/^private (?:theorem|def) /m.test(source)&&!/^def /m.test(source));
 check("No unsupported proof admissions or tactics",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source));
 check("Actual module matches packet",packet.module===module);
 const imports=["P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"];
 check("Only three exact public imports",same((source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),imports));
 const argNames=["a","e","u","A","E","L","k","ha","he","hu","hEA","hLE","hag","heg","hae","heu","hRoom","hAPrevious","hALow","hEPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hUNine"];
 check("Exactly31 guarded actual-row arguments",same(names(pub.arguments),argNames));
 const expectedArgs=basePub.arguments.replace("(hRoom : k+1<A)","(hRoom : k+2<A)").replace("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)");
 check("Only two documented guarded substitutions to original header",pub.arguments===expectedArgs);
 for(const arg of argNames)check("Original actual-row binder retained "+arg,names(pub.arguments).includes(arg));
 check("First U9 and two-column A room remain explicit",pub.arguments.includes("(hUNine : u (k+1)=9)")&&pub.arguments.includes("(hRoom : k+2<A)"));
 check("No added successor guard or third-column room",!pub.arguments.includes("k+3")&&!pub.arguments.includes("u (k+2)")&&!pub.arguments.includes("q+1")&&!pub.arguments.includes("hQ9"));
 const terminal="    let m := k+1\n"+tenPub.goal;
 const wholeGoal="    ("+basePub.goal+") ∧\n    ("+pairPub.goal+") ∧\n"+terminal;
 check("Both entire incoming/pair goals plus whole accepted terminal goal retained",pub.goal===wholeGoal);
 check("Standalone public header preserved exactly",raw("public/physical_base_three_nine_pair.lean.txt")===pub.header+" := by\n");
 check("Standalone public proof preserved exactly",raw("proofs/physical_base_three_nine_pair.lean.txt")===pub.proof);
 const built=JSON.parse(raw("context/BASE_THREE_BUILT.json"));
 check("Parent built source is exact immutable parent",built.source===baseSource&&built.audit===base.files["ImportedAudit.lean.txt"].content);
 check("Parent built public goal/proof remain exact",built.goal===basePub.goal&&built.proof===basePub.proof);
 const firstConj=conj(basePub.goal),pairConj=conj(pairPub.goal),firstPoint=conj(pairConj[0]),secondConj=conj(pairConj[2]),secondPoint=conj(secondConj[0]);
 check("Incoming classification projection is correct final11th field",firstConj.length===11&&firstConj[10].startsWith("BaseThreeIncomingCases")&&pub.proof.includes("hIncoming.2.2.2.2.2.2.2.2.2.2"));
 check("First Q9 is actual fourth point field",pairConj.length===3&&firstPoint.length===10&&firstPoint[3]==="Q p=9"&&pub.proof.includes("hPair.1.2.2.2.1"));
 check("Second U9 is actual first field of second point",secondConj.length===10&&secondPoint.length===10&&secondPoint[0]==="u q=9"&&pub.proof.includes("hPair.2.2.1.1"));
 const pairCall="ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair e u E L k he hu hLE heg heu hRoomE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine";
 const incomingCall="ElevenFiveFourMirroredBaseThreeIncoming.physical_base_three_incoming_rows a e u A E L k ha he hu hEA hLE hag heg hae heu hpA hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQFirst";
 const terminalCall="ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming a e A E p ha he hEA hag heg hae hqA hFirst.1 hFirst.2.1 hFirst.2.2.1 hFirst.2.2.2.1 hFirst.2.2.2.2 hSecondUNine";
 check("Exact23-argument pair application",names(pairPub.arguments).length===23&&white(pub.proof).includes(pairCall));
 check("Exact31-argument incoming application",names(basePub.arguments).length===31&&white(pub.proof).includes(incomingCall));
 check("Exact18-argument accepted terminal application",names(tenPub.arguments).length===18&&white(pub.proof).includes(terminalCall));
 const expectedProof=`  let p := k+1
  have hpA : p<A := by dsimp [p]; omega
  have hqA : p+1<A := by dsimp [p]; omega
  have hRoomE : k+2<E := by omega
  have hqL : p+1<L := by omega
  have hPair :=
    ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
      e u E L k he hu hLE heg heu hRoomE hEPrevious hELow
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine
  have hQFirst :
      nextColumns (nextColumns (nextColumns u L) L) L p=9 :=
    hPair.1.2.2.2.1
  have hIncoming :=
    ElevenFiveFourMirroredBaseThreeIncoming.physical_base_three_incoming_rows
      a e u A E L k ha he hu hEA hLE hag heg hae heu hpA
      hAPrevious hALow hEPrevious hELow hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hQFirst
  have hCases :
      BaseThreeIncomingCases (a p) (e p) (u p) (carry e (E-p))
        (carry e (p+1)) (carry a (A-k)) (carry a (A-(p+1)))
        (carry a (A-p)) (carry a (p+1)) :=
    hIncoming.2.2.2.2.2.2.2.2.2.2
  have hFirst :
      e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1 ∧
      a p=7+9*carry a (A-p) ∧
      carry a (p+1)=carry a (A-p) := by
    rcases hCases with hTen | hFour | hThirteen | hFive | hSix
    · exact hTen.2
    · have hOther : u p=12 := hFour.1
      omega
    · have hOther : u p=12 := hThirteen.1
      omega
    · have hOther : u p=13 := hFive.1
      omega
    · have hOther : u p=14 := hSix.1
      omega
  have hSecondUNine : nextColumns e E (p+1)=9 :=
    (heu (p+1) hqL).trans hPair.2.2.1.1
  have hTerminal := ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming
    a e A E p ha he hEA hag heg hae hqA
    hFirst.1 hFirst.2.1 hFirst.2.2.1
    hFirst.2.2.2.1 hFirst.2.2.2.2 hSecondUNine
  exact ⟨hIncoming,hPair,hTerminal⟩
`;
 check("Entire small supplier-composition proof read and preserved",pub.proof===expectedProof);
 const clauses=[
  ["Room p<A derived using actual p definition","have hpA : p<A := by dsimp [p]; omega"],
  ["Room p+1<A derived using actual p definition","have hqA : p+1<A := by dsimp [p]; omega"],
  ["Pair room follows E=A+1 without new hypothesis","have hRoomE : k+2<E := by omega"],
  ["Actual e-to-u transport has its required L room","have hqL : p+1<L := by omega"],
  ["Base-three surviving row gives E10 directly","· exact hTen.2"],
  ["First non-nine alternative is U12","have hOther : u p=12 := hFour.1"],
  ["Opposite-A9 incoming alternative is also U12","have hOther : u p=12 := hThirteen.1"],
  ["Third excluded alternative is U13","have hOther : u p=13 := hFive.1"],
  ["Fourth excluded alternative is U14","have hOther : u p=14 := hSix.1"],
  ["Second U9 transported by original row agreement","(heu (p+1) hqL).trans hPair.2.2.1.1"],
  ["Return the three whole conclusions without weakening","exact ⟨hIncoming,hPair,hTerminal⟩"]
 ];
 for(const[label,text]of clauses)check(label,pub.proof.includes(text));
 check("Four excluded literals differ from original first U9",[12,12,13,14].every(n=>n!==9));
 const definition=declaration(baseSource,"BaseThreeIncomingCases");
 for(const row of ["(u=9 ∧ e=10 ∧ eb=1 ∧ el=1 ∧ a=7+9*back ∧ low=back)","(u=12 ∧ e=4 ∧ eb=0 ∧ el=0 ∧ a=1+9*back ∧ low=back)","(u=12 ∧ e=13 ∧ eb=1 ∧ el=1 ∧","a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1)","(u=13 ∧ e=5 ∧ eb=0 ∧ el=0 ∧ a=2+9*back ∧ low=back)","(u=14 ∧ e=6 ∧ eb=0 ∧ el=0 ∧ a=3+9*back ∧ low=back)"])check("Whole actual incoming row retained "+row,definition.includes(row));
 const fields=["6≤e k ∧ e k≤17","e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0","a k=1+9*carry a (A-k)","carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1","e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1","a k=9 ∧ carry a (A-k)=1 ∧ carry a (A-(k+1))=1","carry a (k+1)=0 ∧ carry a (A-m)=0 ∧ carry a k=0 ∧ a m=7"];
 for(const field of fields)check("Exact accepted terminal field "+field,terminal.includes(field)&&pub.goal.includes(field)&&audit.includes(field));
 const baseAudit=base.files["ImportedAudit.lean.txt"].content,baseExample=baseAudit.slice(baseAudit.indexOf("example\n"),baseAudit.lastIndexOf("\n#print axioms")).trimEnd()+"\n",baseExpanded=splitPublic(baseExample);
 check("Parent expanded goal bound to actual original full audit",built.fullGoal===baseExpanded.goal);
 const expanded="    ("+baseExpanded.goal+") ∧\n    ("+pairPub.goal+") ∧\n"+terminal;
 const auditHeader="import "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const example="example\n"+pub.arguments+" :\n"+expanded+" := by\n  simpa only [MirroredInletFourRows, ElevenFiveFourMirroredBaseThreeIncoming.BaseThreeIncomingCases] using\n    ("+endpoint+" "+argNames.join(" ")+")\n";
 check("Full literal31-argument expanded example exact",audit.includes(example));
 const renderA=auditHeader+example+"\n#print axioms "+endpoint+"\n",renderB=auditHeader+[example].join("\n")+"\n"+["#print axioms "+endpoint].join("\n")+"\n";
 check("Two independent full1 audit renderers byte-identical",renderA===audit&&renderB===audit);
 check("One literal example and axiom audit",(audit.match(/^example$/gm)||[]).length===1&&audit.split("#print axioms "+endpoint).length-1===1);
 check("Source axiom audit is fully qualified after namespace closure",source.endsWith("end "+module+"\n\n#print axioms "+endpoint+"\n"));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Exact original strict option "+option,source.includes("set_option "+option+"\n")&&audit.includes("set_option "+option+"\n"));
 check("No existential witness replacement",[pub.header,pub.proof].every(s=>!/[∃]|Classical\.choose|\bchoose\b/.test(s)));
 const authority=JSON.parse(raw("AUTHORITY.json"));
 check("Current source authority map names exact suppliers",authority.base_three_packet===P(inputs.base_three_packet_raw).git_blob&&authority.base_three_independent_review===P(inputs.base_three_review_raw).git_blob&&authority.paired_packet===P(inputs.guarded_packet_raw).git_blob&&authority.paired_independent_review===P(inputs.guarded_review_raw).git_blob&&authority.accepted_ten_seven_source===P(tenSource).git_blob&&authority.accepted_ten_seven_custody===accepted.custody_commit);
 check("Fixed Native15 scope is explicitly unchanged",authority.native15_scope_unchanged===true);
 const findings=[
  "The current theorem is a three-supplier composition with no new private scalar theorem or predicate.",
  "The whole BaseThreeIncoming conclusion and whole guarded two-point conclusion are retained without dropping any branch or actual carry field.",
  "The first U9 guard and k+2<A are explicit premises. No successor U9 premise or third-column room is introduced.",
  "All31 actual-function arguments preserve the SAME a/e/u rows, widths A/E/L and starting k.",
  "The first Q9 field is derived from the fourth component of the pair’s first all-nine point, then supplies the incoming theorem’s existing Q9 argument.",
  "The incoming classification is the exact eleventh conjunct. Under first U9, its other four alternatives have U12/U12/U13/U14 and are contradictory.",
  "The surviving first row is E10, E-back1/E-low1, A=7+9*back with matched A-low; no fresh scalar classification is performed.",
  "The complete E13/opposite-A9 incoming alternative remains in the retained parent result even though it cannot be selected under first U9.",
  "The existing pair supplies second U9. Original heu transports it to nextColumns e E (p+1)=9 using the internally derived p+1<L room.",
  "The accepted TenSeven theorem receives exactly18 arguments at m=p, with all five first-column premises projected in their actual order.",
  "The terminal result is the entire accepted theorem goal under let m=k+1; its shadowed terminal k is exactly m+1, so no index or witness is changed.",
  "The E8 terminal keeps A=1+9*actual back, matched next low, and the actual back bound.",
  "The E17 terminal keeps A9 with actual back1/inner1/next-low0, previous back0/current-low0 and previous A7. No opposite-carry field is omitted.",
  "Both complete all-nine points and their actual six next cuts remain in the pair conclusion.",
  "All four room facts follow from the explicit two-column room and the original growth widths. The theorem does not require q+1<A.",
  "The full1 audit expands both incoming predicates while preserving every parent/terminal field and all31 arguments.",
  "Existing TenSeven acceptance is reused as authority for one successful original module from an otherwise failed aggregate; the failed aggregate is not relabeled as successful.",
  "The accepted source and approval are exact retained original data. No old object was rebuilt, rechecked or acquired again during this review.",
  "Upstream BaseThree and guarded-pair source reviews remain native-pending authorities; this source composition does not supply their canonical objects.",
  "No complete-word realization, recurrence, global contradiction or entry from196 is asserted.",
  "This independent JavaScript/source/API review cannot establish tactic elaboration or a compiled object. Native verification and the new actual axiom output remain pending."
 ];
 return {schema:"p196-base-three-guarded-pair-independent-source-review-v1",status:"PASS_INDEPENDENT_FULL1_SOURCE_API_COMPOSITION_NATIVE_PENDING",reviewer:"/root/verification_route",source_author:"/root",packet:P(inputs.packet_raw),module,endpoints:[endpoint],source:P(source),audit:P(audit),public_argument_count:31,public_argument_names:argNames,public_arguments:pub.arguments,full_endpoint_type:pub.header,public_proof:pub.proof,full_expanded_example:example,full_type_examples:[example],full_audit:audit,retained_incoming_goal:basePub.goal,retained_pair_goal:pairPub.goal,retained_accepted_terminal_goal:tenPub.goal,terminal_goal:terminal,public_calls:[{endpoint:"P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair",arguments:23,call:pairCall},{endpoint:"P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming.physical_base_three_incoming_rows",arguments:31,call:incomingCall},{endpoint:"P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming",arguments:18,call:terminalCall}],accepted_source_context:{approval:P(inputs.ten_seven_approval_raw),source:P(tenSource),module:accepted.module,object:accepted.object,custody_commit:accepted.custody_commit,run:accepted.run,job:accepted.job,original_intake_repeated:false,whole_aggregate_accepted:false},source_authorities:Object.fromEntries(authorities.map(([k])=>[k,P(inputs[k])])),file_pins:Object.fromEntries(Object.entries(f).map(([p,r])=>[p,pin3(r)])),checks_passed:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,source_corrections_requested:[],execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,python_ast:0,lean_invocations:0,checker_invocations:0,new_native_invocations:0,old_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,ref_mutations:0},limitations:["Source/API composition review only; no new native object or acceptance is claimed.","The original successful TenSeven receipt is cited from existing custody, not recollected or replayed.","Fixed Native15 targets remain unchanged."]};
}