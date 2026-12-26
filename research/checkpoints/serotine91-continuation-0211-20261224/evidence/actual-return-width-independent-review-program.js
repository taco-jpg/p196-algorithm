
const ROOT_OWNER="a3c66a9bb3190624e2317e8f4b10f965509b56f5";
const MODULE="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth";
const NAME="actual196_q_sixteen_five_nine_swapped_r_return_width";
const PM="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn";
const PN="actual196_q_sixteen_five_nine_swapped_r_five_return";
const pin=s=>{const b=V.utf8(s);return {bytes:b.length,sha256:V.sha256(b),git_blob:V.gitBlob(b)}};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const checks=[];function check(name,passed,evidence){const r={name,passed:!!passed};if(evidence!==undefined)r.evidence=evidence;checks.push(r);}
const squash=s=>s.replace(/\s+/g,"");
function decl(s,name){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b|^end |^#print axioms /gm)];const i=ms.findIndex(m=>m[1]===name);if(i<0||i+1>=ms.length)throw Error("Declaration "+name);return s.slice(ms[i].index,ms[i+1].index).trimEnd()+"\n";}
const type=(s,name)=>decl(s,name).split("theorem "+name)[1].replace(/^\n/,"").split(" := by\n")[0];
function norm(s){s=s.trim();for(;;){const old=s;if(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end===s.length-1)s=s.slice(1,-1).trim();}if(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();if(s===old)return s;}}
function splitTop(s,op="∧"){s=norm(s);if(op==="∧"&&/^[∀∃]/.test(s))throw Error("Quantified");let d=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(!d&&c===op)return[s.slice(0,i).trim(),s.slice(i+1).trim()];else if(!d&&op==="∧"&&c==="→")throw Error("Conditional");}throw Error("No outer conjunction");}
function flat(s){const r=[];for(;;){try{const[a,b]=splitTop(s);r.push(norm(a));s=b;}catch{return r.concat(norm(s));}}}
function strip(s){let out="",i=0,d=0;while(i<s.length){if(s.startsWith("/-",i)){d++;i+=2;}else if(d&&s.startsWith("-/",i)){d--;i+=2;}else if(d){if(s[i]==="\n")out+="\n";i++;}else if(s.startsWith("--",i)){const e=s.indexOf("\n",i);i=e<0?s.length:e;}else if(s[i]==='"'){i++;while(i<s.length){if(s[i]==="\\")i+=2;else if(s[i]==='"'){i++;break;}else i++;}out+='""';}else out+=s[i++];}if(d)throw Error("Unclosed comment");return out;}
const p=JSON.parse(snapshot.raw),f=p.files;
const pp=JSON.parse(snapshot.parentRaw),mp=JSON.parse(snapshot.modifiedRaw);
const source=f["ElevenSixFourteenQSixteenFiveNineSwappedRReturnWidth.lean.txt"];
const audit=f["ImportedAudit.lean.txt"],meta=JSON.parse(f["ENDPOINTS.json"]),con=JSON.parse(f["CONSTRUCTION.json"]),prov=JSON.parse(f["PROVENANCE.json"]);
const proof=f["PUBLIC_PROOF.lean.txt"],helpers=f["ARITHMETIC_HELPERS.lean.txt"],parent=f["context/ActualFiveReturn.lean.txt"];
const pm=JSON.parse(f["context/ActualFiveReturn.ENDPOINTS.json"]),pc=JSON.parse(f["context/ActualFiveReturn.CONSTRUCTION.json"]);
const parentReview=f["context/ActualFiveReturn.support_source_review.json"];
check("Complete independently fetched immutable nineteen-file packet",same(pin(snapshot.raw),{bytes:1282871,sha256:"fa776f207134ae8b7116b7895e3f558e5b60e69822c37b029f373f5870e1b03f",git_blob:"8164683e1cae879062038f2d06c4e57d4cd2192a"}));
check("Nineteen payload bodies and exact pin set",Object.keys(f).length===19&&p.file_count===19&&same(Object.keys(f).sort(),Object.keys(p.pins).sort()));
for(const[name,s]of Object.entries(f))check("Complete payload identity: "+name,same(pin(s),p.pins[name]),pin(s));
const sourcePin={bytes:34428,sha256:"3aee35875f7cc9a139d7ff3beca84b580c63a5d03ed9392fac7662e5b80574e9",git_blob:"810920209f9b0039355806493e6fe9b01bc4bc5e"};
const auditPin={bytes:170126,sha256:"96b9529c7b548b8497b3fdf9a03c5943f5843058210d8c2af40877b0294762c3",git_blob:"18d41af8fe4e25027704d88495c354b71ce1984b"};
check("Exact full1 source identity",same(pin(source),sourcePin));check("Exact full1 audit identity",same(pin(audit),auditPin));
for(const[label,o]of [["packet",p],["metadata",meta],["construction",con],["provenance",prov]])check(label+" exact source/audit binding",same(o.source,sourcePin)&&same(o.audit,auditPin));
check("Exact independently fetched parent packet",same(pin(snapshot.parentRaw),{bytes:1102282,sha256:"6e5575bf22f853b4c9a237ac0c6bfe081abe8af23e8e5d594ef30a302535d253",git_blob:"a0b636bf23a2a86761664d2652c198acb72abc7c"}));
for(const[a,b]of [["ActualFiveReturn.lean.txt","ElevenSixFourteenQSixteenFiveNineSwappedRFiveReturn.lean.txt"],["ActualFiveReturn.ENDPOINTS.json","ENDPOINTS.json"],["ActualFiveReturn.ImportedAudit.lean.txt","ImportedAudit.lean.txt"],["ActualFiveReturn.CONSTRUCTION.json","CONSTRUCTION.json"]])check("Complete parent context exact: "+a,f["context/"+a]===pp.files[b]);
check("Raw independent parent PASS165+16 preserved",same(pin(parentReview),{bytes:42620,sha256:"c866185f6f4176276df271998a76ad8a124ed3f853ba620a79103cbfa1c70545",git_blob:"e6ffb705f646ea787e420487a1d51515052f3875"}));
check("Provenance binds exact parent source audit and review",same(prov.dependencies[0].source,pin(parent))&&same(prov.dependencies[0].audit,pin(f["context/ActualFiveReturn.ImportedAudit.lean.txt"]))&&prov.dependencies[0].independent_review.sha256===pin(parentReview).sha256);
const parentType=type(parent,PN),[args,parentGoal]=parentType.split(" :\n");
const currentType=type(source,NAME),[currentArgs,currentGoal]=currentType.split(" :\n");
const ep=pm.type_examples[0].replace(/^example\n/,"").split(" := by\n")[0],[eArgs,eParent]=ep.split(" :\n");
const extra=f["NEW_CONSEQUENCE.lean.txt"].trimEnd(),oldInner=pc.new_piece,oldEInner=pc.expanded_new_piece;
const newInner=oldInner.slice(0,-1)+" ∧\n"+extra+")",newEInner=oldEInner.slice(0,-1)+" ∧\n"+extra+")";
const added=pc.added_conclusion.slice(0,-oldInner.length)+newInner,eAdded=pc.expanded_added_conclusion.slice(0,-oldEInner.length)+newEInner;
const goal="    (\n"+parentGoal+"\n    ) ∧ (\n"+added+"\n    )",eGoal="    (\n"+eParent+"\n    ) ∧ (\n"+eAdded+"\n    )";
check("All original public arguments byte-exact",currentArgs===args&&args===eArgs&&args===con.original_public_arguments,pin(args));
check("Stored complete parent type exact",f["PARENT_PUBLIC_TYPE.lean.txt"]===parentType+"\n");
check("Parent construction exactly reproduces its entire public conclusion",parentGoal==="    (\n"+pc.retained_parent_goal+"\n    ) ∧ (\n"+pc.added_conclusion+"\n    )");
check("Parent old selected-n field is literal final suffix",pc.added_conclusion.endsWith(oldInner)&&oldInner.endsWith(")"));
check("Parent expanded selected-n field is literal final suffix",pc.expanded_added_conclusion.endsWith(oldEInner)&&oldEInner.endsWith(")"));
check("Entire actual parent is unchanged first conjunct",currentGoal===goal&&con.retained_parent_goal===parentGoal);
check("Entire expanded parent is unchanged first audit conjunct",con.retained_expanded_parent_goal===eParent);
check("Only the final selected-n conjunction is extended",added===pc.added_conclusion.slice(0,-1)+" ∧\n"+extra+")");
check("Complete added conclusion independently reconstructed",added===con.added_conclusion&&added===f["ADDED_CONCLUSION.lean.txt"].trimEnd());
check("All old selected-n fields retained with new implication",newInner===con.new_piece);
check("All expanded old selected-n fields retained",newEInner===con.expanded_new_piece);
check("Expanded selected conclusion exact",eAdded===con.expanded_added_conclusion);
check("Only existing U5 and following-Q9 guards precede new arithmetic",extra.startsWith("            (u (((x+2)+n)+1)=5 →\n              Q ((((x+2)+n)+1)+1)=9 →")&&extra.split("→").length===3);
check("Exact five new arithmetic conjuncts",squash(extra.split("→")[2])===squash("40+2*r+2*n≤L ∧ 2*x+2*n+14≤L ∧ r%2=0 ∧ n%2=0 ∧ (((((x+2)+n)+1)+1)+1)%2=0)"));
check("No new public arithmetic or branch hypothesis",!["hFive","hFollowingQ","hReturn","hrEven","hnEven","hxr"].some(x=>args.includes(x)));
check("All existing actual Q/U guards unchanged",squash(added.split("∀ (f a e")[0])===squash(pc.added_conclusion.split("∀ (f a e")[0]));
for(const[s,n]of [["Canonical (orbit 196 (t-3)) f F",1],["Canonical (orbit 196 (t-2)) a A",1],["Canonical (orbit 196 (t-1)) e E",1]])check("Same caller-supplied canonical row: "+s,added.split(s).length-1===n);
const opens=pm.audit_header.slice(pm.audit_header.indexOf("\n")+1);
const prelude="import "+PM+"\n\n/-! SAME selected conditional return: exact width and parity consequence.\nEvery original branch, x/r/n field, and full returned state remains retained. -/\nnamespace "+MODULE+"\n"+opens;
const header="theorem "+NAME+"\n"+args+" :\n"+goal+" := by\n",footer="\n#print axioms "+NAME+"\n\nend "+MODULE+"\n";
check("Whole source independently assembled",source===prelude+helpers+header+proof+footer);
check("All author source sections equal independent reconstruction",same(con.source_sections,[prelude,helpers,header,proof,footer]));
check("Exactly one stated public endpoint",same([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[NAME])&&same(meta.endpoints,[MODULE+"."+NAME]));
const helperNames=["uniform_phase_eq","phase_pair","phase_four_even","phase_five_even","return_width","return_parity"];
check("Exactly the six isolated Nat helpers",same([...source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),helperNames));
for(const name of helperNames)check("Helper fragment exact in complete source: "+name,decl(source,name)===decl(helpers+"\nend Review\n",name));
check("Independently fetched complete modified-state packet",same(pin(snapshot.modifiedRaw),{bytes:912831,sha256:"a63938110cdc4c653a22409488508a827600b178d2a728b273e7288053473934",git_blob:"dbd24bf362de0f3a33443e4ab8bbd1a3d4d37aa3"}));
const modified=mp.files["ElevenSixFourteenSwappedRNineRun.lean.txt"],uniform=mp.files["context/UniformNineRun.lean.txt"],generic=pp.files["context/GenericFiveReturn.lean.txt"];
check("Exact reviewed modified full3 source",pin(modified).bytes===51722&&pin(modified).sha256==="b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446");
check("Exact original uniform source context",pin(uniform).bytes===19288&&pin(uniform).sha256==="b7061b76884f419d0beb6193a55475b2ebc5e37d596f033ceb4a78586c15f921");
const up=decl(uniform,"alternatingPhase"),mpd=decl(modified,"alternatingPhase");
check("Identical original and modified phase recursions",squash(up)===squash(mpd)&&squash(up)===squash("def alternatingPhase (k : Nat) : Nat → Nat\n  | 0 => k\n  | n+1 => 9-alternatingPhase k n\n"));
const eq=decl(source,"uniform_phase_eq"),pair=decl(source,"phase_pair");
check("First induction exact base and successor congruence",eq.includes("induction n with\n  | zero => rfl")&&eq.includes("exact congrArg (fun z : Nat => 9-z) ih")&&eq.split("induction").length===2);
check("Even parity branch retains both phase values",pair.includes("(n%2=0 ∧ ElevenSixFourteenSwappedRNineRun.alternatingPhase 4 n=4 ∧\n      ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n=5)"));
check("Odd parity branch retains both phase values",pair.includes("(n%2=1 ∧ ElevenSixFourteenSwappedRNineRun.alternatingPhase 4 n=5 ∧\n      ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n=4)"));
check("Second induction exact base",pair.includes("| zero => exact Or.inl ⟨rfl,rfl,rfl⟩"));
check("Both successor branches swap both phases",pair.includes("· refine Or.inr ⟨?_,?_,?_⟩")&&pair.includes("· refine Or.inl ⟨?_,?_,?_⟩")&&pair.split("congrArg (fun z : Nat => 9-z)").length===5&&pair.split("· omega").length===3);
check("Closed Nat phase reductions exact",9-4===5&&9-5===4);
check("Only two stated inductions",helpers.split("induction n with").length===3&&!proof.includes("induction "));
for(const[name,field,alias]of [["phase_four_even","hOdd.2.1","hFive"],["phase_five_even","hOdd.2.2","hFour"]]){const h=decl(source,name);check(name+" uses even branch or incompatible odd phase",h.includes("rcases phase_pair n with hEven | hOdd")&&h.includes("exact hEven.1")&&h.includes("have "+alias+" := "+field));}
check("Width helper exact minimal statement",type(source,"return_width")===" (A E L x r n : Nat)\n    (hxr : x=13+r) (hEA : E=A+1) (hLE : L=E+1)\n    (hm : (((((x+2)+n)+1)+1)+1)<A/2) :\n    40+2*r+2*n≤L ∧ 2*x+2*n+14≤L");
check("Parity helper exact minimal statement",type(source,"return_parity")===" (x r n : Nat)\n    (hxr : x=13+r) (hr : r%2=0) (hn : n%2=0) :\n    (((((x+2)+n)+1)+1)+1)%2=0");
check("New helper block has no physical or orbit premise",!/carry |Admissible|Canonical|nextColumns|orbit|Palindrome/.test(helpers));
const point=decl(modified,"SwappedRPoint"),five=decl(modified,"FiveIncomingProfile"),returned=decl(generic,"FiveNineReturnProfile");
const pf=flat(point.split(": Prop :=\n")[1]),ff=flat(five.split(": Prop :=\n")[1]),rf=flat(returned.split(": Prop :=\n")[1]);
check("Exact eight point fields",pf.length===8,pf);
check("Seventh field is same-index U5 incoming implication",squash(pf[6])===squash("u (i+1)=5 → FiveIncomingProfile a e A E i k"));
check("First incoming-five field fixes actual phase",squash(ff[0])==="k=5");
check("Returned m is exactly i plus three",returned.includes("let m := ((i+1)+1)+1"));
check("First return component is strict half-width",squash(rf[0])==="m<A/2");
check("Full original phase4 return remains",returned.includes("NineRunState a e u A E L m 4"));
check("Parent called once with unchanged caller block",proof.split(PN).length===2&&proof.includes("t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"));
check("Complete parent returned immediately",proof.includes("refine ⟨hparent,?_⟩"));
check("Canonical rows introduced after original guards",proof.includes("intro h16 hU10 hQ11 f a e F A E hf ha he"));
for(const s of ["change Q 5=16 at h16","change u 10=5 at hU10","change Q 11=9 at hQ11"])check("Explicit actual alias: "+s,proof.includes(s));
check("Same x/r selected exactly once",proof.split("hparent.2 h16 hU10 hQ11 f a e F A E hf ha he").length===2&&proof.split("obtain ⟨hL30,x,r,").length===2);
const outer="hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles,\n    hEA,hLE,hroomA,hroomE,hroomL,hQPorts,hQProfile,hAfter,hNo,hNext,hSecondGap,hNoSecond";
check("Every previous x/r field returned unchanged",proof.includes("obtain ⟨"+outer+",hRun⟩")&&proof.includes("refine ⟨"+outer+",?_⟩"));
check("Existing next-Q9 and U13 guards retained",proof.includes("intro hQNextNine hThirteen")&&proof.split("hRun hQNextNine hThirteen").length===2);
const inner="hEightSeed,hPhaseFour,hFA,hfg,hag,heg,hfa,hae,heu,hFrame,\n    n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned";
check("Same n and entire previous finite return tuple",proof.includes("obtain ⟨"+inner+"⟩")&&proof.includes("refine ⟨"+inner+",?_⟩"));
check("New proof only inside old U5/following-Q9 arm",proof.includes("intro hFive hFollowingQ\n  have hReturn := hReturned hFive hFollowingQ"));
check("Same return room exact let-index normalization",proof.includes("have hm := hReturn.1\n  change (((((x+2)+n)+1)+1)+1)<A/2 at hm"));
check("Width helper consumes same index and actual widths",proof.includes("return_width A E L x r n hxr hEA hLE hm"));
check("Original phase transported in correct direction",proof.includes("(uniform_phase_eq 4 r).symm.trans hPhaseFour"));
check("r parity derives from retained original phase4",proof.includes("have hrEven := phase_four_even r hOriginalPhase"));
check("Retained modified point instantiated at selected n",proof.includes("have hPoint := hPoints n (Nat.le_refl n)"));
check("Exact eight-field point destructuring",proof.includes("⟨_hStep,_hPorts,_hProfile,_hLower,_hUpper,_hFourProfile,hIncomingFive,_hNine⟩"));
check("Same U5 gives modified phase5 and n parity",proof.includes("have hFiveProfile := hIncomingFive hFive\n  have hnEven := phase_five_even n hFiveProfile.1"));
check("Returned parity consumes same x/r/n",proof.includes("return_parity x r n hxr hrEven hnEven"));
check("Final five fields in exact statement order",proof.trimEnd().endsWith("exact ⟨hWidth.1,hWidth.2,hrEven,hnEven,hmEven⟩"));
check("No replacement row or exit selection",!/\bchoose\b|Classical\.choose|canonical_exists|representation_next/.test(proof));
check("No new broad proof automation in public wrapper",!/omega|simp|subst/.test(proof));
check("Phase namespaces remain unambiguous",opens.includes("open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun\n")&&!opens.includes("open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun"));
check("Old odd terminal and three F families retained",newInner.includes("OddCenterExitProfile")&&newEInner.split("f (i-1)=").length===4);
check("No claimed contradiction to prior no-second-return",!helpers.includes("NoSecondReturn")&&!type(source,"return_width").includes("False"));
const example="example\n"+args+" :\n"+eGoal+" := by\n  exact "+MODULE+"."+NAME+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
const ah="import "+MODULE+"\n"+opens;
check("Full expanded intended type reconstructed",same(meta.type_examples,[example]));
check("Sole exact direct parent import",same(meta.imports,[PM])&&same([...strip(source).matchAll(/^import (\S+)/gm)].map(m=>m[1]),[PM]));
check("Exact new audit header",meta.audit_header===ah);
check("Native full1 batched renderer exact",audit===ah+example+"\n#print axioms "+MODULE+"."+NAME+"\n");
check("Canonical trimmed renderer exact",audit===ah+example.trimEnd()+"\n\n#print axioms "+MODULE+"."+NAME+"\n");
check("One literal full example and axiom print",([...audit.matchAll(/^example$/gm)]).length===1&&same([...audit.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),[MODULE+"."+NAME]));
check("No inherited Prop abbreviation remains in expanded type",!/\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile|SwappedRFrame|SwappedRPoint|OddCenterExitProfile|FiveFollowingProfile|FiveNineReturnProfile)\b/.test(example));
check("Example exactly one terminal LF",example.endsWith("\n")&&!example.endsWith("\n\n"));
check("Audit layout remains batched",meta.audit_layout==="batched");
for(const[label,s]of [["source",source],["audit",audit]]){const t=strip(s);
check(label+" no placeholders or injected axioms",!/(?<![\w.'])(?:sorry|admit|native_decide)(?![\w'])|^\s*(?:private\s+)?axiom\s/m.test(t));
check(label+" no custom elaboration or runtime bypass",!/(?<![\w.'])(?:run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|@\[\s*extern|set_option\s+debug\./.test(t));
check(label+" exact strict options",same([...t.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
check(label+" balanced delimiters",[["(",")"],["[","]"],["{","}"]].every(([a,b])=>t.split(a).length===t.split(b).length));}
check("No scalar enumeration or native tactic",!/interval_cases|#eval|native_decide/.test(strip(source)));
check("Exact inherited source guard",f["lean_source.py"]===pp.files["lean_source.py"]);
const activity={compiler_processes:0,checker_processes:0,old_native_executions:0,assignment_searches:0,inverse_orbit_queries:0,ref_mutations:0,canonical_acceptance_claim:false};
check("Author packet remains source-only",Object.entries(activity).every(([k,v])=>p[k]===v));
check("Canonical-pending dependency preserved honestly",prov.dependencies[0].canonical_status==="PENDING");
const findings=[
["Entire parent","The complete prior actual conditional-return conclusion and expanded intended type are unchanged first conjuncts. All original actual caller parameters remain byte-exact."],
["Conditional scope","All new arithmetic is inside the existing Q5=16/U10=5/Q11=9, Q(x+1)=9, U(x+2)=13, selected-U5 and following-Q9 conclusion guards. No public premise is added."],
["Same witnesses","The wrapper selects the prior x/r and finite exit n once and returns them unchanged. It neither constructs new canonical rows nor substitutes another first exit."],
["Previous alternatives","Every old finite field, ordinary Q port, U4/U5 branch, odd-center Q1/F family, FiveFollowingProfile and FiveNineReturnProfile remains in its original order."],
["Exact returned index","FiveNineReturnProfile defines m=((i+1)+1)+1. With i=(x+2)+n, this is m=x+n+5; its first component is exactly m<A/2."],
["Floor arithmetic","For natural A, m<A/2 yields A/2>=m+1 and A>=2m+2. The retained E=A+1 and L=E+1 yield L>=2m+4."],
["Width constants","Substitution gives L>=2x+2n+14; the SAME hxr:x=13+r converts this to L>=40+2r+2n. These constants do not assume a new width bound."],
["Phase recursion identity","Original and modified alternatingPhase have identical Nat recursion. The first private induction establishes equality for arbitrary seed k and n without redefining either API."],
["Parity-pair induction","The second induction retains both seed phases: even n gives (phase4,phase5)=(4,5), odd n gives (5,4). Each successor flips the modulo-two class and both phase values."],
["Definitional subtraction","The four congrArg successor terms have definitionally equal right sides because Nat 9-4=5 and 9-5=4. No subtraction underflow is introduced."],
["Original r parity","The retained phase(4,r)=4 uses UniformNineRun. The equality bridge is reversed in the correct direction to the modified namespace, excluding the odd-r branch."],
["Selected modified point","hPoints n (Nat.le_refl n) is the SAME SwappedRPoint at i=(x+2)+n and phase(5,n). Its seventh conjunct is U(i+1)=5 -> FiveIncomingProfile at that same phase."],
["n parity","FiveIncomingProfile begins k=5. The retained U5 hypothesis gives phase(5,n)=5 and hence n even; no independent carry or coefficient witness is supplied."],
["Returned-index parity","x=13+r and m=x+n+5 imply m=18+r+n. With r and n even, the exact returned index m is even."],
["API and namespaces","The source opens the original phase namespace and qualifies every modified-phase occurrence. The eight-field point projection, first return component, and canonical caller interfaces agree with the exact reviewed dependency definitions."],
["No false return contradiction","NoSecondReturn excludes x+2; this return occurs at x+n+5, at least three columns later. The companion asserts width/parity, not a contradiction with that earlier exclusion."],
["Full1 audit","The 170126-byte audit independently reconstructs all inherited expanded Prop predicates plus the new Nat-only conjunctions. Native and trimmed canonical audit renderers both match every byte."],
["Verification boundary","This is static source/API/mathematical review only. The workspace disconnected before the local Python reviewer ran; the independent checks below actually ran in functions JavaScript against three complete immutable readbacks. No submitted program, compiler, checker, native proof, original reintake, assignment search, or ref mutation ran."]
].map(([topic,finding])=>({topic,finding}));
const failed=checks.filter(c=>!c.passed);
const context={modified_packet:pin(snapshot.modifiedRaw),modified_source:pin(modified),uniform_source:pin(uniform),generic_return_source:pin(generic),definitions:{"Original.alternatingPhase":up,"Modified.alternatingPhase":mpd,SwappedRPoint:point,FiveIncomingProfile:five,FiveNineReturnProfile:returned}};
return {schema:"p196-r91-independent-actual-return-width-source-review-v2",status:failed.length?"FAIL_STATIC_REVIEW":"PASS_INDEPENDENT_FULL1_SOURCE_API_MATHEMATICS",reviewer:"support_witness_lean",author:"direct196_frontier",source_owner:ROOT_OWNER,source_directory:"research/checkpoints/serotine91-actual-swapped-r-return-width-20261224",packet:pin(snapshot.raw),immutable_direct_readbacks:[pin(snapshot.raw),pin(snapshot.parentRaw),pin(snapshot.modifiedRaw)],module:MODULE,endpoint:MODULE+"."+NAME,source:sourcePin,audit:auditPin,metadata:pin(f["ENDPOINTS.json"]),prior_parent_review:pin(parentReview),api_context:context,check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,failed_checks:failed,source_changes_requested:[],source_edited:false,full_public_parameters:args,new_consequence:extra,method:"Independent functions JavaScript review over exact immutable decoded bytes; complete structural source/audit reconstruction, API projections, two-induction and Nat arithmetic analysis.",workspace_limitation:{observed:"exec-server transport closed; environment reconnecting",python_reviewer_written_but_not_executed:true,python_reviewer_pass_claim:false,submitted_generator_execution:false,independent_python_ast_execution_claim:false,completed_in_memory:true},...activity};
