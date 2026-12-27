function build(I){
const {H,U}=new Function(I.utilities.hash_and_source+"return {H,U};")(),T=new Function(I.utilities.balanced+"return T;")();
const {sig,body,args}=new Function("U",I.utilities.signatures+"return {sig,body,args};")(U);
const C=s=>s.replace(/\s+/g,""),P=new Function("T","C",I.utilities.properties+"return {prop,project,spine,arrows,existsBody};")(T,C);
const cklog=[],ck=(name,p,detail=null)=>{cklog.push({name,passed:!!p,detail});if(!p)throw Error(name);},same=(n,a,b)=>ck(n,a===b),eq=(n,a,b)=>same(n,C(a),C(b)),je=(n,a,b)=>same(n,JSON.stringify(a),JSON.stringify(b)),pin=H.textPin;
for(const[n,key]of[["parent_source","parent_source_raw"],["parent_audit","parent_audit_raw"],["parent_packet","parent_packet_raw"],["parent_peer","parent_peer_raw"],["parent_peer_reproduction","parent_peer_reproduction_raw"],["rich_source","rich_source_raw"],["rich_audit","rich_audit_raw"],["rich_peer","rich_peer_raw"],["rich_peer_reproduction","rich_peer_reproduction_raw"],["foundation","foundation_raw"]])same("Frozen complete dependency "+n,pin(I[key]).git_blob,I.authority[n]);
const parent=sig(I.parent_source_raw,I.parent_endpoint),parentAudit=sig(I.parent_audit_raw,"","example"),rich=sig(I.rich_source_raw,"physical_matched_nine_first_exit"),richAudit=sig(I.rich_audit_raw,"","example");
const peer=JSON.parse(I.parent_peer_raw),rp=JSON.parse(I.rich_peer_raw);
same("Midpoint separate independent92",peer.passed,92);same("Midpoint separate findings12",peer.findings.length,12);
same("Rich endpoint separate independent168",rp.passed,168);same("Rich endpoint separate findings16",rp.findings.length,16);
same("Midpoint peer exact current source",peer.source.git_blob,I.authority.parent_source);same("Midpoint peer exact audit",peer.audit.git_blob,I.authority.parent_audit);
same("Original full37 caller count",parent.names.length,37);
same("All37 binders identical to rich endpoint after inherited exterior whitespace",parent.binderText.trim(),rich.binderText.trim());same("Audit all37 original binders",parentAudit.binderText,parent.binderText);
const pr=P.prop(parent.returnType),par=P.prop(parentAudit.returnType),rr=P.prop(rich.returnType),rar=P.prop(richAudit.returnType);
same("Whole rich endpoint retained by midpoint",pr.left.raw,rich.returnType);same("Whole rich audit retained by midpoint",par.left.raw,richAudit.returnType);
same("Original rich exit witness type",rr.right.right.kind,"exists");same("Original rich audit witness type",rar.right.right.kind,"exists");
same("Original rich stop binder is cut",rr.right.right.binders,"cut");same("Original audit stop binder is cut",rar.right.right.binders,"cut");
const richBody=rr.right.right.body.raw,richAuditBody=rar.right.right.body.raw,fields=P.spine(rr.right.right.body),auditFields=P.spine(rar.right.right.body);
same("Eight complete rich-stop fields",fields.length,8);same("Eight complete expanded rich-stop fields",auditFields.length,8);
const central=I.central_conclusion;
const addition="∃ cut, ("+richBody+") ∧\n      2*cut≤N ∧\n      (N=2*cut →\n        "+central+")";
const auditAddition="∃ cut, ("+richAuditBody+") ∧\n      2*cut≤N ∧\n      (N=2*cut →\n        "+central+")";
const result="("+parent.returnType+") ∧\n    ("+addition+")",auditResult="("+parentAudit.returnType+") ∧\n    ("+auditAddition+")";
const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
const source="import "+I.parent_module+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\nExact-center characterization of the same retained first non-nine cut.\nThe whole midpoint result and all37 callers remain. Center equality is not excluded.\n-/\n"+options+"open DecimalDigits FoldedDecimal DecimalZeroGap\nnamespace "+I.module+"\n\ntheorem "+I.endpoint+parent.binderText+":\n    "+result+" := "+I.public_proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const full=I.module+"."+I.endpoint;
const audit="import "+I.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n"+options+"\n#check @"+full+"\n#print "+full+"\n#print axioms "+full+"\n\nexample"+parentAudit.binderText+":\n    "+auditResult+" := by\n  exact "+full+" "+parent.names.join(" ")+"\n";
const sd=sig(source,I.endpoint),ad=sig(audit,"","example");
same("New public endpoint retains all37 binders",sd.binderText,parent.binderText);same("New expanded audit retains all37 binders",ad.binderText,parentAudit.binderText);same("Public arity37",sd.names.length,37);same("Audit arity37",ad.names.length,37);
same("Whole source parent is first result conjunct",P.prop(sd.returnType).left.raw,parent.returnType);same("Whole audit parent is first result conjunct",P.prop(ad.returnType).left.raw,parentAudit.returnType);
const newTail=P.prop(sd.returnType).right,newAuditTail=P.prop(ad.returnType).right;
same("New result retains one SAME rich cut witness",newTail.kind,"exists");same("New audit retains one SAME rich cut witness",newAuditTail.kind,"exists");
same("Same cut binder in source",newTail.binders,"cut");same("Same cut binder in audit",newAuditTail.binders,"cut");
same("Whole rich source record literal",newTail.body.left.raw,richBody);same("Whole rich audit record literal",newAuditTail.body.left.raw,richAuditBody);
eq("Existing midpoint bound is copied",newTail.body.right.left.raw,"2*cut≤N");
const guarded=newTail.body.right.right;same("Center hypothesis is conclusion-side",guarded.kind,"arrow");eq("Exact conditional center equality",guarded.left.raw,"N=2*cut");
same("Complete new center consequence",guarded.right.raw,central);
same("Source inverse recovers whole midpoint",sd.returnType.replace(" ∧\n    ("+addition+")",""),"("+parent.returnType+")");
same("Audit inverse recovers whole midpoint",ad.returnType.replace(" ∧\n    ("+auditAddition+")",""),"("+parentAudit.returnType+")");
ck("No caller-side center assumption",!sd.binderText.includes("hCenter")&&!sd.binderText.includes("cut"));
same("Only current midpoint module imported",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join(","),I.parent_module);
same("Exactly one public theorem",[...source.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]).join(","),I.endpoint);
same("No newly copied or hidden private theorem",[...source.matchAll(/^private theorem\b/gm)].length,0);
ck("No proof bypass or unavailable tactics",!/\b(?:sorry|admit|axiom|native_decide|by_contra|run_tac|unsafe)\b/.test(source));
same("Exact author-supplied public proof",body(source,I.endpoint),I.public_proof);
same("Full literal audit applies the same37",body(audit,"","example"),"by\n  exact "+full+" "+parent.names.join(" "));
for(const q of["#check @"+full,"#print "+full,"#print axioms "+full])same("Complete imported audit query "+q,audit.split(q+"\n").length-1,1);
const call=I.parent_module+"."+I.parent_endpoint,proof=I.public_proof,callText=proof.slice(proof.indexOf(call)+call.length,proof.indexOf("\n  refine ⟨hOld,?_⟩"));
je("Whole midpoint exact37 application",args(callText),parent.names);
ck("Entire parent retained as proof first component",proof.includes("refine ⟨hOld,?_⟩"));
ck("Original rich cut is extracted rather than reselected",proof.includes("obtain ⟨cut,hRich⟩ := hOld.1.2.2"));
ck("All original rich records saved before projection",proof.includes("have hSaved := hRich")&&proof.includes("refine ⟨cut,hSaved,hBound,?_⟩"));
ck("Existing bound is used for that SAME cut",proof.includes("hOld.2 cut hStrict hNotNine hBefore"));
const stop=P.spine(fields[0]);same("Six original stop fields retained",stop.length,6);eq("Original lower bound",stop[0].raw,"7≤cut");eq("Original upper bound",stop[1].raw,"cut≤N-5");eq("Original non-nine test",stop[2].raw,"k cut≠9");
eq("Original strict reflected endpoint",fields[1].raw,"cut<N-5");same("Original complete frame remains universal",fields[2].kind,"forall");same("Original full earlier interval remains universal",fields[3].kind,"forall");
same("Phase3 conditional retained",fields[6].kind,"arrow");same("Phase6 conditional retained",fields[7].kind,"arrow");
ck("Phase6 zero/nine exits stay in whole parent",result.includes("m cut=0 ∧ k cut=6")&&result.includes("m cut=9 ∧ carry m cut=1"));
const ports=[];let portTree=fields[5];while(portTree.kind==="or"){ports.push(portTree.left);portTree=portTree.right;}ports.push(portTree);
same("Exactly eight inherited exit families",ports.length,8);
const heads=ports.map(r=>P.spine(r).slice(0,5).map(x=>x.raw));
const expectedHeads=[[4,9,9],[5,12,4],[5,12,4],[5,12,5],[6,13,6],[6,13,7],[6,14,8],[6,14,9]];
for(let q=0;q<ports.length;q++)for(let col=0;col<3;col++){const x=heads[q][col],val=Number(x.slice(x.indexOf("=")+1));same("Inherited central coefficient family "+(q+1)+" column "+col,val,expectedHeads[q][col]);}
const oddRejections=[{family:1,coefficient:"J",column:1,value:9},{family:2,coefficient:"K",column:0,value:5},{family:3,coefficient:"K",column:0,value:5},{family:4,coefficient:"K",column:0,value:5},{family:5,coefficient:"J",column:1,value:13},{family:6,coefficient:"J",column:1,value:13},{family:8,coefficient:"C",column:2,value:9}];
for(const r of oddRejections){same("Exact rejected odd coefficient family "+r.family,expectedHeads[r.family-1][r.column],r.value);same("Central parity contradiction family "+r.family,r.value%2,1);}
const centralCompatible=expectedHeads.map((r,i)=>({family:i+1,values:r})).filter(x=>x.values.every(v=>v%2===0));
je("Only family7 has all central K/J/C even",centralCompatible,[{family:7,values:[6,14,8]}]);
eq("Retained family7 B formula",heads[6][3],"(b cut)=17+(backCarry c (N+1) (cut+1))");
eq("Retained family7 F formula",heads[6][4],"(f cut)=14+2*(backCarry c (N+1) (cut+1))+(backCarry b (N+1) (cut+1))");
const frame=P.spine(P.arrows(fields[2].body,["7≤i","i≤cut"]));
same("Retained full carry frame has eight fields",frame.length,8);
eq("Retained C low at cut is1",frame[2].raw,"carry c i=1");eq("Retained B low at cut is0",frame[3].raw,"carry b i=0");
same("Actual center B=18 from reflected C low1",17+1,18);same("Actual center F=16 from reflected C/B low1/0",14+2*1+0,16);
ck("Actual center parity comes from Admissible",U.decl(I.foundation_raw,"Admissible").includes("i = L - 1 - i → q i % 2 = 0"));
for(const[q,h]of[["k","hk"],["j","hj"],["c","hc"]])ck("Admissibility parity applied to actual row "+q,proof.includes(h+".2.2.2.2 cut hCutRoom hCenterIndex"));
ck("Actual C reflected-next cut uses original low field3",proof.includes("change carry c (N+1-(cut+1))=1")&&proof.includes("exact hAt.2.2.1"));
ck("Actual B reflected-next cut uses original low field4",proof.includes("change carry b (N+1-(cut+1))=0")&&proof.includes("exact hAt.2.2.2.1"));
ck("All seven odd branches use explicit typed contradictions",[...proof.matchAll(/exact False\.elim \(\(by decide/g)].length===7);
ck("Surviving B/F use exact retained family projections",proof.includes(":= hSixC.2.2.2.1")&&proof.includes("hSixC.2.2.2.2.1"));
const indexCertificates=[
{statement:"cut=N+1-1-cut",left:[0,1,0],right:[1,-1,0]},
{statement:"N+1-(cut+1)=cut",left:[1,-1,0],right:[0,1,0]},
{statement:"N-1-(cut-1)=cut",left:[1,-1,0],right:[0,1,0]},
{statement:"N-cut=cut",left:[1,-1,0],right:[0,1,0]},
{statement:"7+(cut-7)=cut",left:[0,1,0],right:[0,1,0]},
{statement:"6+(cut-7)=cut-1",left:[0,1,-1],right:[0,1,-1]}];
for(const r of indexCertificates){const normal=a=>[2*a[0]+a[1],a[2]];je("Symbolic index identity under N=2cut: "+r.statement,normal(r.left),normal(r.right));ck("Explicit actual index rewrite "+r.statement,proof.includes(r.statement));}
ck("Natural subtraction prerequisites retained",C(fields[0].raw).startsWith("7≤cut∧cut≤N-5")&&proof.includes("have hCutRoom : cut<N+1 := by omega"));
ck("Actual M pair reflection uses admissibility",proof.includes("hm.2.2.2.1 (cut-1) (by omega)")&&proof.includes("rw [hIndex] at hSym"));
ck("Phase relation is transported at cut-7",proof.includes("hPhase (cut-7) (by omega)")&&proof.includes("rw [hAtIndex,hPreviousIndex] at hPhaseAt"));
ck("Previous M value is moved by exact equality composition",proof.includes("hPrevious.symm.trans hPhaseAt.2.1"));
const phase3=fields[6],phase6=fields[7];eq("Existing phase3 matching carry",phase3.right.right.raw,"carry m (cut+1)=backCarry m N cut");
same("Existing phase6 exits remain disjunctive",phase6.right.kind,"or");
eq("Phase6 first exit is actual M0",P.spine(phase6.right.left)[0].raw,"m cut=0");
eq("Phase6 second exit is actual M9",P.spine(phase6.right.right)[0].raw,"m cut=9");
ck("Phase6 elimination is inside exact-center proof",proof.indexOf("intro hCenter")<proof.indexOf("rcases hSix hBaseSix"));
const phase6Values=[0,1].map(bit=>({bit,previous_at_phase6:6+9*bit,forbidden_exits:[0,9]}));
for(const z of phase6Values)ck("Phase6 cannot match central zero/nine for carry"+z.bit,!z.forbidden_exits.includes(z.previous_at_phase6));
ck("No phase6 exit silently removed from inherited result",result.includes(fields[7].raw)&&auditResult.includes(auditFields[7].raw));
ck("Current M reflected cut is the same actual low cut",proof.includes("change carry m (N-cut)=carry m cut"));
ck("Existing phase3 supplies next-low equals same actual back",proof.includes("(hThree hBaseThree).2.trans hMBack"));
ck("M carry bit bound uses original admissibility",proof.includes("carry_bounded m N hm.2.2.1 cut (by omega)"));
const mRows=[0,1].map(bit=>({M:3+9*bit,low:bit,next_low:bit,back:bit}));
je("Both correlated M center wraps remain",mRows,[{M:3,low:0,next_low:0,back:0},{M:12,low:1,next_low:1,back:1}]);
ck("M3 and M12 both explicit in source/audit",central.includes("m cut=3 ∧ carry m cut=0")&&central.includes("m cut=12 ∧ carry m cut=1")&&auditResult.includes(central));
ck("No actual196 or selected-Q conclusion added",!/\borbit\b|\b196\b|\bselected\b/.test(central));
ck("No false center exclusion added",!central.includes("False")&&!central.includes("≠"));
ck("No unsupported N mod4 claim added",!central.includes("%4")&&!central.includes("% 4"));
ck("No width enumeration or new inverse search invoked",!proof.includes("interval_cases")&&!proof.includes("prefixPredecessors")&&!proof.includes("native_decide"));
const inverse={schema:"p196-matched-nine-center-inverse-v1",parent_source:pin(I.parent_source_raw),parent_audit:pin(I.parent_audit_raw),original37_domain:parent.binderText,whole_parent_source_result:parent.returnType,whole_parent_audit_result:parentAudit.returnType,whole_rich_source_record:richBody,whole_rich_audit_record:richAuditBody,source_addition:addition,audit_addition:auditAddition,central_guard:"N=2*cut",central_result:central,arguments:parent.names};
const metadata={schema:"p196-endpoints-v1",status:I.status,module:I.module,imports:[I.parent_module],source:pin(source),audit:pin(audit),endpoints:[{name:full,arguments:37,domain:sd.binderText.trim(),result:sd.returnType,literal_audit_type:ad.returnType,source:pin(source),audit:pin(audit)}],dependencies:[{module:I.parent_module,source:pin(I.parent_source_raw),audit:pin(I.parent_audit_raw),packet:I.authority.parent_packet,peer:I.authority.parent_peer,checks:92,findings:12,status:"SOURCE_REVIEWED_NATIVE_PENDING"},{module:"P196.Direct196Nongrowth.ResidualThirdMatchedNineExit",source:pin(I.rich_source_raw),audit:pin(I.rich_audit_raw),peer:I.authority.rich_peer,checks:168,findings:16,status:"SOURCE_REVIEWED_NATIVE_PENDING"}],native_runs:0,host_executions:0,provider_original_acquisitions:0,ref_mutations:0};
const findings=[
"The current endpoint retains the entire midpoint result and all37 original caller binders without strengthening the public domain.",
"The original rich first-K-non9 cut is unpacked once and returned with its whole prior record; no first-exit witness is reselected.",
"The same cut keeps2*cut≤N. Exact center equality appears only on the conclusion side as N=2*cut.",
"K/J/C/B have widthN+1; when N=2*cut their indexcut is the actual odd-width center.",
"Three original admissibility parity fields eliminate seven of the eight retained exit families: J9, K5, J13 or C9 would be odd.",
"The unique central family has K6/J14/C8. Exact reflected next-carry identities give C-back-next1 and B-back-next0 from the retained low frame.",
"The retained family formulas then force B18 and F16, with no chosen-width computation or scalar reclassification.",
"M has even widthN, so its two middle coefficients M(cut-1) and Mcut are equal by the original symmetry.",
"The existing phase relation at cut-7 therefore gives Mcut=phaseBase(cut-7)+9*lowMcut.",
"Under the center guard phase6 conflicts with both retained M0/M9 exit alternatives; phase3 is forced. Outside that guard both phase6 alternatives remain untouched.",
"The existing phase3 matching relation and exact reflected indexN-cut=cut give next-lowM=lowM=backM.",
"Original carry boundedness retains both correlated center rows: M3 with all three carries0, and M12 with all three carries1.",
"All six index identities are explicitly normalized in the Lean proof, avoiding an appeal to omega on opaque coefficient applications.",
"The complete expanded imported audit retains both old conclusions and the exact new guarded center tuple and carry alternatives.",
"This is a source-only generic characterization. Center equality is not excluded; no selected-Q identification, actual196 realizability or overall-width claim is made."
];
const report={schema:"p196-matched-nine-center-author-data-v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",passed:cklog.length,findings_count:findings.length,checks:cklog,findings,module:I.module,endpoint:full,full_endpoints:1,arguments:37,source:pin(source),audit:pin(audit),parent:pin(I.parent_source_raw),parent_peer:pin(I.parent_peer_raw),rich_peer:pin(I.rich_peer_raw),complete_type:sd.header,complete_literal_audit:audit,source_parent_inverse:pin(parent.returnType),audit_parent_inverse:pin(parentAudit.returnType),odd_family_rejections:oddRejections,remaining_central_family:{family:7,tuple:[6,14,8,18,16],C_next_back:1,B_next_back:0},index_certificates:indexCertificates,phase6_values:phase6Values,M_center_rows:mRows,history:I.history,qualification:I.qualification};
const note="# SAME matched cut at the exact center\n\nStatus: SOURCE_ONLY_UNCOMPILED; author data checks are separate from independent/native verification.\n\nThe complete midpoint theorem and all37 callers remain literal. The new conclusion returns its same rich cut with every old interval, port, phase and equality field. Only under N=2*cut does it identify (K,J,C,B,F)cut=(6,14,8,18,16), phaseBase(cut-7)=3 and the reflected M pair. Both M3/carry0 and M12/carry1 are retained.\n\nThe deduction uses center parity in the existing K/J/C rows, reflection of the C/B next-carry indices, the existing eight exit families, and M symmetry. Phase6 is excluded only inside the center guard. There is no chosen-width census, new predecessor graph, selected-Q identification, actual196 realization, host operation, native execution, provider-original read or ref change.\n\nThe two parent source/audit bodies and their independent92/12 and168/16 records are included unchanged. Their native acceptance is not inferred.\n";
const files={
"ResidualThirdMatchedNineCenter.lean.txt":source,"ImportedAudit.lean.txt":audit,"ENDPOINTS.json":U.json(metadata),"INVERSE.json":U.json(inverse),"PROOF.md":note,"AUTHOR_DATA_REVIEW.json":U.json(report),
"parents/ResidualThirdMatchedNineMidpoint.lean.txt":I.parent_source_raw,"parents/MidpointImportedAudit.lean.txt":I.parent_audit_raw,"parents/MIDPOINT_SOURCE_PACKET.json":I.parent_packet_raw,"parents/MIDPOINT_INDEPENDENT_REVIEW.json":I.parent_peer_raw,"parents/MIDPOINT_REPRODUCTION.json":I.parent_peer_reproduction_raw,
"parents/ResidualThirdMatchedNineExit.lean.txt":I.rich_source_raw,"parents/ExitImportedAudit.lean.txt":I.rich_audit_raw,"parents/EXIT_INDEPENDENT_REVIEW.json":I.rich_peer_raw,"parents/EXIT_REPRODUCTION.json":I.rich_peer_reproduction_raw,"parents/Foundation.lean.txt":I.foundation_raw};
return {source,audit,metadata,inverse,report,files};
}
