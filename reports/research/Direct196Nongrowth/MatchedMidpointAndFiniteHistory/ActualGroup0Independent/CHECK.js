function review(I){
const {H,U}=new Function(I.utilities.hash_and_source+"return {H,U};")();
const T=new Function(I.utilities.balanced+"return T;")();
const {sig,body,args}=new Function("U",I.utilities.signatures+"return {sig,body,args};")(U);
const C=s=>s.replace(/\s+/g,""),P=new Function("T","C",I.utilities.properties+"return {prop,project,spine,arrows,existsBody};")(T,C);
const checks=[],ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);},same=(n,a,b)=>ck(n,a===b),eq=(n,a,b)=>ck(n,C(a)===C(b)),je=(n,a,b)=>same(n,JSON.stringify(a),JSON.stringify(b));
const pin=H.textPin,packet=JSON.parse(I.current_packet_raw),files=Object.fromEntries(Object.entries(packet.files).map(([n,v])=>[n,v.content]));
const module="P196.Direct196Nongrowth.ActualElevenOlderThirdZeroDepartureShortWindow",endpoint="actual196_older_third_zero_departure_short_exit",full=module+"."+endpoint;
same("Frozen packet Git identity",pin(I.current_packet_raw).git_blob,I.authority.packet);
same("Frozen packet full SHA256",pin(I.current_packet_raw).sha256,"f24d95ef2e14d53858f0365642585d9e9e1fb8301195a10d46fc8fec8b90d2d9");
same("Complete current packet has ten raw members",Object.keys(files).length,10);
for(const[n,v]of Object.entries(packet.files)){const p=pin(v.content);je("Exact raw member "+n,p,{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob});}
same("Current module",packet.module,module);same("Current endpoint",packet.endpoint,endpoint);same("One full24 current endpoint",packet.full_arity,24);
same("Original source-only status retained",packet.status,"SOURCE_ONLY_UNCOMPILED");
for(const k of["native_runs","host_executions","provider_original_acquisitions","ref_mutations"])same("Original packet counter "+k,packet[k],0);
const source=files["ActualElevenOlderThirdZeroDepartureShortWindow.lean.txt"],audit=files["ImportedAudit.lean.txt"],metadata=JSON.parse(files["ENDPOINTS.json"]),inv=JSON.parse(files["INVERSE.json"]),ai=JSON.parse(files["author/INPUTS.json"]),B=ai.bodies;
same("Exact current source",pin(source).git_blob,I.authority.source);same("Exact current audit",pin(audit).git_blob,I.authority.audit);
const expectedBodies={parent:"68cca0bab9ea8bb3b8aae867dd18125540b2d2eb",parent_audit:"3e726ffd2a81e5092e4edea8020426d5c81579a0",actual_f6:"be4b6539bd66fa7b85a567ff81d5c73243555b45",actual_f6_audit:"3ec33f9ddce4740a345dab390a3775786de9701f",short_window:"32d7357636e1e57a3070a9777875be3524e23c02",short_audit:"aff6773ae77d9c899de9f621b683ed232caa443f",current_tenth:"98151b4597756a37ea9f8949434460ab0906eb10",current_tenth_audit:"cb89fbee221606c1fd8cc4b2655872bacebed430",future:"52c63b8df32814d4783e935156b7c5f57dfe7978",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
for(const[k,h]of Object.entries(expectedBodies))same("Complete inherited body "+k,pin(B[k]).git_blob,h);
const peerSpecs=[
["parent","664a43e1a66b535c231cec1616c0c30c463ef184",875,17,"parent","parent_audit"],
["full71","9a6ac58fcf5a2749d8d6de7e9a9194b0462749b2",761,24,"short_window","short_audit"],
["full74","42e7bdd07a7819d7e89027235948cb3bf9817c23",127,18,"current_tenth","current_tenth_audit"],
["actual_f6","a7d945f5b2747e8c3312b2fbe57d2138051a3eaf",461,20,"actual_f6","actual_f6_audit"],
["future","b84f6f7ff322e8aae3392e2bb5bd85dc6b905a21",313,18,"future",null]];
const peers={},reused=[];
for(const[k,h,n,f,s,a]of peerSpecs){const raw=I.inherited_reviews[k],r=JSON.parse(raw);peers[k]=r;same("Genuine prior review "+k,pin(raw).git_blob,h);same("Prior passing checks "+k,r.passed,n);same("Prior findings "+k,r.findings.length,f);je("Prior independently bound source "+k,r.source,pin(B[s]));if(a)je("Prior independently bound audit "+k,r.audit,pin(B[a]));reused.push({scope:k,report:pin(raw),passed:n,findings:f,reexecuted:false});}
je("Expected direct imports",[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory","P196.Direct196Nongrowth.OlderThirdZeroDepartureCurrentTenth"]);
je("Audit imports only current module",[...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]);
je("Exactly one current public theorem",[...source.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]),[endpoint]);
ck("No bypass or unsupported tactic tokens",!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra|unsafe|partial)\b/.test(source));
for(const opt of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ck("Exact resource/source option "+opt,source.includes(opt)&&audit.includes(opt));
ck("Required lexical scopes explicit",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory"));
const sd=sig(source,endpoint),ad=sig(audit,"","example"),pd=sig(B.parent,"actual196_older_third_four_nongrowing_history"),pa=sig(B.parent_audit,"","example"),gd=sig(B.current_tenth,"physical_zero_departure_current_tenth"),ga=sig(B.current_tenth_audit,"","example");
same("Current public24 arity",sd.names.length,24);same("Current full audit24 arity",ad.names.length,24);
same("Source caller domain is literal original24",sd.binderText,pd.binderText);same("Audit caller domain is literal original24",ad.binderText,pa.binderText);same("Source and audit caller domain exact",sd.binderText,ad.binderText);
je("Original argument order exact",sd.names,["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]);
const st=T.split(sd.returnType,"∧"),at=T.split(ad.returnType,"∧"),pt=T.split(pd.returnType,"∧"),pat=T.split(pa.returnType,"∧");
same("New source top conjunction has two components",st.length,2);same("New audit top conjunction has two components",at.length,2);
same("Whole original source result retained literally",T.strip(st[0]),pd.returnType);same("Whole original expanded audit retained literally",T.strip(at[0]),pa.returnType);
const oldLeaf=T.strip(pt[1]),oldAuditLeaf=T.strip(pat[1]);
same("Source inverse binds original result",inv.source_parent,pd.returnType);same("Audit inverse binds original result",inv.audit_parent,pa.returnType);
same("Source inverse binds original domain",inv.source_domain,pd.binderText.trim());same("Audit inverse binds original domain",inv.audit_domain,pa.binderText.trim());
same("Exact original last source leaf",inv.source_leaf_before,oldLeaf);same("Exact original last audit leaf",inv.audit_leaf_before,oldAuditLeaf);
ck("Original leaf ends at SAME X width record",oldLeaf.endsWith("L = T+5)"));
ck("Original expanded leaf ends at SAME X width record",oldAuditLeaf.endsWith("L = T+5)"));
const widths={m:"N",k:"K",j:"J",c:"C",b:"B",f:"U",a:"V",e:"W",d:"L"},funMap=Object.fromEntries(Object.entries(widths).map(([q,w])=>[q,"(columnSum "+q+" "+w+")"]));
const instantiated=U.replaceNames(gd.returnType,funMap);
same("Full74 has identical literal source/audit conclusion",gd.returnType,ga.returnType);
const extension=" ∧\n                  (wordPrefix (columnSum m N) 6 = [10,11,8,5,6,6] →\n                    columnSum f U 5 = 6 → columnSum m N 6 = 0 → columnSum m N 7 = 0 →\n                    ("+instantiated+"))";
same("New source extension is entire instantiated full74",inv.extension,extension);
same("Complete source leaf forward construction",T.strip(st[1]),oldLeaf.slice(0,-1)+extension+")");
same("Complete audit leaf forward construction",T.strip(at[1]),oldAuditLeaf.slice(0,-1)+extension+")");
same("Exact source leaf inverse",T.strip(st[1]).replace(extension,""),oldLeaf);
same("Exact audit leaf inverse",T.strip(at[1]).replace(extension,""),oldAuditLeaf);
same("Inverse records current source leaf",inv.source_leaf_after,T.strip(st[1]));same("Inverse records current audit leaf",inv.audit_leaf_after,T.strip(at[1]));
same("Metadata module",metadata.module,module);same("Metadata has one endpoint",metadata.endpoints.length,1);
const me=metadata.endpoints[0];same("Metadata full endpoint name",me.name,full);same("Metadata full24",me.arguments,24);same("Metadata complete domain",me.domain,sd.binderText.trim());same("Metadata complete result",me.result,sd.returnType);je("Metadata current source",me.source,pin(source));je("Metadata current audit",me.audit,pin(audit));
for(const query of["#check @"+full,"#print "+full,"#print axioms "+full])same("Exactly one complete audit query "+query,audit.split(query+"\n").length-1,1);
same("One literal full-type audit",[...audit.matchAll(/^example\b/gm)].length,1);
same("Audit exact application",body(audit,"","example"),"by\n  exact "+full+" "+sd.names.join(" "));
const expectedCopied=[
["actual_f6","same_canonical_next_columns"],["actual_f6","growing_emission_at"],["actual_f6","same_actual_adjacent_columns"],["actual_f6","growing_four_nine_to_fourteen_back"],
["future","ng_emission"],["future","ng_relation"],["future","low_bounds"],["future","back_bounds"],["future","low_bit"],["future","back_bit"],["future","small_column_carries"],["future","large_column_carries"]];
same("Twelve precise copied helpers",ai.construction.copied.length,12);
for(let i=0;i<expectedCopied.length;i++){const[donor,name]=expectedCopied[i],r=ai.construction.copied[i];same("Copied helper name "+name,r.name,name);same("Copied helper donor "+name,r.donor,donor==="actual_f6"?"actualF6":"future");ck("Literal helper in independently reviewed donor "+name,B[donor].includes(r.body));ck("Literal helper in current source "+name,source.includes(r.body));eq("Copied helper full type "+name,sig(source,name).header,sig(B[donor],name).header);}
const newHelpers=["zero_quadruple","zero_x_last","zero_reflected_six"];
je("No extra private declarations",[...source.matchAll(/^private theorem (\S+)/gm)].map(x=>x[1]),expectedCopied.map(x=>x[1]).concat(newHelpers));
const proof=body(source,endpoint);
same("Frozen author construction public proof is exact",proof,ai.construction.proof.trim());
ck("Whole original theorem called once",proof.split("ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history").length-1===1);
ck("Parent call has all original24",proof.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ck("Whole parent is first returned proof component",proof.includes("refine ⟨hCurrent, ?_⟩"));
ck("Existing SAME tuple is unpacked and returned",proof.includes("⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,\n    hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,\n    w, Q, hWRecord, ?_⟩"));
ck("Existing SAME X is unpacked and returned",proof.includes("⟨x, T, hx, hT12, hXW, hPred, hSix, hFive, hPairs, hXGrow,\n    hQT, hClocks, hNT, hLT, ?_⟩"));
ck("New guards occur only after retained witnesses",proof.includes("intro hGroup hF6 hM6 hM7")&&!sd.binderText.includes("hGroup")&&!sd.binderText.includes("hM6"));
ck("No theorem application to actualF6 or future donor",!proof.includes("ActualElevenOlderThirdGroupThreeForward")&&!proof.includes("ResidualThirdForward"));
const pr=P.prop(pd.returnType),apr=P.prop(pa.returnType),projections={};
const projectionTargets={hFifth:"ElevenFifthSamePredecessors.FifthHistory a e V W L r",hVU:"V = U+1",hUB:"U = B",hBC:"B = C",hFGrow:"carry (columnSum f U) U = 1",hBZero:"carry (columnSum b B) B = 0",hCZero:"carry (columnSum c C) C = 0",hClock:"[carry (columnSum b B) B,carry (columnSum f U) U,carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]"};
for(const[k,target]of Object.entries(projectionTargets)){const v=ai.construction.projections[k],path=v.path.split(".").slice(1).map(Number),actual=P.project(pr,path).raw;eq("Inherited exact projection "+k,actual,target);ck("Projection actually used "+k,proof.includes(v.path));projections[k]={path:v.path,type:actual};}
const fifth=P.project(apr,ai.construction.projections.hFifth.path.split(".").slice(1).map(Number));
const fifthSpecs=[["hWVWidth",[2,2,1],"W = V+1"],["hAGrow",[2,2,2,2,2,2,1],"carry (columnSum a V) V = 1"],["hELowFive",[2,2,2,2,2,2,2,1],"carry (columnSum e W) 5 = 0"],["hEBackFour",[2,2,2,2,2,2,2,2,1],"carry (columnSum e W) (W-4) = 0"],["hEPrefix",[2,2,2,2,2,1],"[columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2]"]];
for(const[n,path,target]of fifthSpecs)eq("Expanded FifthHistory field "+n,P.project(fifth,path).raw,target);
ck("BackCarry is definitionally the actual reflected carry",B.foundation.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"));
ck("E growth uses actual clock index3",proof.includes("congrArg (fun z : List Nat => z[3]!) hClock")&&proof.includes("change carry (columnSum e W) W = 1 at hAtThree"));
const env={};let ss=P.spine(P.arrows(pr.right,["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"]));
env.hA14=ss[0];env.hE9=ss[1];ss=P.spine(P.existsBody(ss[2],"(j k : Nat → Nat) (J K : Nat)"));env.hRows=ss[0];
ss=P.spine(P.existsBody(ss[1],"(m : Nat → Nat) (N : Nat)"));for(const[k,i]of ["hM","hMNot0","hMNot1","hMNot2","hCorner"].map((x,i)=>[x,i]))env[k]=ss[i];
ss=P.spine(P.existsBody(ss[5],"(s : Nat → Nat) (P : Nat)"));env.hSRecord=ss[0];ss=P.spine(P.existsBody(ss[1],"(v : Nat → Nat) (R : Nat)"));env.hVRecord=ss[0];ss=P.spine(P.existsBody(ss[1],"(w : Nat → Nat) (Q : Nat)"));env.hWRecord=ss[0];env.hExtra=ss[1];
const xx=P.spine(P.existsBody(P.arrows(env.hExtra,["columnSum m N 1 = 11"]),"(x : Nat → Nat) (T : Nat)"));
same("All twelve SAME X records preserved",xx.length,12);for(const[k,i]of ["hx","hT12","hXW","hPred","hSix","hFive","hPairs","hXGrow","hQT","hClocks","hNT","hLT"].map((x,i)=>[x,i]))env[k]=xx[i];
const rowNames=["hj","hk","hJCWidth","hKJWidth","_hJPrefix","_hKPrefix","hJZero","hKZero","_hK5","hKLow","hJLow","hCLow","hBLow","hJBack","hSixCases"],rowFields=P.spine(env.hRows);
same("Exact fifteen J/K frame records",rowFields.length,15);for(let i=0;i<rowNames.length;i++)env[rowNames[i]]=rowFields[i];
const rowExpected=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J = C","K = J","wordPrefix (columnSum j J) 5 = [2,7,1,8,4]","wordPrefix (columnSum k K) 5 = [1,3,10,13,11]","carry (columnSum j J) J = 0","carry (columnSum k K) K = 0","columnSum k K 5 = 12","carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1"];
for(let i=0;i<rowExpected.length;i++)eq("J/K record used at exact position "+rowNames[i],rowFields[i].raw,rowExpected[i]);
const mf=P.spine(env.hM),mNames=["hm","hKN","hLN","hN13","_hL17","_hOldMPrefix","hMGrow","hMK","_hMMatch","_hMFive","_hMLowMatch","_hMCases"];same("Exact twelve M records",mf.length,12);for(let i=0;i<mNames.length;i++)env[mNames[i]]=mf[i];
const mExpected=["Canonical (orbit 196 (t-8)) m N","K=N+1","L=N+4","13≤N","17≤L","wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources","carry (columnSum m N) N=1","∀ i,i<K → nextColumns (columnSum m N) N i=columnSum k K i"];
for(let i=0;i<mExpected.length;i++)eq("M record used at exact position "+mNames[i],mf[i].raw,mExpected[i]);
const cutCase=env.hSixCases;ck("F5 alternatives are an inherited disjunction",cutCase.kind==="or");
const cuts=P.spine(cutCase.left);je("F6 future reflected cuts",cuts.slice(4).map(x=>C(x.raw)),["backCarry(columnSumkK)K6=0","backCarry(columnSumcC)C6=0","backCarry(columnSumbB)B6=1"]);
eq("Competing arm really has F5=15",P.spine(cutCase.right)[0].raw,"columnSum f U 5=15");
ck("Competing F15 arm eliminated by typed equality contradiction",proof.includes("(by decide : (15 : Nat) ≠ 6)")&&proof.includes("hFifteen.1.symm.trans hF6"));
const exactFieldChecks=[
["S canonical",env.hSRecord,[1,1],"Canonical (orbit 196 (t-9)) s P"],
["S to M actual map",env.hSRecord,[1,2,2,1],"∀ i,i<N → nextColumns (columnSum s P) P i=columnSum m N i"],
["V canonical",env.hVRecord,[1],"Canonical (orbit 196 (t-10)) v R"],
["V to S actual map",env.hVRecord,[2,2,2,1],"∀ i,i<P → nextColumns (columnSum v R) R i=columnSum s P i"],
["W canonical",env.hWRecord,[1],"Canonical (orbit 196 (t-11)) w Q"],
["W width",env.hWRecord,[2,1],"Q=R"],
["W to V actual map",env.hWRecord,[2,2,1],"∀ i,i<R → nextColumns (columnSum w Q) Q i=columnSum v R i"],
["W nongrowth",env.hWRecord,[2,2,2,1],"carry (columnSum w Q) Q=0"]];
for(const[n,r,path,target]of exactFieldChecks)eq(n,P.project(r,path).raw,target);
const sCases=P.project(env.hSRecord,[2,2]),vCases=P.project(env.hVRecord,[2,2,2,2,2,2]);
for(const[n,z]of[["S",sCases],["V",vCases]]){ck(n+" growing/nongrowing split remains",z.kind==="or");eq(n+" growing arm excludes retained M1=11",P.spine(z.left)[0].raw,"columnSum m N 1=2");eq(n+" retained nongrowing arm has M1=11",P.spine(z.right)[0].raw,"columnSum m N 1=11");}
eq("S nongrowth and width",sCases.right.raw,"columnSum m N 1=11 ∧ carry (columnSum s P) P=0 ∧ P=N");
eq("V nongrowth and widths",vCases.right.raw,"columnSum m N 1=11 ∧ carry (columnSum v R) R=0 ∧ P=R ∧ N=R");
for(const[n,target]of Object.entries({hx:"Canonical (orbit 196 (t-12)) x T",hT12:"12≤T",hXW:"∀ i,i<Q → nextColumns (columnSum x T) T i=columnSum w Q i",hXGrow:"carry (columnSum x T) T=1",hQT:"Q=T+1",hNT:"N=T+1",hLT:"L=T+5"}))eq("Exact X record "+n,env[n].raw,target);
ck("Existing actual transport segment copied literally",B.actual_f6.includes(ai.construction.transport_copy)&&proof.includes(ai.construction.transport_copy));
const edges=[["hKJMap",7,"k","j","K","J","hk","hj"],["hJCMap",6,"j","c","J","C","hj","hc"],["hCBMap",5,"c","b","C","B","hc","hb"],["hBFMap",4,"b","f","B","U","hb","hf"],["hFAMap",3,"f","a","U","V","hf","ha"],["hAEMap",2,"a","e","V","W","ha","he"],["hEDMap",1,"e","d","W","L","he","hd"]];
je("Seven existing canonical edge records reused",peers.actual_f6.canonical_edges,edges);
for(const[n,q,d,e,l,w,hd,he]of edges)ck("Actual adjacent edge "+n,proof.includes("have "+n+" := same_actual_adjacent_columns t "+q+" "+d+" "+e+" "+l+" "+w+"\n    (by omega) (by decide) "+hd+" "+he));
ck("Exact orbit-add namespace",U.decl(source,"same_actual_adjacent_columns").includes("LychrelCertificates.orbit_add 196 (t-q) 1"));
ck("No reselected canonical witness used for transported rows",proof.includes("hLD : L = D")&&proof.includes("(orbit 196 t) d z L D hd hz")&&!proof.includes("columnSum z"));
const timeA=[0,1,0,-27],timeB=[2,0,0,-26].map((x,i)=>x+[0,1,-2,7][i]+[-2,0,2,-8][i]);je("Symbolic time27 lower-bound identity",timeA,timeB);
same("Time27 identity matches reviewed donor",peers.actual_f6.time_identity.derivation,"t-27 = 2*(N-13) + (t+7-2*L) + 2*(L-N-4)");
const widthMap={N:["hNQ","Q"],K:["hKQ","Q+1"],J:["hJQ","Q+1"],C:["hCQ","Q+1"],B:["hBQ","Q+1"],U:["hUQ","Q+1"],V:["hVQ","Q+2"],W:["hWQ","Q+3"]};
je("All downstream widths are reviewed same-row transports",peers.actual_f6.widths,widthMap);
for(const[w,[hn,target]]of Object.entries(widthMap))ck("Actual width equality "+w,proof.includes("have "+hn+" : "+w+" = "+target+" := by omega"));
ck("Older growing X width exact",proof.includes("have hTQ : T = Q-1 := by omega")&&proof.includes("simpa only [hTQ] using hXW i hi"));
const tables={};for(const x of ai.construction.tables){const at=x.audit.indexOf("∈"),raw=x.audit.slice(at+1).trim();tables[x.name]=JSON.parse(raw.replace(/\(/g,"[").replace(/\)/g,"]"));ck("Inherited complete audit table "+x.name,B.parent_audit.includes(x.audit));ck("Current audit retains complete table "+x.name,audit.includes(x.audit));}
same("Only five old quadruples inspected",tables.fiveQuadruples.length,5);same("Only twenty-eight old remaining pairs inspected",tables.remainingPairs.length,28);
const peerPairs=peers.parent.independent_fixed_pairs.flatMap(r=>r.remaining_X.map(x=>[r.W,x]));je("Exact retained28 from independent875 report",tables.remainingPairs,peerPairs);
const group=[10,11,8,5,6,6],qRows=tables.fiveQuadruples.filter(r=>JSON.stringify(r[0])===JSON.stringify(group));same("Exactly one group0 quadruple",qRows.length,1);
je("Correlated SAME M/S/V/W group0 row",qRows[0],[group,[5,5,14,2,3,3],[2,12,16,10,11,1],[1,6,8,5,5,10]]);
const xRows=tables.remainingPairs.filter(r=>JSON.stringify(r[0])===JSON.stringify(qRows[0][3]));same("Eight retained group0 X rows",xRows.length,8);
for(let i=0;i<xRows.length;i++)ck("Retained X5 alternative row "+i,xRows[i][1].length===6&&[7,16].includes(xRows[i][1][5]),xRows[i]);
ck("Source table lemma preserves correlation",U.decl(source,"zero_quadruple").includes("p.1 = [10,11,8,5,6,6]")&&U.decl(source,"zero_quadruple").includes("p.2.2.2 = [1,6,8,5,5,10]"));
ck("Source X lemma keeps both wrap values",U.decl(source,"zero_x_last").includes("p.2[5]! = 7 ∨ p.2[5]! = 16"));
eq("Quadruple membership is the exact SAME W record",P.project(env.hWRecord,[2,2,2,2]).raw,ai.construction.tables[0].source);
eq("X pair membership is the exact retained hPairs",env.hPairs.raw,ai.construction.tables[1].source);
ck("List theorem applications use retained memberships",proof.includes("hWRecord.2.2.2.2)")&&proof.includes("(wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) hPairs)"));
const newBack=U.decl(source,"zero_reflected_six"),localEquations=[
{row:"W",coefficient:10,output:1,low5:0,low6:1,back5:1,forcedBack6:1},
{row:"V",coefficient:1,output:3,low5:1,low6:0,back5:0,forcedBack6:0},
{row:"S",coefficient:3,output:6,low5:0,low6:0,back5:0,forcedBack6:0}];
for(const z of localEquations){const left=z.output+10*(z.low6+z.back5),right=2*z.coefficient+z.low5;same("New exact NG equation forces reflected carry "+z.row,left-right,z.forcedBack6);}
for(const n of["small_column_carries w N 4","large_column_carries w N 5","large_column_carries v N 4","small_column_carries v N 5","small_column_carries s N 4","small_column_carries s N 5"])ck("Actual low/reflected port derivation "+n,newBack.includes(n));
for(const q of["w","v","s"])ck("Actual NG equation is used for "+q,newBack.includes("ng_relation "+q+" N 5"));
ck("Private reflected helper requires only existing interior room",sig(source,"zero_reflected_six").binderText.includes("(hN : 6 ≤ N)")&&!sig(source,"zero_reflected_six").binderText.includes("backCarry"));
ck("New reflected result is exactly1/0/0",C(sig(source,"zero_reflected_six").returnType)==="backCarrywN6=1∧backCarryvN6=0∧backCarrysN6=0");
ck("Existing E-back6 donor is invoked without new assumption",proof.includes("growing_four_nine_to_fourteen_back\n    (columnSum e W) W heAdm (by omega) hEGrow hEFour hE9\n    hELowFive hEBackFour hEDFive"));
ck("E current-column map supplies exactly D5=14",proof.includes("(hEDMap 5 (by omega)).trans hD5"));
ck("M5 is exact selected group value",proof.includes("congrArg (fun z : List Nat => z[5]!) hGroup")&&proof.includes("change columnSum m N 5 = 6 at hAtFive"));
ck("M-low6 derived from existing admissibility and M5",proof.includes("small_column_carries (columnSum m N) N 5 hmAdm")&&proof.includes("simpa only [Nat.reduceAdd] using hSmall.1"));
ck("No independent M-back6 premise introduced",!sd.binderText.includes("backCarry")&&!gd.binderText.includes("hMBack6"));
const callMarker="OlderThirdZeroDepartureCurrentTenth.physical_zero_departure_current_tenth";
same("Exactly one full74 call",proof.split(callMarker).length-1,1);
const callRaw=proof.slice(proof.indexOf(callMarker)+callMarker.length,proof.lastIndexOf("\n  simpa only [← hNQ] using hFull"));
const callArgs=args(callRaw),expectedArgs=[
"(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","(columnSum a V)","(columnSum e W)","Q","0",
"hmQ","hkQ","hjQ","hcQ","hbQ","hfQ","haQ","heQ","(by omega)","hMGrowQ","hKZeroQ","hJZeroQ","hCZeroQ","hBZeroQ","hFGrowQ","hAGrowQ",
"hMKQ","hKJQ","hJCQ","hCBQ","hBFQ","hFAQ","hAEQ","(by simpa only [Nat.mul_zero,Nat.add_zero] using hM5)","hMLowZero","hKLow","hJLow","hCLow","hBLow",
"hKBackQ","hJBackQ","hCBackQ","hBBackQ","hF6","hA14","hEBackQ","hM6","hM7","(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)",
"hxQ","hwAdm","hvAdmQ","hsAdmQ","hXGrowQ","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ","hXWQ","hWV","hVS","hSM","hX5","hW5","hV5","hS5","hBacks.1","hBacks.2.1","hBacks.2.2",
"(columnSum d L)","hEGrowQ","hEDNine"];
same("Supplier signature is full74",gd.names.length,74);same("Application provides all74",callArgs.length,74);same("Independent map contains74",expectedArgs.length,74);
const callMap=[];for(let i=0;i<74;i++){eq("Full74 argument "+(i+1)+" "+gd.names[i],callArgs[i],expectedArgs[i]);callMap.push({position:i+1,name:gd.names[i],term:callArgs[i]});}
je("Frozen inverse application map exact",inv.arguments,callMap);
ck("Current E9 is the SAME actual current D9",proof.includes("have hEDNine : nextColumns (columnSum e W) (Q+3) 9 = columnSum d L 9")&&proof.includes("simpa only [hWQ] using hEDMap 9 (by omega)"));
ck("Final output only normalizes actual N=Q",proof.endsWith("simpa only [← hNQ] using hFull"));
ck("Complete finite F exit remains",extension.includes("∃ q, q≤10 ∧ 9 ≤ q")&&extension.includes("(columnSum f U) q≠0")&&extension.includes("(∀ i, 7 ≤ i → i < q → (columnSum f U) i=0)"));
ck("Both F9 zero and positive alternatives remain",extension.includes("(columnSum f U) 9=0 ∨")&&extension.includes("(1≤(columnSum f U) 9 ∧ (columnSum f U) 9≤4"));
ck("All current-word outputs retained",extension.includes("(columnSum a V) 9=(columnSum f U) 9 ∧ (columnSum e W) 9=(columnSum f U) 9 ∧ (columnSum d L) 9=(columnSum f U) 9+7 ∧ 7≤(columnSum d L) 9 ∧ (columnSum d L) 9≤11"));
ck("No selected-Q identification introduced",!/\bselected\b/.test(extension)&&!/\bselected\b/.test(sd.binderText));
same("Author123 remains author provenance only",packet.author_checks,123);same("Author17 remains author provenance only",packet.author_findings,17);
const findings=[
"All24 original caller binders, complete parent conclusion and expanded parent audit are literal; the current theorem introduces no public premise.",
"The strengthened leaf stays behind r=6, current D5=14, the third C-prefix, M1=11, the exact group0 M-prefix, F5=6 and M6=M7=0.",
"The proof unpacks and returns the same J/K/M/S/V/W/X witnesses and every old record; no fresh selected or orbit witness replaces them.",
"Only the inherited five quadruples and twenty-eight residual pairs are inspected; the earlier875/17 certificate and old graph classifications are reused without rerun.",
"The group0 row fixes S=[5,5,14,2,3,3], V=[2,12,16,10,11,1], W=[1,6,8,5,5,10]; all eight retained X rows preserve X5=7 or16.",
"W/V/S reflected sixth carries are forced1/0/0 by the actual fifth NG column equations, with the original admissibility and interior room.",
"Exact small/large-column helper copies give the required low5/low6 and back5 values; no free reflected carry is assumed.",
"M5=6 supplies actual g=0 and M-low6=0; M-back6 is never fixed independently.",
"The F5=6 arm of the existing correlated J/K/C/B frame supplies K/C/B reflected6=0/0/1 and retains J reflected6=1.",
"Growing S/V alternatives contradict the retained M1=11 guard; their nongrowth and exact widths follow internally.",
"N=P=R=Q and T=Q-1 keep all upstream folded functions tied to their original digit rows.",
"The exact seven adjacent K→J→C→B→F→A→E→D maps reuse the previously independently reviewed canonical transport segment.",
"The internal time bound follows the same numeric-width certificate; the correct LychrelCertificates.orbit_add namespace is retained.",
"The original FifthHistory and actual E→D5 map derive E4=4/E5=9, E-growth and reflected E6=1 without a caller-side extra condition.",
"Twelve helper declarations are literal donor copies; the prior actualF6 donor is bound to its separate461/20 independent review.",
"All74 supplied terms match the exact public full74 signature, including original row functions, clocks, width shifts and current D9.",
"The entire full74 conclusion is retained, therefore the full71 short-window and all earlier complete port/carry conclusions remain.",
"The same F first-nonzero witness has9≤q≤10 with both possibilities retained, and is never identified with a selected-Q exit.",
"The current word consequence is A9=E9=F9 and D9=F9+7 with7≤D9≤11; the F9=0 versus1..4 alternatives remain explicit.",
"The expanded new audit uses exactly the same full74 literal result, both original expanded parents and all existing tables.",
"This is an independent source/API/mathematical review of a Direct-authored attachment; prior Support-authored actualF6 code is reused under Verification's independent donor review.",
"No Lean compilation, kernel replay, provider-original acquisition, host operation, ref mutation, supplier reclassification or native admission is claimed."
];
return {schema:"p196-independent-actual-group0-short-window-full24-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",module,endpoint:full,packet:pin(I.current_packet_raw),source:pin(source),audit:pin(audit),full_endpoints:1,arguments:24,passed:checks.length,failed:0,findings_count:findings.length,checks,findings,complete_public_header:sd.header,complete_literal_audit:audit,reused_reviews:reused,whole_parent:{source:pin(B.parent),audit:pin(B.parent_audit),source_result:pin(pd.returnType),audit_result:pin(pa.returnType),same_witnesses:["j","k","m","s","v","w","x"]},projections,record_bindings:Object.fromEntries(Object.entries(env).map(([k,v])=>[k,v.raw])),correlated_group0:qRows[0],remaining_group0_X:xRows.map(r=>r[1]),new_reflected_equations:localEquations,canonical_edges:edges,widths:widthMap,full74_call:callMap,extension,physical_binding:I.authority,qualification:{...I.qualification,uncompiled:true,source_changed:false,audit_changed:false,old_author_checks_reexecuted:false,current_author_checks_reexecuted:false,full71_reexecuted:false,full74_reexecuted:false,graph1040_reexecuted:false,actual196_realization_claim:false},reviewer_history:I.reviewer_history};
}
