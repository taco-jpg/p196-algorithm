function checkEvenHighCurrent(I,H,R){
 const rows=[], add=(name,pass)=>rows.push({name,pass:!!pass}), S=I.source,A=I.audit,T=I.types;
 for(const [label,text,pin] of [["source",S,T.source],["audit",A,T.full_audit]]){const f=H.fingerprint(text);for(const k of ["bytes","sha256","git_blob_sha1"])add(label+" "+k,f[k]===pin[k]);}
 add("exact sole import",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FirstHitOddHighNineCorridorCore"]));
 add("exact audit import",JSON.stringify(A.match(/^import .+$/gm))===JSON.stringify(["import "+T.module]));
 add("source namespace",S.includes("namespace "+T.namespace+"\n"));add("audit namespace",A.includes("namespace "+T.namespace+"LiteralAudit\n"));
 for(const [label,text] of [["source",S],["audit",A]]){
 for(const x of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])add(label+" option "+x,text.includes("set_option "+x));
 for(const x of ["sorry","admit","axiom","native_decide"])add(label+" excludes "+x,!new RegExp("\\b"+x+"\\b").test(text.replace(/^#print axioms .+$/gm,"")));
 }
 const queries=t=>t.match(/^#(?:check|print axioms) .+$/gm)||[],ns=I.names.public;
 add("source ordered outputs",JSON.stringify(queries(S))===JSON.stringify(ns.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("audit ordered outputs",JSON.stringify(queries(A))===JSON.stringify(ns.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 add("two public endpoints",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(ns));
 for(let i=0;i<ns.length;i++){const d=R.declaration(S,ns[i]),l=R.declaration(A,ns[i]+"_literal");add(ns[i]+" source arity",d.groups.length===[10,1][i]);add(ns[i]+" literal arity",l.groups.length===[10,1][i]);add(ns[i]+" exact source invocation",l.body.includes(T.namespace+"."+ns[i]));add(ns[i]+" full comparison retained",I.retention.retained_tool_output.literal_comparisons[i].all_inputs&&I.retention.retained_tool_output.literal_comparisons[i].full_result);}
 add("complete audit byte reconstruction",I.reconstruction.whole_identity);
 add("twenty templates",Object.keys(T.definitions).length===20);
 for(const [n,d] of Object.entries(T.definitions)){add("complete "+n,Array.isArray(d.params)&&Array.isArray(d.ast));if(!I.names.definitions.includes(n)){const p=I.inherited[n];add("exact inherited "+n,JSON.stringify([d.params,d.ast])===JSON.stringify([p.params,p.ast]));}}
 for(const n of I.names.definitions){const d=R.defFrom(S,n);add("current raw "+n,T.definitions[n].raw_definition===d.raw.header+":= "+d.raw.body);add("current AST "+n,JSON.stringify(d.ast)===JSON.stringify(T.definitions[n].ast));}
 for(const n of I.copies){const a=R.declaration(S,n),b=R.declaration(I.parent,n);add("zero-credit header "+n,a.header===b.header);add("zero-credit body "+n,a.body===b.body);}
 const F=R.defFrom(S,"EvenHighSwitchFrame").raw.body,E=R.defFrom(S,"EvenFirstHighSwitch").raw.body,G=R.defFrom(S,"FullEvenFirstHighJoin").raw.body,P=R.declaration(S,"physical_even_switch").body,W=R.declaration(S,ns[1]).body;
 const probes=[
 ["output-only branch guards",E.includes("c<b → C c%2=0 →")],
 ["internal room",E.includes("b+1<N ∧ c+2≤b ∧")&&P.includes("have room : b+1<N := by omega")],
 ["strict same switch",F.includes("c<p ∧ p<b ∧")],
 ["entire zero prefix",F.includes("(∀ k,c≤k → k≤p → carry B k=0 ∧ carry B (N-k)=0)")],
 ["entire even strip",F.includes("(∀ k,c≤k → k<p → EvenHighStripRow B N k)")],
 ["actual switch equation",F.includes("carry B (N-1-p)=1 ∧ C p=2*B p+1")],
 ["empty tail retained",F.includes("(p+1=b ∨ 1≤sigma+rho)")],
 ["shared sigma/rho tail",F.includes("carry C k=sigma ∧ carry C (N-k)=rho")],
 ["actual tail D",F.includes("D k=(9+sigma)%10+(9+rho)%10")],
 ["actual endpoint C",F.includes("C b=B b%10+(B b+carry B (N-1-b))%10")],
 ["actual endpoint reflected C",F.includes("(C b+carry C (N-1-b))/10=rho")],
 ["actual endpoint D",F.includes("D b=(C b+sigma)%10+(C b+carry C (N-1-b))%10")],
 ["separate minima",P.includes("carry_zero_of_low_prefix B b firstB.2.2")&&P.includes("carry_zero_of_low_prefix C c firstC.2.2")],
 ["actual C-first D-small",P.includes("have small := smallD c firstC.1")],
 ["selected switch from actual reflected carry",P.includes("first_zero_one_switch (fun k => carry B (N-k)) c b")],
 ["strict c<p from next reflected zero",P.includes("have nextCOutside : carry B (N-(c+1))=0")&&P.includes("have cpStrict : c<p")],
 ["even strip physical row",P.includes("even_strip_support (B k)")&&P.includes("have small := smallD k kN")],
 ["odd switch physical row",P.includes("odd_switch_support (B p)")&&P.includes("have small := smallD p pN")],
 ["all-width induction",P.includes("have byDistance : ∀ d,p+1+d≤b → State (p+1+d)")&&P.includes("induction d with")],
 ["terminal case explicit",P.includes("by_cases terminal : p+1=b")&&P.includes("exact Or.inl terminal")],
 ["core strong induction",S.includes("induction r using Nat.strongRecOn with\n    | ind r ih =>")&&!S.includes("strong_induction_on")],
 ["whole previous actual parent",G.includes("CorrelatedFirstHighJoin N d U L ∧")],
 ["same minima universally attached",G.includes("FirstHigh B (L+1) b → FirstHigh C (L+1) c →")],
 ["same actual origin/caller",W.includes("attach origin A P U V W L i dP sameTime data canonical row")],
 ["original31 extra guards preserved",W.includes("_hGrowA,_hGrowP,_hAP,_hPU,_hP0")&&W.includes("hcB,hcC,smallD,_hPhase,_hBoundary,_hFuture")]
 ];for(const [n,p] of probes)add(n,p);
 add("parent source peer binding",JSON.parse(I.peer).source.git_blob_sha1===T.parent_source.git_blob_sha1);
 add("parent full peer binding",JSON.parse(I.peer).full_literal_audit.git_blob_sha1===T.parent_full_audit.git_blob_sha1);
 add("actual295 authority bound",H.fingerprint(I.admission).git_blob_sha1==="a5d37a3b3ea044f2c4361a4adbfa08c0a0d4e941");
 add("no reconstructed scalar raw credit",I.retention.scalar_raw_credit===0&&I.retention.scalar_reexecution===0);
 return {schema:"p196-even-first-high-current-author-comparisons-v2",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),source:T.source,full_audit:T.full_audit,old_suites:0,native:0};
}
