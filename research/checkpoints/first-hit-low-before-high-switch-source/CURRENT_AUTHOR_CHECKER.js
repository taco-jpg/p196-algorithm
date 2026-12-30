function checkLowBeforeHighAuthor(I,H,R){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),S=I.source,A=I.audit,T=I.types,N=I.names;
 for(const [n,raw,pin] of [["source",S,T.source],["audit",A,T.full_audit]]){const f=H.fingerprint(raw);for(const k of ["bytes","sha256","git_blob_sha1"])add(n+" "+k,f[k]===pin[k]);}
 add("sole exact B14 import",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111FirstHitFourteenNineCorridorCore"]));
 add("audit exact current import",JSON.stringify(A.match(/^import .+$/gm))===JSON.stringify(["import "+N.module]));
 for(const [label,raw] of [["source",S],["audit",A]]){for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])add(label+" option "+o,raw.includes("set_option "+o));for(const bad of ["sorry","admit","axiom","native_decide"])add(label+" excludes "+bad,!new RegExp("\\b"+bad+"\\b").test(raw.replace(/^#print axioms .+$/gm,"")));}
 const q=raw=>raw.match(/^#(?:check|print axioms) .+$/gm)||[];
 add("source ordered four outputs",JSON.stringify(q(S))===JSON.stringify(N.public.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("audit ordered four outputs",JSON.stringify(q(A))===JSON.stringify(N.public.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 add("two exact public endpoints",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(N.public));
 for(let i=0;i<N.public.length;i++){const d=R.declaration(S,N.public[i]),l=R.declaration(A,N.public[i]+"_literal"),c=I.literal[i];add(N.public[i]+" source arity",d.groups.length===[10,1][i]);add(N.public[i]+" literal arity",l.groups.length===[10,1][i]);add(N.public[i]+" retained full inputs",c.all_inputs);add(N.public[i]+" retained full conclusion",c.full_result);add(N.public[i]+" exact literal source invocation",l.body.includes(N.namespace+"."+N.public[i]));}
 add("twenty-six complete reached templates",Object.keys(T.definitions).length===26&&T.reached.length===26);
 for(const [n,d] of Object.entries(T.definitions)){add("complete template "+n,Array.isArray(d.params)&&Array.isArray(d.ast));if(!N.definitions.includes(n))add("exact inherited template "+n,JSON.stringify([d.params,d.ast])===JSON.stringify([I.inherited[n].params,I.inherited[n].ast]));}
 for(const n of N.definitions){const d=R.defFrom(S,n);add("current raw "+n,T.definitions[n].raw_definition===d.raw.header+":= "+d.raw.body);add("current AST "+n,JSON.stringify(T.definitions[n].ast)===JSON.stringify(d.ast));}
 for(const copy of I.copies){const d=R.declaration(S,copy.name),p=R.declaration(I.origins[copy.origin.git_blob_sha1],copy.name);add("zero-credit header "+copy.name,d.header===p.header);add("zero-credit body "+copy.name,d.body===p.body);}
 const E=R.defFrom(S,"LowBeforeHighSwitch").raw.body,F=R.defFrom(S,"LowBeforeHighSwitchFrame").raw.body,G=R.defFrom(S,"FullLowBeforeHighJoin").raw.body,P=R.declaration(S,"physical_low_before_high_switch").body,W=R.declaration(S,N.public[1]).body;
 const probes=[
 ["B10/11/12 only output guard",E.includes("b<c → (B b=10 ∨ B b=11 ∨ B b=12) →")],
 ["old preceding0/1 retained",E.includes("(B (b-1)=0 ∨ B (b-1)=1)")],
 ["same internally selected p",F.includes("b≤p ∧ p<c ∧")],
 ["complete small-C strip",F.includes("(∀ k,b≤k → k≤p →")&&F.includes("C k≤4 ∧ carry C k=0 ∧ carry C (N-k)=0")],
 ["actual B row retained",F.includes("C k=(B k+carry B k)%10+(B k+carry B (N-1-k))%10")],
 ["strict earlier C-reflection zero",F.includes("(∀ k,b≤k → k<p → carry C (N-1-k)=0 ∧ D k=2*C k)")],
 ["actual switch D odd row",F.includes("carry C (N-1-p)=1 ∧ D p=2*C p+1")],
 ["tail includes possible empty strict interval",F.includes("(∀ k,p<k → k<c →")&&!F.includes("p+1<c ∧")],
 ["all shared reflected-C tail states",F.includes("(∀ k,p<k → k≤c → carry C k=0 ∧ carry C (N-k)=1)")],
 ["exact tail B graph",F.includes("NineCarryStep (B k) (carry B k) (carry B (N-k))")],
 ["paired B14/4 continuation",F.includes("(B k=14 → carry B k=0 → B (k+1)=14)")&&F.includes("(B k=4 → carry B k=1 → B (k+1)=4)")],
 ["actual endpoint bounds",F.includes("c+1<N ∧ 10≤C c ∧ C c≤14")],
 ["actual endpoint D correlation",F.includes("D c=2*(C c-10)+carry C (N-1-c)")],
 ["existing leading boundary consumed",P.includes("same_leading_high_boundary B N b c")],
 ["first C low prefix remains same",P.includes("carry_zero_of_low_prefix C c firstC.2.2")],
 ["switch selected from actual C carries",P.includes("first_zero_one_switch (fun k => carry C (N-k)) b c")],
 ["room derived from actual symmetry",P.includes("first_high_le_reflection C N c")&&P.includes("have room : c+1<N := by omega")],
 ["actual strip D-small",P.includes("have value := smallD k kN")&&P.includes("low_c_zero_reflection (C k)")],
 ["actual tail carry induction",P.includes("have byDistance : ∀ d,p+1+d≤c → carry C (N-(p+1+d))=1")&&P.includes("induction d with")],
 ["exact original31/B14 parent retained",G.includes("FullFourteenNineJoin N d U L ∧")],
 ["same actual first-hit attachment",W.includes("original_first_hit_complete31_fourteen_nine_join hnot")&&W.includes("attach origin A P U V W L i dP sameTime data canonical row")],
 ["all original31 extra guards retained",W.includes("_hGrowA,_hGrowP,_hAP,_hPU,_hP0")&&W.includes("hcB,hcC,smallD,_hPhase,_hBoundary,_hFuture")],
 ["bounded Nat case proof avoids new finite-forall synthesis",R.declaration(S,"small_c_step").body.includes("rcases qCases with")&&R.declaration(S,"initial_low_c").body.includes("rcases qCases with")]
 ];for(const [n,p] of probes)add(n,p);
 const peer=JSON.parse(I.peer);
 add("actual parent source peer",peer.candidate.git_blob_sha1===T.parent_source.git_blob_sha1);
 add("actual parent full peer",peer.full_audit.git_blob_sha1===T.parent_full_audit.git_blob_sha1);
 add("new DATA whole identity",H.fingerprint(I.data_raw).git_blob_sha1===I.data_pin.git_blob_sha1);
 add("retained new88 scalar implication summary",I.data.summary.new_scalar_cells===88&&I.data.summary.applicable===29&&I.data.summary.failures===0);
 add("physical control explicitly not actual membership",I.data.reduced_physical_witness.qualification.includes("No Original31Data, actual196 membership"));
 return{schema:"p196-low-before-high-current-author-comparisons-v1",source:T.source,full_audit:T.full_audit,rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),old_suites:0,native:0};
}
