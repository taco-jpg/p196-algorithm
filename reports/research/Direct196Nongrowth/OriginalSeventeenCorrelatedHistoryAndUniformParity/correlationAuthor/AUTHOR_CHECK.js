return function check(input,H,U){
 const checks=[];const ok=(name,pass)=>checks.push({name,pass:!!pass});const norm=s=>s.replace(/\s+/g," ").trim(),b=input.bodies;
 for(const[k,s]of Object.entries(b))ok("exact body "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]));
 const ls=U.signature(b.localSource,"original24_seven_eight_correlations"),la=U.signature(b.localAudit.replace(/\bexample\b/,"theorem imported_local"),"imported_local");
 const gs=U.signature(b.globalSource,"global_not_nine_fifteen_seventeen_correlations"),ga=U.signature(b.globalAudit.replace(/\bexample\b/,"theorem imported_global"),"imported_global");
 const ps=U.signature(b.parentSource,"global_not_nine_fifteen_seventeen_original24"),old=U.signature(b.oldTable,"actual196_incoming_clock00111_two_rank_refined");
 ok("local full3",ls.names.join(",")==="tau,q,hLower");
 ok("local whole imported type",norm(ls.source_type)===norm(la.source_type));
 ok("local applied audit3",norm(b.localAudit).includes("original24_seven_eight_correlations tau q hLower"));
 ok("global original full8",gs.names.join(",")==="t,ell,W,d,e,g,hCommon,hK3");
 ok("global whole imported type",norm(gs.source_type)===norm(ga.source_type));
 ok("global applied audit8",norm(b.globalAudit).includes("global_not_nine_fifteen_seventeen_correlations t ell W d e g hCommon hK3"));
 ok("whole parent retained on same witnesses",norm(gs.returnType).startsWith(norm(ps.returnType)+" ∧"));
 const start=b.localSource.indexOf("def CorrelatedOriginal24History"),stop=b.localSource.indexOf("\ndef sevenRows",start),part=b.localSource.slice(start,stop);
 const body=part.slice(part.indexOf(":=")+2).replace(/\bq\.(c|b|f|a|e|d|C|B|U|V|W|L|r)\b/g,"$1");
 ok("complete original24 return type preserved",norm(body)===norm(old.returnType));
 ok("existing exact original endpoint full24",old.names.length===24);
 ok("all24 actual record operands",norm(b.localSource).includes("tau q.c q.b q.f q.a q.e q.d q.C q.B q.U q.V q.W q.L q.r q.hc q.hb q.hf q.ha q.he q.hd q.hL q.hr0 q.hr1 q.hcurrent"));
 ok("same older A prefix projection",b.localSource.includes("hHistory.1.1.2.1"));
 ok("same correlated quadruple projection",b.localSource.includes("hHistory.2.2.1"));
 const literal=(s,name)=>{const a=s.indexOf("def "+name),z=s.indexOf(":=",a),st=s.indexOf("[",z);if(a<0||z<0||st<0)throw Error("literal "+name);let depth=0,end=-1;for(let i=st;i<s.length;i++){if(s[i]==="[")depth++;if(s[i]==="]"&&--depth===0){end=i+1;break;}}if(end<0)throw Error("array end");return JSON.parse(s.slice(st,end).replace(/\(/g,"[").replace(/\)/g,"]"));};
 const rows=literal(b.oldTable,"retainedQuadruples"),seven=literal(b.localSource,"sevenRows"),eight=literal(b.localSource,"eightRows"),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 ok("new sevenRows copies held three-row projection",eq(seven,input.priorProjection.r7.correlatedAFBC.map(x=>x.slice(1))));
 ok("new eightRows copies held two-row projection",eq(eight,input.priorProjection.r8.correlatedAFBC.map(x=>x.slice(1))));
 ok("old retained table eleven rows",rows.length===11);
 for(let i=0;i<rows.length;i++){const p=rows[i],tr=p.slice(1);ok("new finite projection row"+i,(!eq(p[0],[9,16,11,9,14])||seven.some(x=>eq(x,tr)))&&(!eq(p[0],[9,16,11,9,15])||eight.some(x=>eq(x,tr))));}
 ok("projection uses existing quadruple list",b.localSource.includes("retainedQuadruples.all (fun p => decide"));
 ok("only new projection is decided",(/private theorem /g.exec(b.localSource)||[]).length>0&&[...b.localSource.matchAll(/^private theorem /gm)].length===1);
 ok("no old cut theorem or filter reexecution",!b.localSource.includes("checked_filter")&&!b.localSource.includes("actual196_no_cut_prefix"));
 ok("all list selectors correct",b.localSource.includes("(p.2.1, p.2.2.1, p.2.2.2) ∈ sevenRows")&&b.localSource.includes("(p.2.1, p.2.2.1, p.2.2.2) ∈ eightRows"));
 ok("exact two coefficient cases",b.localSource.includes("have hCases : q.r = 7 ∨ q.r = 8"));
 ok("upper bound comes from actual record",b.localSource.includes("have hUpper := q.hr1"));
 ok("same-record lower bound from actual original branch",b.globalSource.includes("obtain ⟨hNew, q, hdEq, hLEq, hrEq⟩")&&b.globalSource.includes("rw [hrEq]\n    exact hNew.1"));
 ok("local full3 applied to same q",b.globalSource.includes("original24_seven_eight_correlations (t - 6) q hLower"));
 ok("current-row identities and full history retained",b.globalSource.includes("exact ⟨q, hdEq, hLEq, hrEq, hCorrelations.1, hCorrelations.2⟩"));
 ok("no r6 selector",!ls.source_type.includes("= 6")&&!gs.returnType.includes("q.r = 6"));
 ok("no holes/custom axioms",!/(?:^|\s)(sorry|admit|axiom)(?:\s|$)/m.test(b.localSource+"\n"+b.localAudit+"\n"+b.globalSource+"\n"+b.globalAudit));
 const findings=[
 {topic:"scope",statement:"The full3 helper consumes one exact Original24 record and explicit7<=r. Its complete original24 conclusion is retained under a definitionally identical record substitution."},
 {topic:"reuse",statement:"All24 original theorem operands are supplied by that same record. No old saved-rank exclusion, classifier or full theorem proof is reexecuted."},
 {topic:"projection",statement:"The new Lean decide lemma checks only the finite projection of the existing eleven quadruples into three r7 rows and two r8 rows. This formalizes the already saved inspection; it is not a new independent classification."},
 {topic:"correlation",statement:"F/B/C remain correlated as triples, not independent marginal alternatives. The r7 third alternative has F4eighteen and C prefix[4,14,2,16,8]; r8 retains only the two F4nine triples."},
 {topic:"coverage",statement:"The new lower bound7 and record upper8 give an exhaustive r7/r8 split. The helper does not claim to cover r5/r6 outside that premise."},
 {topic:"original8",statement:"The new consumer preserves the full original8 parent and currentp,L; it takes the exact q produced by that branch and derives7<=q.r from its equality to the retained current coefficient."},
 {topic:"qualification",statement:"The original full24 endpoint, new helpers and new consumer have no newly claimed native verification. The correlated rows do not establish actual-orbit realization or any of the seven universal-False obligations."}
 ];
 return{schema:"root370-seven-eight-correlation-author-report-v1",status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_PASS_UNCOMPILED":"AUTHOR_SOURCE_FAIL",checks,findings,selected:{localSource:input.pins.localSource,localAudit:input.pins.localAudit,globalSource:input.pins.globalSource,globalAudit:input.pins.globalAudit},comparisons:1,failedComparisons:checks.every(x=>x.pass)?0:1,sourceConstructions:2,sourceEdits:0,nativeInvocations:0,oldClassifierReplay:0,newProjectionRows:11};
}