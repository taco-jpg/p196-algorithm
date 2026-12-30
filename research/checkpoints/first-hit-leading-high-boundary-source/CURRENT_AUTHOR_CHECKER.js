function authorBoundary(input,fingerprint,makeTypeReader){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),R=makeTypeReader();
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
 const norm=a=>R.normalizer(input.definitions)(inline(a));
 const s=input.source,a=input.audit,names=input.public_names,ds=names.map(n=>R.declaration(s,n));
 add("exact current source",same(fingerprint(s),input.source_pin));add("exact current full audit",same(fingerprint(a),input.audit_pin));
 for(let k=0;k<names.length;k++){
  const d=ds[k],l=R.declaration(a,names[k]+"_literal");
  add(names[k]+" complete arity",d.groups.length===[10,1][k]&&l.groups.length===d.groups.length);
  for(let j=0;j<d.groups.length;j++)add(names[k]+" exact input "+d.groups[j].name,d.groups[j].name===l.groups[j].name&&same(norm(d.groups[j].ast),norm(l.groups[j].ast)));
  add(names[k]+" full literal result",same(norm(d.resultAst),norm(l.resultAst)));
  add(names[k]+" actual public call",l.body.includes("P196.Research.OneEightLow111FirstHitLeadingHighBoundary."+names[k]));
  add(names[k]+" public proof has no omega",! /\\bomega\\b/.test(d.body));
 }
 const query=t=>[...t.matchAll(/^#(?:check|print axioms) (.+)$/gm)].map(x=>x[1]);
 add("ordered four source outputs",same(query(s),names.flatMap(n=>[n,n])));
 add("ordered four audit outputs",same(query(a),names.flatMap(n=>[n+"_literal",n+"_literal"])));
 add("sole current coupled-high import",same(s.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111FirstHitOddHighNineCorridorCore"]));
 const parent=R.declaration(input.parent_source,"original_first_hit_complete31_correlated_high_join");
 add("entire original first-hit parent result retained",same(norm(R.parse(ds[1].result.replace("FullHighOrderJoin N d U L","CorrelatedFirstHighJoin N d U L"))),norm(parent.resultAst)));
 const joined=R.declaration(s,"FullHighOrderJoin").body;
 add("whole parent is a result conjunct",joined.includes("CorrelatedFirstHighJoin N d U L ∧"));
 add("new condition uses those same rows at every minimal pair",joined.includes("FirstHigh B (L+1) b → FirstHigh C (L+1) c →"));
 add("no new high witness is selected in global proof",!ds[1].body.includes("exists_first_high"));
 const goal=R.declaration(s,"LeadingHighBoundary").body;
 add("b<c is conclusion-only",goal.includes("b<c →")&&!ds[1].groups.some(x=>x.name==="before"));
 add("positive predecessor index is retained",goal.includes("0<b"));
 add("further room is retained",goal.includes("b+1<N"));
 add("incoming physical carry states retained",goal.includes("carry B b=0 ∧ carry C b=0 ∧ carry B (N-b)=1"));
 add("adjacent source coefficient is actual b minus one",goal.includes("B (b-1)=0 ∨ B (b-1)=1"));
 add("first high restricted to exact low group",goal.includes("B b=10 ∨ B b=11 ∨ B b=12"));
 add("fourteen exception and same C are retained",goal.includes("B b=14 ∧ C b=9"));
 for(const n of input.utility_names){const x=R.declaration(s,n),y=R.declaration(input.parent_source,n);add(n+" reused complete header",x.header===y.header);add(n+" reused complete proof",x.body===y.body);}
 const p=R.declaration(s,"physical_leading_boundary").body;
 add("positivity derived from actual flat B",p.includes("flatB.symm.trans falseEq"));
 add("room derived from minimal reflected high",p.includes("first_high_le_reflection")&&p.includes("have room : b+1<N := by omega"));
 add("first B low prefix used",p.includes("carry_zero_of_low_prefix B b firstB.2.2"));
 add("independent first C low prefix used",p.includes("carry_zero_of_low_prefix C c firstC.2.2"));
 add("previous physical index exactly b minus one",p.includes("let p := b-1"));
 add("reflected index equality explicitly typed",p.includes("have previousIndex : N-1-p=N-b"));
 add("previous C reflection uses the SAME next coefficient",p.includes("carry C (N-1-p)=(C b+carry C (N-1-b))/10"));
 add("both D-small physical columns used",p.includes("smallD p pN")&&p.includes("smallD b firstB.1"));
 add("both C-low physical columns follow from first C",p.includes("firstC.2.2 b before")&&p.includes("firstC.2.2 p pC"));
 add("global parent invoked once",(ds[1].body.match(/original_first_hit_complete31_correlated_high_join hnot/g)||[]).length===1);
 add("original31 B/C/D guards retained in actual call",ds[1].body.includes("hcB,hcC,smallD")&&ds[1].body.includes("hB,_hWV,_hLW"));
 add("complete18 template bodies provided",Object.keys(input.definitions).length===18&&Object.values(input.definitions).every(x=>x.params&&x.ast));
 add("source no prohibited proof mechanism",! /\\b(sorry|admit|native_decide)\\b|^\\s*(axiom|unsafe)\\b/m.test(R.strip(s)));
 add("new scalar DATA retained without rerunning",input.scalar_data.rows.length===360&&input.scalar_data.rows.every(x=>x.pass));
 add("source-only status explicit",input.status==="SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING");
 return{schema:"p196-first-leading-high-boundary-current-author-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,checks};
}
