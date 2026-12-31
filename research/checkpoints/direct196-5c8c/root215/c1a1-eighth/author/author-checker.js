function reviewC1Eighth({files,refs},pin){
 const checks=[],add=(label,ok)=>checks.push({label,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const[k,p]of Object.entries(refs.files))add("literal pin "+k,eq(pin(files[k]),p));
 const s=files.source,a=files.full,i=files.imported,p=JSON.parse(files.plan),basis=JSON.parse(files.basis),c=JSON.parse(files.contracts).contracts;
 const ns="Direct196Overflow.BCOneOneEighthTransfer",mod="P196."+ns,names=["COneOneEighthTable","c_one_one_eighth_transfer","c_one_one_eighth_bounds","c_one_one_eighth_nine_iff"];
 add("only original Foundation import",eq(s.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums"]));
 add("no placeholders",!/\b(?:sorry|admit)\b/.test(s));add("no axioms",!/^\s*(?:private\s+)?axiom\b/m.test(s));
 add("no native or metaprogram",!/\b(?:native_decide|run_cmd|run_tac|unsafe)\b/.test(s));
 add("three public theorems",eq(s.match(/^theorem \w+/gm),names.slice(1).map(n=>"theorem "+n)));
 add("one public predicate",eq(s.match(/^def \w+/gm),["def COneOneEighthTable"]));
 for(const x of c){const n=x.name.split(".").at(-1),decl=(x.kind==="theorem"?"theorem ":"def ")+n,start=s.indexOf(decl)+decl.length,end=s.indexOf(x.kind==="theorem"?" := by":" :=",start);
  add("source complete public type "+n,s.slice(start,end).trim()===x.header);
  if(x.kind==="theorem")add("audit complete type "+n,a.includes("example "+x.header+" := "+x.name+" "+x.arguments));
  else add("audit complete predicate body",a.includes(x.name+" n r p d = ("+x.body+") := rfl"));
 }
 add("all source queries",eq(s.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names));
 add("all full audit queries",eq(a.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names.map(n=>ns+"."+n)));
 add("all imported check queries",eq(i.match(/^#check .*$/gm)?.map(x=>x.split(" ").at(-1)),names.map(n=>ns+"."+n)));
 add("all imported print queries",eq(i.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names.map(n=>ns+"."+n)));
 add("counts4/0/8/4",eq(p.targets[0].source_stage_query_contract,[4,0,8,4]));
 add("full original mapR",s.includes("(mapR : ∀ i,i<n → nextColumns r n i=p i)"));
 add("full original mapP",s.includes("(mapP : ∀ i,i<n → nextColumns p n i=d i)"));
 add("same full admissible rows",s.includes("(adR : Admissible n r) (adP : Admissible n p)"));
 add("explicit eighth room",s.includes("(room : 8≤n)"));
 add("two exact nongrowing modes",s.includes("(zeroR : carry r n=0) (zeroP : carry p n=0)"));
 add("same incoming R cuts",s.includes("(lowR : carry r 7=1) (farR : carry r (n-7)=0)"));
 add("same incoming P cuts",s.includes("(lowP : carry p 7=1) (farP : carry p (n-7)=0)"));
 add("original outgoing reflected bits",s.includes("let b := carry r (n-8)")&&s.includes("let j := carry p (n-8)"));
 add("no current-row carry claim",!/\bcarry d\b/.test(s));
 for(const name of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow"])add("original primitive "+name,files.foundation.includes("theorem "+name+" ")&&s.includes(name));
 add("literal Foundation provider",eq(p.providers["P196.Foundations.LychrelDigitSums"],basis.providers["P196.Foundations.LychrelDigitSums"]));
 add("one original zero pending",Object.keys(p.providers).length===1&&Object.keys(p.pending_providers).length===0);
 add("two node one edge closure",p.node_count===2&&p.reachable_node_count===2&&p.project_import_edges===1&&eq(p.graph[mod],["P196.Foundations.LychrelDigitSums"]));
 add("exact source/audits",eq(p.targets[0].source,pin(s))&&eq(p.targets[0].audit,pin(a))&&eq(p.targets[0].imported_audit,pin(i)));
 add("exact public contracts",eq(p.targets[0].contracts,c));
 add("source-only no object",p.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
 add("same-history incoming R retained",files.same_history.includes("carry (columnSum e n) 7=1 ∧ carry (columnSum e n) (n-7)=0"));
 add("same-history incoming P retained",files.same_history.includes("carry (columnSum d n) 7=1 ∧ carry (columnSum d n) (n-7)=0"));
 add("same-history sufficient width",files.same_history.includes("12≤n ∧ ∃ e c"));
 add("no history provider added",p.same_history_supplier.imported===false&&eq(p.same_history_supplier.source,pin(files.same_history)));
 const rows=[];
 for(let x=0;x<=18;x++)for(let b=0;b<2;b++)for(let j=0;j<2;j++){
  if(Math.floor((x+b)/10)!==0)continue;
  const rLow=Math.floor((x+1)/10),y=(x+1)%10+(x+b)%10;
  if(Math.floor((y+j)/10)!==0)continue;
  const pLow=Math.floor((y+1)/10),z=(y+1)%10+(y+j)%10;
  const table=(x<=3&&rLow===0&&pLow===0&&y===2*x+1+b&&z===4*x+3+2*b+j)||(x===4&&rLow===0&&b===0&&y===9&&pLow===1&&j===0&&z===9)||(x===9&&rLow===1&&b===0&&y===9&&pLow===1&&j===0&&z===9);
  rows.push({x,y,z,rLow,pLow,b,j});
  add("new scalar recurrence tuple "+[x,b,j].join(","),table&&((x<=4||x===9)&&y<=9&&z>=3&&z<=18));
 }
 add("eighteen scalar tuples",rows.length===18);
 add("exact conditional nine tuples",eq(rows.filter(r=>r.z===9),[{x:1,y:4,z:9,rLow:0,pLow:0,b:1,j:0},{x:4,y:9,z:9,rLow:0,pLow:1,b:0,j:0},{x:9,y:9,z:9,rLow:1,pLow:1,b:0,j:0}]));
 const failures=checks.filter(x=>!x.pass);return{schema:"P196_C1A1_EIGHTH_AUTHOR_RESULT_V1",status:failures.length?"FAIL":"PASS_SOURCE_AND_NEW_SCALAR_DATA_REVIEW_NOT_LEAN_RUN",checks:checks.length,failed:failures.length,failures,results:checks,new_scalar_recurrence_tuples:rows,native_actions:0,inverse_evaluations:0,provider_replays:0};
}
