function reviewTenThird(d,H){
 const checks=[],check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim();
 const x=JSON.parse(d.types),api=JSON.parse(d.api),admission=JSON.parse(d.admission),desc=JSON.parse(d.descriptor),R=new Function(x.reader.text+";return makeTypeReader();")(),nat=new Function(x.nat_annotation_utility.text+";return nat;")(),N=a=>R.normalizer(x.definitions)(nat(a)),sources=new Map([d.source,d.foundation,d.temporal,d.second].map(v=>[H.fingerprint(v).git_blob_sha1,v]));
 function pin(label,s,p){check(label,same(H.fingerprint(s),p));}
 function privateBody(s,name){const c=R.strip(s),m=new RegExp("^private theorem\\s+"+name+"\\b","m").exec(c);if(!m)throw Error("missing private "+name);const begin=c.indexOf(":= by",m.index);if(begin<0)throw Error("private proof "+name);const rest=c.slice(begin+3),next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,next?next.index:rest.length).trim();}

 function rawHeader(s,name){const c=R.strip(s),m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(c);if(!m)throw Error("missing "+name);const start=m.index,end=c.indexOf(":=",start);if(end<0)throw Error("header "+name);return c.slice(start,end).trim();}
 pin("current source",d.source,x.source);pin("complete audit",d.audit,x.audit);pin("reader",x.reader.text,x.reader.pin);pin("Nat annotation utility",x.nat_annotation_utility.text,x.nat_annotation_utility.pin);
 check("exact twelve original and current definitions",Object.keys(x.definitions).length===12&&Object.keys(x.definition_origins).length===12);
 for(const [name,v]of Object.entries(x.definitions)){
  const origin=x.definition_origins[name],s=sources.get(origin.source.git_blob_sha1);check("defining source "+name,!!s&&same(H.fingerprint(s),origin.source)&&origin.selector==="def "+name);
  const actual=R.defFrom(s,name);check("whole definition template "+name,same(v.params,actual.params)&&same(nat(v.ast),nat(actual.ast)));
  check("raw defining text "+name,ws(v.raw_definition)===ws(actual.raw.header+":="+actual.raw.body));
 }
 for(const original of x.original_computational_definitions){pin("computational origin "+original.name,d.temporal,original.source);check("original computational definition "+original.name,d.temporal.includes(original.raw_definition)&&!x.definitions[original.name]);}
 check("accepted exact direct parent",admission.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&admission.module==="Actual196OuterTenReturnSecondColumnsCore"&&admission.source.git_blob_sha1===H.fingerprint(d.second).git_blob_sha1);
 pin("direct parent admission",d.admission,api.accepted_direct_parent.admission);
 const names=["same_three_consecutive_ten_return_source","same_four_consecutive_ten_return_source","same_actual196_outer_ten_temporal_third_descent"],arities=[4,5,5],ns="P196.Research.Actual196OuterTenReturnThirdColumns",c=R.strip(d.source),a=R.strip(d.audit);
 check("exact public source exports",same([...c.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names));
 check("exact public literal exports",same([...a.matchAll(/^theorem\s+(\w+)/gm)].map(v=>v[1]),names.map(n=>n+"_literal")));
 check("one admitted direct import",same([...c.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),["Actual196OuterTenReturnSecondColumnsCore"]));
 check("one target audit import",same([...a.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),["Actual196OuterTenReturnThirdColumnsCore"]));
 const reached=new Set();function reach(ast){if(!Array.isArray(ast))return;if(ast[0]==="id"&&x.definitions[ast[1]]&&!reached.has(ast[1])){reached.add(ast[1]);reach(x.definitions[ast[1]].ast);}for(const t of ast)if(Array.isArray(t))reach(t);}
 for(let i=0;i<names.length;i++){
  const name=names[i],s=R.declaration(d.source,name),l=R.declaration(d.audit,name+"_literal"),m=x.interfaces[i];
  check("whole input arity "+name,s.groups.length===arities[i]&&l.groups.length===arities[i]&&m.arity===arities[i]&&m.groups.length===arities[i]);
  for(let j=0;j<s.groups.length;j++){
   check("exact full input "+name+"/"+j,s.groups[j].name===l.groups[j].name&&same(N(s.groups[j].ast),N(l.groups[j].ast)));
   check("bound metadata input "+name+"/"+j,m.groups[j].name===s.groups[j].name&&same(R.parse(m.groups[j].original),s.groups[j].ast)&&same(R.parse(m.groups[j].full),l.groups[j].ast));reach(s.groups[j].ast);
  }
  check("complete expanded output "+name,same(N(s.resultAst),N(l.resultAst)));
  check("bound result metadata "+name,same(R.parse(m.source_result),s.resultAst)&&same(R.parse(m.full_result),l.resultAst));
  check("literal calls exact original theorem "+name,ws(l.body)===ws("by exact "+ns+"."+name+" "+s.groups.map(g=>g.name).join(" ")));reach(s.resultAst);
 }
 check("all eleven reachable definitions expanded",reached.size===11&&!reached.has("TenReturnSecondData"));
 for(const [tag,s,namespace,suffix]of [["source",c,ns,""],["audit",a,ns+"LiteralAudit","_literal"]]){
  check("ordered six queries "+tag,same(s.split("\n").map(v=>v.trim()).filter(v=>v.startsWith("#")),names.flatMap(n=>["#check "+namespace+"."+n+suffix,"#print axioms "+namespace+"."+n+suffix])));
  check("fixed options "+tag,same([...s.matchAll(/^set_option[^\n]+/gm)].map(v=>ws(v[0])),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 4000000"]));
  check("no proof bypass "+tag,!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|#eval|#reduce/.test(s));
 }
 check("exact API inventory",api.apis.length===10);
 for(const h of api.apis){const s=sources.get(h.source.git_blob_sha1),name=h.qualified_name.split(".").at(-1);check("whole original API "+h.qualified_name,!!s&&same(H.fingerprint(s),h.source)&&ws(rawHeader(s,name))===ws(h.complete_header));}
 check("six copied helpers only",api.copies.length===6);
 for(const h of api.copies){check("whole copied helper "+h.name,d.source.includes(h.whole_original_declaration)&&d.second.includes(h.whole_original_declaration)&&same(H.fingerprint(h.whole_original_declaration),h.current_pin)&&h.new_mathematical_credit===0);}
 function replaceName(ast,from,to){if(!Array.isArray(ast))return ast;if(ast[0]==="id"&&ast[1]===from)return["id",to];return ast.map(v=>Array.isArray(v)?replaceName(v,from,to):v);}
 const parent=R.declaration(d.second,"same_actual196_outer_ten_temporal_second_descent"),child=R.declaration(d.source,names[2]);
 check("original temporal inputs unchanged",same(child.groups.map(v=>({name:v.name,type:N(v.ast)})),parent.groups.map(v=>({name:v.name,type:N(v.ast)}))));
 check("whole original temporal exterior retained",same(N(replaceName(child.resultAst,"TenReturnThirdData","TenReturnSecondData")),N(parent.resultAst)));
 const old=x.definitions.TenReturnSecondData.ast,added=x.definitions.TenReturnThirdData.ast;function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
 check("same two temporal binders",old[0]==="bind"&&old[1]==="∃"&&added[0]==="bind"&&added[1]==="∃"&&old[2]===added[2]&&old[4][0]==="bind"&&added[4][0]==="bind"&&old[4][2]===added[4][2]);
 const op=ands(old[4][4]),np=ands(added[4][4]);check("all eight previous witness fields retained",op.length===8&&np.length===10&&op.every((v,i)=>same(N(v),N(np[i]))));
 const physical=privateBody(d.source,"same_actual_ten_return_third_projection");
 check("four actual reflected bits selected internally",["let e := carry (ActualColumns s)","let f := carry (ActualColumns (s+1))","let g := carry (ActualColumns (s+2))","let h := carry (ActualColumns (s+3))"].every(t=>physical.includes(t)));
 check("four actual bit bounds supplied",["actual_third_inner_bit s","actual_third_inner_bit (s+1)","actual_third_inner_bit (s+2)","actual_third_inner_bit (s+3)"].every(t=>physical.includes(t)));
 check("source third room derived from positive actual time",physical.includes("actual_ten_time_positive s sHead")&&c.includes("change (7 : Nat)=10 at head"));
 check("exact low carry in every flat third row",c.includes("let r2 := (p2+p1/10)%10+(p2+f)%10")&&c.includes("let q2 := (r2+r1/10)%10+(r2+g)%10")&&c.includes("let u2 := (q2+q1/10)%10+(q2+h)%10"));
 check("all eight physical rows close same projection",physical.includes("pOne pTwo rOne rTwo qOne qTwo uOne uTwo"));
 check("three returns retain complete two-return parent",R.declaration(d.source,names[0]).body.includes("refine ⟨parent,?_⟩"));
 check("four returns retain complete three-return parent",R.declaration(d.source,names[1]).body.includes("refine ⟨earlier,stable_of_not_exception"));
 check("same temporal witness reconstructed",child.body.includes("⟨width,columns,history,steps,r,count,time,entry,heads,edges,\n    entryWidth,first,transitions,sources,?_,?_⟩"));
 check("third and fourth edge clocks exact",child.body.includes("exact edges (j+2) before")&&child.body.includes("exact edges (j+3) before"));
 check("new finite laws use ordinary kernel terms",["4","5","13","14"].every(v=>privateBody(d.source,"source_"+v+"_closed").trim()==="by\n  unfold ThirdSourceSupport thirdProjection\n  decide"));
 check("no cycle-to-history or finite-count assertion",!/\b(?:count≤|count<|count ≤|count <|False := by)/.test(child.result)&&desc.qualification.includes("no finite count bound"));
 return{schema:"p196-root-genuine-outer-ten-third-source-evidence-v1",status:"PASS_CURRENT_EXACT_SOURCE_AND_COMPLETE_LITERAL_INTERFACES",checks,current_comparisons:checks.length,source:H.fingerprint(d.source),full_literal_audit:H.fingerprint(d.audit),interfaces:names.map((name,i)=>({name,arity:arities[i]})),source_query_count:6,full_query_count:6,reached_templates:11,definitions_bound:12,old_suites_repeated:0,experiment_reruns:0,native_execution:0,provider_execution:0};
}