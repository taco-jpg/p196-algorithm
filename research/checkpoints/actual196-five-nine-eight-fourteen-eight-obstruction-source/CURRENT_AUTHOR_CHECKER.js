function checkCurrentGuarded598(I) {
 const out=[];
 const observe=(name,pass,details=null)=>out.push({name,pass:!!pass,details});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rawDecl=(body,name)=>{
  const m=new RegExp("^(?:private )?theorem\\s+"+name+"\\b","m").exec(body);
  if(!m)throw Error("missing raw declaration "+name);
  const tail=body.slice(m.index),next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(tail.slice(m[0].length));
  return tail.slice(0,next?m[0].length+next.index:tail.length).trim();
 };
 const queries=s=>(s.match(/^#(?:check|print axioms) .+$/gm)||[]);
 const count=(s,x)=>s.split(x).length-1;
 try {
  const R=(0,eval)(I.reader+"\nmakeTypeReader()");
  const E=(0,eval)(I.adapter+"\nexpandListLiterals");
  const H=(0,eval)(I.hash+"\n({fingerprint})");
  const N=R.normalizer({Canonical:R.defFrom(I.canonical,"Canonical")});
  const source=E(R.strip(I.source.body)),audit=E(R.strip(I.audit.body));
  observe("sole direct import",I.source.body.startsWith("import Actual196FiveNineEightEarlierHeadRefinementCore\n")&&(I.source.body.match(/^import /gm)||[]).length===1);
  observe("source public theorem inventory",same((R.strip(I.source.body).match(/^theorem \w+/gm)||[]).map(x=>x.slice(8)),I.names));
  observe("source private theorem inventory",(R.strip(I.source.body).match(/^private theorem /gm)||[]).length===10);
  observe("no proof bypass or new axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(I.source.body)));
  observe("no unsupported induction or tactic spelling",!/\b(?:by_contra|le_rfl)\b|Nat\.strong_induction_on/.test(R.strip(I.source.body)));
  observe("no reserved local binder",!/\b(?:have|let|intro)\s+(?:prefix|repeat|matches|match)\b/.test(R.strip(I.source.body)));
  observe("source options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 16000","set_option maxHeartbeats 4000000"].every(x=>I.source.body.includes(x)));
  observe("literal options exact",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 16000","set_option maxHeartbeats 4000000"].every(x=>I.audit.body.includes(x)));
  for(let k=0;k<I.names.length;k++){
   const name=I.names[k],s=R.declaration(source,name),a=R.declaration(audit,name+"_literal");
   observe(name+" complete arity",s.groups.length===I.arities[k]&&a.groups.length===I.arities[k],{source:s.groups.length,audit:a.groups.length});
   for(let j=0;j<s.groups.length;j++)observe(name+" input "+j,s.groups[j].name===a.groups[j].name&&same(N(s.groups[j].ast),N(a.groups[j].ast)),{name:s.groups[j].name});
   observe(name+" complete literal result",same(N(s.resultAst),N(a.resultAst)));
   observe(name+" literal exact application",a.body.replace(/\s+/g," ").trim()==="by exact "+I.namespace+"."+name+" "+s.groups.map(g=>g.name).join(" "));
  }
  observe("source full query order",same(queries(I.source.body),I.names.flatMap(n=>["#check "+n,"#print axioms "+n])));
  observe("literal full query order",same(queries(I.audit.body),I.names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
  const current=R.declaration(source,I.names[1]);
  const parent=R.declaration(E(R.strip(I.parent.body)),I.parentName);
  const original=R.declaration(E(R.strip(I.originalParent.body)),I.parentName);
  for(let j=0;j<10;j++)observe("original598 input "+j,current.groups[j].name===parent.groups[j].name&&same(N(current.groups[j].ast),N(parent.groups[j].ast)));
  observe("parent preactivation complete type unchanged",same(parent.groups,original.groups)&&same(parent.resultAst,original.resultAst));
  const projected=JSON.parse(JSON.stringify(current.resultAst));
  const e=projected[3][3],f=e[4];
  observe("same selected e/f scope",e[0]==="bind"&&e[1]==="∃"&&e[2]==="e"&&f[0]==="bind"&&f[1]==="∃"&&f[2]==="f");
  let inner=f[4],parts=[];
  while(inner[0]==="op"&&inner[1]==="∧"){parts.push(inner[2]);inner=inner[3];}
  parts.push(inner);
  observe("whole ten-field parent plus one guard",parts.length===11,{fields:parts.length});
  const added=parts.pop();let retained=parts.pop();while(parts.length)retained=["op","∧",parts.pop(),retained];f[4]=retained;
  observe("entire original parent result retained at same witnesses",same(N(projected),N(parent.resultAst)));
  observe("new guard is conclusion-only actual f column three",added[0]==="op"&&added[1]==="→"&&same(N(added[2]),N(R.parse("columnSum f (L-1) 3=2"))));
  const b=rawDecl(I.source.body,I.names[1]);
  observe("parent supplier called exactly once",count(b,I.parentName+"\n")===1);
  observe("same selected e/f retained by reconstruction",b.includes("canF,growF,mapF,options,headF,refined,?_"));
  observe("fifth-column correlation derived internally",b.includes("have fourthF : q 4=4 ∨ q 4=13")&&b.includes("growing_nine_five_last q K admissible")&&b.includes("growing_six_four_last q K admissible"));
  observe("actual t-3 predecessor retained",b.includes("previous_high_head (t-2) K f")&&b.includes("Canonical (orbit 196 (t-3)) g K"));
  observe("actual t-4 predecessor retained",b.includes("(t-3) K v g hK vCases canG rowG")&&b.includes("Canonical (orbit 196 (t-4)) h K"));
  observe("time four derived from actual width",b.includes("actual_width_four_positive\n      (t-3) K g")&&b.includes("have timeFour : 4≤t := by omega"));
  observe("all g/h fields reconstructed together",b.includes("⟨timeFour,g,h,canG,flatG,mapG,gCases,canH,flatH,mapH,headH⟩"));
  for(const n of ["image_prefix","actual_empty_prefix"])observe(n+" exact corrected296 copy",rawDecl(I.source.body,n)===rawDecl(I.copyParent.body,n));
  observe("measured copied ending corrected",rawDecl(I.source.body,"actual_empty_prefix").includes("simp only [empty,List.not_mem_nil] at member"));
  observe("new empty membership endings in place",count(I.source.body,"simp only [table,List.not_mem_nil] at member")===2);
  observe("no empty-membership simpa endings",!/\bsimpa only \[(?:empty|table),List\.not_mem_nil\] using/.test(I.source.body));
  observe("high-head actual predecessor derives width",rawDecl(I.source.body,"previous_high_head").includes("forward_head_gt_ten_nongrowing")&&rawDecl(I.source.body,"previous_high_head").includes("have sameWidth : K=L"));
  observe("fourteen obstruction uses exact nine-zero suffix",rawDecl(I.source.body,I.names[0]).includes("[[7,4,9,0]]")&&rawDecl(I.source.body,I.names[0]).includes("actual_seven_four_nine_zero_impossible"));
  observe("seven-four-zero proof retains nongrowing and growing cases",rawDecl(I.source.body,"actual_seven_four_nine_zero_impossible").includes("noOverflowPred [7,4,9,0]")&&rawDecl(I.source.body,"actual_seven_four_nine_zero_impossible").includes("overflowTailPred [4,9,0]"));
  observe("growing five-column obstruction retains 11/16",rawDecl(I.source.body,"growing_five_thirteen_seventeen_ten_impossible").includes("(vCases : v=11 ∨ v=16)")&&rawDecl(I.source.body,"growing_five_thirteen_seventeen_ten_impossible").includes("[13,17,10,16]"));
  observe("no unrestricted actual seven-four claim",!/^theorem actual_seven_four_impossible\b/m.test(I.source.body));
  const canonFromFoundation=I.foundation.body.slice(I.foundation.body.indexOf("def Canonical"),I.foundation.body.indexOf("/-- Every positive natural number"));
  observe("Canonical template is exact Foundation definition",canonFromFoundation.replace(/\s+/g,"").trim()===I.canonical.replace(/\s+/g,"").trim());
  for(const a of I.apiHeaders){const origin=I.origins.find(x=>x.pin.git_blob_sha1===a.source.git_blob_sha1);observe("complete API header "+a.name,!!origin&&origin.body.includes(a.header));}
  for(const p of I.providers)observe("selected actual598 source identity "+p.module,p.currentSource.git_blob_sha1===p.raw_source.git_blob&&p.currentSource.bytes===p.raw_source.bytes&&p.currentSource.sha256===p.raw_source.sha256);
  for(const origin of I.origins){const fp=H.fingerprint(origin.body);observe("whole origin "+origin.name,fp.git_blob_sha1===origin.pin.git_blob_sha1&&fp.bytes===origin.pin.bytes&&fp.sha256===origin.pin.sha256);}
  observe("new sixteen-tail observation agrees",I.tail.equal&&I.tail.got.length===16&&same(I.tail.got,I.tail.expected));
  return {schema:"P196_CURRENT_AUTHOR_COMPARISONS_V1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out.length,observations:out,native:false,old_suite:false,provider_execution:false};
 } catch(e) {return {schema:"P196_CURRENT_AUTHOR_COMPARISONS_V1",status:"OBSERVER_ERROR",error:String(e),checks:out.length,observations:out,native:false};}
}