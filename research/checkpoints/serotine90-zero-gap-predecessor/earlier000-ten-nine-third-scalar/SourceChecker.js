function checkScalar000(input) {
 const norm=s=>s.replace(/\\s+/g,"");
 const checks=[];
 const names=["third_profile_bounds","four_output_profile","four_output_bounds","after_two_small_prefix_exclusions"];
 const calls=["a b c d x y z hP","a b c d x y z hP ha","a b c d x y z hP ha","a b c d x y z hP hn2 hn3"];
 const examples=[...input.audit.matchAll(/example([\\s\\S]*?)\\s*:=\\s*([\\s\\S]*?)(?=\\n\\nexample|\\n\\n#print)/g)];
 checks.push({name:"Four complete audit examples",pass:examples.length===4});
 for(let i=0;i<names.length;i++){
  const tag="theorem "+names[i];
  const start=input.source.indexOf(tag);
  const end=input.source.indexOf(" := by",start);
  const head=input.source.slice(start+tag.length,end);
  checks.push({name:"Exact complete contract "+names[i],pass:start>=0&&end>start&&norm(head)===norm(examples[i]?.[1]||"")&&norm(examples[i]?.[2]||"")===norm(names[i]+" "+calls[i])});
 }
 checks.push({name:"Explicit imports and no untrusted proof holes",pass:input.source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&!/\\b(sorry|admit)\\b|^\\s*(axiom|unsafe)\\b/m.test(input.source)&&input.source.includes("set_option autoImplicit false")});
 const rows=[];
 for(let a=0;a<=18;a++)for(const x of[0,1])for(const y of[0,1])for(const z of[0,1]){
  if(Math.floor((a+x)/10)!==0)continue;
  const b=2*a+x-10*Math.floor(a/10);
  if(b<0||Math.floor((b+y)/10)!==0)continue;
  const c=2*b+1+y-10*Math.floor((b+1)/10);
  if(c<0||Math.floor((c+z)/10)!==1)continue;
  const d=2*c+z-10*(Math.floor(c/10)+1);
  if(d<0)continue;
  rows.push({a,b,c,d,x,y,z});
 }
 checks.push({name:"All20 necessary scalar rows satisfy range conclusions",pass:rows.length===20&&rows.every(r=>r.a>=2&&r.a<=4&&r.d<=17)});
 const cut=rows.filter(r=>r.a!==2&&r.a!==3);
 checks.push({name:"Two excluded inputs leave exactly five correlated outputs",pass:cut.length===5&&cut.every(r=>r.a===4&&((r.b===8&&r.x===0&&r.c===17+r.y&&r.d===14+2*r.y+r.z)||(r.b===9&&r.x===1&&r.y===0&&r.c===9&&r.z===1&&r.d===9)))});
 return {status:checks.every(c=>c.pass)?"PASS_SOURCE_AND_SCALAR_ONLY":"FAIL",checks,rows,conditional_five:cut,native:false};
}
