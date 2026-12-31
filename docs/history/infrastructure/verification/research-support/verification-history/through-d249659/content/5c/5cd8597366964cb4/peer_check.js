function checkWidthCoreSource(source, full, imported) {
  const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
  const expected=["qS","qR","qP","K","room","adS","adR","mapS","mapR","oneS","zeroR","headS","lowS","headR","lowR","headP","lowP","farR","farP"];
  check("only foundation and Lean imports",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import Lean","import P196.Foundations.LychrelDigitSums"]));
  check("one public theorem",(source.match(/^theorem /gm)||[]).length===1);
  check("two private scalar contexts",(source.match(/^private theorem /gm)||[]).length===2);
  check("no excluded proof escapes",!/\b(sorry|admit|axiom|native_decide)\b/.test(source));
  check("same complete S and R maps",source.includes("(mapS : ∀ i,i<K+1 → nextColumns qS K i=qR i)")&&source.includes("(mapR : ∀ i,i<K+1 → nextColumns qR (K+1) i=qP i)"));
  check("P admissibility derived",source.includes("admissible_next qR (K+1) adR")&&source.includes("admissible_congr (K+1) (nextColumns qR (K+1)) qP"));
  check("only 13 through16 discharged",source.includes("K=13 ∨ K=14 ∨ K=15 ∨ K=16"));
  check("K13 uses physical center parity",source.includes("adS.2.2.2.2 6"));
  check("K14 uses original overflow center",source.includes("even_center_overflow qS 7 oneS"));
  check("K15 reflects the SAME R and P",source.includes("qR 7=qR 8")&&source.includes("qP 7=qP 8"));
  check("K16 reflects the SAME R and P",source.includes("qR 7=qR 9")&&source.includes("qP 7=qP 9"));
  check("K16 source center and P center original",source.includes("even_center_overflow qS 8 oneS")&&source.includes("odd_center_no_overflow qR 8 zeroR"));
  check("full19 ordered call",full.includes("neutral_seventh_source_width "+expected.join(" ")));
  check("one full axiom query",(full.match(/^#print axioms /gm)||[]).length===1);
  check("one imported axiom query",(imported.match(/^#print axioms /gm)||[]).length===1);
  const scalar=[];
  for(const x of Array.from({length:19},(_,i)=>i)){
    const b=Math.floor((x+1)/10),u=(x+1)%10+(11+b)%10,c=Math.floor(u/10),rEnd=Math.floor((u+c)/10),p=u%10+(u+c)%10,d=Math.floor(p/10),pEnd=Math.floor((p+d)/10);
    scalar.push({width:15,x,b,u,c,rEnd,p,d,pEnd});
    const a=b,b2=Math.floor((x+a)/10),u2=(x+1)%10+(11+b2)%10,v=2*((x+a)%10),c2=Math.floor(u2/10),e=Math.floor((v+c2)/10),re=Math.floor((u2+e)/10),p2=u2%10+(u2+e)%10,w=2*((v+c2)%10),d2=Math.floor(p2/10),f=Math.floor((w+d2)/10),pe=Math.floor((p2+f)/10);
    scalar.push({width:16,x,a,b:b2,u:u2,v,c:c2,e,rEnd:re,p:p2,w,d:d2,f,pEnd:pe});
  }
  check("38 new scalar contexts no joint endpoint1",scalar.every(x=>!(x.rEnd===1&&x.pEnd===1)));
  check("K16 center relation and equal source carries",scalar.filter(x=>x.width===16).every(x=>x.a===x.b&&x.v+4===2*x.u));
  check("K15 large u implies small P",scalar.filter(x=>x.width===15&&x.rEnd===1).every(x=>x.u>=10&&x.p<=3));
  const begin=source.indexOf("theorem neutral_seventh_source_width");
  const sourceHeader=source.slice(begin,source.indexOf(":=",begin)).replace("theorem neutral_seventh_source_width","example").trim();
  const fullHeader=full.slice(full.indexOf("example"),full.indexOf(":=")).trim();
  check("full public19 contract byte-literal",sourceHeader===fullHeader);
  return {schema:"p196-physical-width-distinct-peer-check-v1",status:"SOURCE_API_PEER_NOT_LEAN",checks,scalar,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_invocations:0,original240_cases_reexecuted:0};
}
