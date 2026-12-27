function incoming(y) {
  const out=[];
  for(const growth of [0,1]){
    function go(prefix,lo,hi,low,high){
      const i=prefix.length;
      if(i===y.length){out.push({growth,prefix,low,high});return;}
      for(let x=(i===0?1:0);x<=18;x++)for(let b=0;b<=1;b++){
        const a=Math.floor((x+lo)/10);
        if(Math.floor((x+b)/10)!==hi)continue;
        const emit=growth===0?2*x+lo+b-10*(a+hi):
          i===0?x+1-10*a:(x+lo)%10+(prefix[i-1]+hi)%10;
        if(emit!==y[i])continue;
        go([...prefix,x],a,b,[...low,a],[...high,b]);
      }
    }
    go([],0,growth,[0],[growth]);
  }
  return out;
}
function checkObstruction(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const S=I.source,A=I.audit,names=Object.keys(I.raw_types);
 add("single Foundation import",(S.match(/^import .+$/gm)||[]).join("")==="import P196.Foundations.LychrelDigitSums");
 add("two exact public endpoints",JSON.stringify([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(names));
 add("no proof holes or new axioms",!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\b|#eval/m.test(S+A));
 add("eleven private helpers retained literally",I.helper_names.length===11&&S.includes(I.helpers));
 add("same actual canonical input",S.includes("Canonical (orbit 196 k) d W"));
 add("strict source options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 add("strict earlier actual predecessor",S.includes("actual_predecessor k W d hk hcanon hW"));
 add("actual predecessor all four joins",[0,1,2,3].every(i=>S.includes("((hjoin "+i+" (by omega)).trans h"+i+")")));
 add("growing corrected third prefix",S.includes("have hp2 : p 2 = 4+9*b"));
 add("growing contradiction uses fourth",S.includes("rw [h3,hp2] at he3\n    omega"));
 add("nongrowing fourth uses low1 high0",S.includes("ng_cell p L 3 1 0 0"));
 add("no fixed finite orbit window",!S.includes("Fin ")&&!S.includes("first_steps")&&!S.includes("interval_cases"));
 const examples=[...A.matchAll(/example/g)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 names.forEach((n,i)=>{
  const start=S.indexOf("theorem "+n)+("theorem "+n).length,raw=S.slice(start,S.indexOf(":=",start));
  add("full type literal "+n,raw===I.raw_types[n]&&raw===examples[i]);
  add("full caller "+n,A.includes("exact "+I.module+"."+n+"\n    "+I.callers[i].join(" ")));
  add("axiom print "+n,[S,A].every(x=>x.includes("#print axioms "+I.module+"."+n)));
 });
 add("exact caller counts",I.callers[0].length===8&&I.callers[1].length===9);
 const all=incoming([10,3,8,0]),first=incoming([10,3,8]);
 add("complete four-cell no incoming",all.length===0);
 const ng=first.filter(x=>x.growth===0),g=first.filter(x=>x.growth===1);
 add("nongrowing exact first three",ng.length===1&&JSON.stringify(ng[0])===JSON.stringify({growth:0,prefix:[5,1,14],low:[0,0,0,1],high:[0,0,1,0]}));
 add("growing first-three constraints",g.length===4&&g.every(x=>x.prefix[0]===9&&x.prefix[1]===13&&x.prefix[2]===4+9*x.high[2]));
 add("growing fourth reflected term positive",g.every(x=>(x.prefix[2]+x.high[3])%10>=3));
 add("native pending",I.native_acceptance===false);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
  scalar_evidence:{target:[10,3,8,0],complete_local_incoming:all,first_three: first},native_acceptance:false};
}

