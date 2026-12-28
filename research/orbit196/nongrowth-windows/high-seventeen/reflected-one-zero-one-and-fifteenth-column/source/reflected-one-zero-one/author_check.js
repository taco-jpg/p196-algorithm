function reviewReflected101(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[],findings=[],bodies=[];
 const check=(label,ok,detail={})=>{if(!ok)throw Error(label);checks.push({label,pass:true,...detail});};
 const src=input.source.raw,audit=input.audit.raw;U.exactPin(src,input.source.pin,"source");U.exactPin(audit,input.audit.pin,"audit");
 const sig=U.signature(src,"after_twelve_thirteen_guarded_profiles");
 check("Full30 public interface",sig.names.length===30,{names:sig.names});
 check("Only Foundation import",src.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("Exact101 low inlet",sig.header.includes("carry d i=1 ∧ carry u i=0 ∧ carry r i=1"));
 check("Exact two previous-Q modes",sig.header.includes("q (i-1)=3")&&sig.header.includes("q (i-1)=12"));
 check("Guard retained",sig.names.at(-1)==="hResidue"&&sig.header.includes("s i%5≠2 ∧ s i%5≠3"));
 check("No trust shortcuts",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\s/m.test(src+"\n"+audit));
 check("No warning suppression",!/warningAsError false|linter\.unusedVariables false/.test(src));
 check("Full imported audit application",audit.includes("exact "+input.module+".after_twelve_thirteen_guarded_profiles "+sig.names.join(" ")));
 check("Exactly one source axiom query",(src.match(/#print axioms /g)||[]).length===1);
 check("Full source audit query",audit.includes("#print axioms "+input.module+".after_twelve_thirteen_guarded_profiles"));
 for(const h of input.helpers){check("Literal reused helper "+h.name,U.decl(src,h.name)===h.body);}
 const newNames=[...src.matchAll(/^private theorem (narrow_(?:previous_three|previous_twelve|twelve_map|distinct_modes|four_q_profiles|sv_[49]|[dur]_(?:3|12)_(?:1|6|10|15)))\b/gm)].map(m=>m[1]);
 check("31 new scalar declarations",newNames.length===31&&new Set(newNames).size===31);
 for(const name of newNames){
  const s=U.signature(src,name);const d=U.decl(src,name);
  const propNames=s.groups.filter(g=>/[=≤≠∨∧]/.test(g.slice(g.indexOf(":")+1))).flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));
  check("Strict private proof parameter labels "+name,propNames.length>0&&propNames.every(n=>n.startsWith("_")),{proof_parameters:propNames});
  bodies.push({name,body:d,header:s.header,return_type:s.returnType});
 }
 const scalar=[];
 for(const row of input.rows){
  const back=row.mode===3?[0,1,1]:[1,0,0],low=[1,0,1],target=[row.u,row.r,row.q],out=[row.d,row.u,row.r];
  for(let k=0;k<3;k++){
   const name="narrow_"+["d","u","r"][k]+"_"+row.mode+"_"+row.q;
   const s=U.signature(src,name),b=U.decl(src,name);
   check("Actual linear contract "+name,s.header.includes(`10*n≤x+${low[k]}`)&&s.header.includes(`x+${low[k]}≤10*n+9`)&&s.header.includes(`10*${back[k]}≤x+bn`)&&s.header.includes(`x+bn≤10*${back[k]}+9`)&&s.header.includes(`${target[k]}+10*(n+${back[k]})=2*x+${low[k]}+bn`)&&s.returnType.trim()===`x=${out[k]} ∧ n=${row.l[k]} ∧ bn=${row.b[k]}`);
   const satisfying=[];
   for(let x=0;x<=19;x++)for(let n=0;n<=1;n++)for(let bn=0;bn<=1;bn++){
    if(10*n<=x+low[k]&&x+low[k]<=10*n+9&&10*back[k]<=x+bn&&x+bn<=10*back[k]+9&&target[k]+10*(n+back[k])===2*x+low[k]+bn){
     check("Scalar consequence "+name+":"+x+","+n+","+bn,x===out[k]&&n===row.l[k]&&bn===row.b[k]);satisfying.push([x,n,bn]);
    }
   }
   check("Nonvacuous scalar "+name,satisfying.length===1);
   scalar.push({name,natural_domain_bound:"_hBackHi with nonnegative bn and fixed back<=1 gives x<=19; _hn/_hbn give n,bn<=1.",tested_domain:80,satisfying,source_body:b});
  }
 }
 const qhits=[];
 for(let s=0;s<=9;s++)for(let q=0;q<=19;q++)for(let n=0;n<=1;n++)for(let b=0;b<=1;b++)for(let bn=0;bn<=1;bn++){
  if(10*n<=q+1&&10*b<=q+bn&&q+bn<=10*b+9&&(s<=4||s===9)&&s%5!==2&&s%5!==3&&s+10*n===q+3+b){
   const ok=(q===1&&b===0&&n===0&&s===4)||(q===6&&b===0&&n===0&&s===9)||(q===10&&b===1&&n===1&&s===4)||(q===15&&b===1&&n===1&&s===9);
   check("Q scalar consequence "+[s,q,n,b,bn].join(","),ok);qhits.push({s,q,n,b,bn});
  }
 }
 check("All four Q modes retain both next-Q back alternatives",qhits.length===8);
 for(const s of [4,9]){
  const hits=[];
  for(let v=0;v<=9;v++)for(let sn=0;sn<=1;sn++)for(let vn=0;vn<=1;vn++)for(let sbn=0;sbn<=9-s;sbn++)for(let vbn=0;vbn<=9;vbn++)
   if(s+sbn<=9&&v+vbn<=9&&10*sn<=s+1&&s+1<=10*sn+9&&10*vn<=v+1&&v+1<=10*vn+9&&v+10*sn===2*s+1+sbn){
    check("S/V scalar consequence "+[s,v,sn,vn,sbn,vbn].join(","),v===9&&sbn===0&&vbn===0&&sn===(s===4?0:1)&&vn===1);hits.push({v,sn,vn,sbn,vbn});
   }
  check("Nonvacuous S/V scalar "+s,hits.length===1);
  scalar.push({name:"narrow_sv_"+s,natural_domain_bound:"hSB bounds sbn<=9-s; hVB bounds v,vbn<=9; hSLo and hVLo then bound sn,vn<=1.",satisfying:hits,source_body:U.decl(src,"narrow_sv_"+s)});
 }
 const point=U.decl(src,"after_twelve_thirteen_guarded_profiles");
 const allRows=[];
 for(const row of input.rows){
  const back=row.mode===3?[0,1,1]:[1,0,0],vals=[row.d,row.u,row.r],next=[row.u,row.r,row.q],low=[1,0,1];
  check("Exact correlated NG row "+row.mode+"/"+row.q,vals.every((x,k)=>Math.floor((x+low[k])/10)===row.l[k]&&Math.floor((x+row.b[k])/10)===back[k]&&next[k]+10*(row.l[k]+back[k])===2*x+low[k]+row.b[k]));
  const prevLow=row.mode===3?0:1,prevBack=row.mode===3?0:1;
  check("Exact growing Q row "+row.mode+"/"+row.q,row.s+10*(row.ql+prevBack)===row.q+row.mode+prevLow+row.qb);
  check("Exact next S/V carries "+row.mode+"/"+row.q,9+10*row.sl===2*row.s+1&&Math.floor((row.s+1)/10)===row.sl);
  check("All three point helper calls "+row.mode+"/"+row.q,["d","u","r"].every(ch=>point.includes("have h"+ch.toUpperCase()+" := narrow_"+ch+"_"+row.mode+"_"+row.q)));
  check("Full14-field row retained "+row.mode+"/"+row.q,sig.returnType.includes(`d i=${row.d} ∧ u i=${row.u} ∧ r i=${row.r} ∧ q i=${row.q} ∧ s i=${row.s} ∧ backCarry d N (i+1)=${row.b[0]} ∧ backCarry u N (i+1)=${row.b[1]} ∧ backCarry r N (i+1)=${row.b[2]} ∧ backCarry q N i=${row.qb} ∧ carry d (i+1)=${row.l[0]} ∧ carry u (i+1)=${row.l[1]} ∧ carry r (i+1)=${row.l[2]} ∧ carry q (i+1)=${row.ql} ∧ carry s (i+1)=${row.sl}`));
  allRows.push(row);
 }
 const statements=[
 "Exact full30 retains six named functions, widths, six admissibilities, five SAME maps, all clocks, both Q predecessor modes and the residue guard.",
 "Only the Foundation module is imported. Prior165 is an API template, not a pending imported provider.",
 "All six primitive helper bodies are literal native-admitted f4dc copies.",
 "New scalar assumptions use honest underscore names; strict compiler warnings remain enabled.",
 "Q-profile domain bounds follow from actual assumptions, so finite checks cover all possible natural inputs to that scalar contract.",
 "All24 NG scalar contracts have exactly one permitted valuation after their explicit natural bounds.",
 "All eight correlated D/U/R/Q/S rows and low/back ports remain literal, including Q1 for the twelve mode.",
 "Both S4 and S9 force V9, S-next-back0, V-next-back0 and V-next-low1.",
 "Q-next-back is not fixed in the public output or used as a caller premise.",
 "The residue guard is still an explicit premise; the result is not asserted without it.",
 "No old14/15 data producer was executed and no DATA value is an assumption of the Lean theorem.",
 "Native compilation and independent source review are still pending."
 ];findings.push(...statements.map((text,i)=>({id:i+1,text})));
 return{schema:"p196-root370-reflected101-author-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",source:input.source.pin,audit:input.audit.pin,checks,findings,scalar_checks:scalar,q_profiles:{bounds:"s<=9 from hS; q<=19 from backHi and b<=1; n,b,bn<=1 explicit.",tested_domain:1600,satisfying:qhits},correlated_rows:allRows,actual_source_bodies:bodies,public_signature:sig,whole_native:0,old_DATA_replays:0};
}
