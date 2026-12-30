function reviewOneFourFiveFourteen(input){
 const{H,U}=new Function(input.engine+input.parser+"return {H,U};")();const checks=[],findings=[];
 const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,ok:true});};
 for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" exact identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 const s=input.files.source.raw,a=input.files.audit.raw,t=input.files.template.raw,meta=JSON.parse(input.files.metadata.raw);
 for(const[n,arity]of[["after_fifteen_nine_twelve_thirteen",29],["three_growing_five_fourteen_next_corridor",19]]){
 const z=U.signature(s,n);ck(n+" full arity",z.names.length===arity);ck(n+" literal complete imported audit",a.includes("example"+z.binderText+" : "+z.returnType+" := by\n  exact P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen."+n+" "+z.names.join(" ")));ck(n+" metadata matches",meta.endpoints.find(x=>x.name===n).header===z.header);}
 ck("Foundation-only import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ck("two public endpoints",(s.match(/^theorem /gm)||[]).length===2);
 ck("no proof escape",!/\b(sorry|admit|native_decide|unsafe)\b|\baxiom\s/.test(s+a));
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints",...input.reused_helpers])ck("literal helper reuse "+n,U.decl(s,n)===U.decl(t,n));
 const f=U.signature(s,"after_fifteen_nine_twelve_thirteen").header;
 ck("actual future low101? exact100111",f.includes("carry d i=1 ∧ carry u i=0 ∧ carry r i=0")&&f.includes("carry q i=1 ∧ carry s i=1 ∧ carry v i=1"));
 ck("current reflected10100",f.includes("backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1"));
 ck("correlated12 row",f.includes("d i=12 ∧ u i=5 ∧ r i=11 ∧ q i=3")&&f.includes("backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1"));
 ck("correlated13 row",f.includes("d i=13 ∧ u i=8 ∧ r i=16 ∧ q i=12")&&f.includes("backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0"));
 ck("no new guard",!f.includes("DoubleLowGuard")&&!f.includes("hResidue"));
 const g=U.signature(s,"three_growing_five_fourteen_next_corridor").header;
 ck("growing exact A9 E14 inlet",g.includes("a i=9 ∧ e i=14"));
 ck("D options are conclusion-side implication",g.includes("((d (i+1)=12 ∨ d (i+1)=13) →"));
 ck("generic lower bound before options",g.includes("9≤d (i+1) ∧ a (i+1)+5=d (i+1)"));
 ck("separate existing18 is not duplicated",!s.includes("theorem two_nongrowing_zero_back_small")&&!s.includes("theorem nongrowing_three_zero_backs_small"));
 const profiles=[];for(let d=9;d<=18;d++)for(let db=0;db<=1;db++){
  const dl=Math.floor((d+1)/10);const u=2*d+1+db-10*(dl+1);if(u<0||u>9)continue;
  for(let ub=0;ub<=1;ub++){if(u+ub>9)continue;const ul=Math.floor(u/10),r=2*u+ub-10*ul;if(r<9||r>18)continue;
   for(let rb=0;rb<=1;rb++){if(r+rb<10||r+rb>19)continue;const rl=Math.floor(r/10),q=2*r+rb-10*(rl+1);if(q!==3&&q!==12)continue;
    for(let qb=0;qb<=1;qb++){const qback=Math.floor((q+qb)/10),qlow=Math.floor((q+1)/10),ss=q+15+1+qback-10*(qlow+1);if(ss!==9)continue;
    const row=[d,u,r,q,dl,ul,rl,db,ub,rb,qback,qlow,qb];profiles.push(row);
    if(!(JSON.stringify(row.slice(0,12))===JSON.stringify([12,5,11,3,1,0,1,0,1,1,0,0])||JSON.stringify(row.slice(0,12))===JSON.stringify([13,8,16,12,1,0,1,1,0,0,1,1])))throw Error("future row counterexample");
   }}
  }
 }
 ck("four exact future rows retaining Q-after freedom",profiles.length===4);
 let growing=0,refined=0;const nextValues=new Set();
 for(const[p,l,pb]of[[5,0,0],[14,1,1]])for(let x=0;x<=18;x++)for(let n=0;n<=1;n++)for(let b=0;b<=1;b++)for(let bn=0;bn<=1;bn++){
  if(!(10*n<=x+l&&x+l<=10*n+9&&10*b<=x+bn&&x+bn<=10*b+9))continue;
  const aa=x+p+l+b-10*(n+pb);if(aa<0||aa>9)continue;const ee=aa+9;if(ee>18)continue;
  for(let eb=0;eb<=1;eb++)for(let ebn=0;ebn<=1;ebn++){
   if(!(10*eb<=ee+ebn&&ee+ebn<=10*eb+9))continue;
   const el=Math.floor((ee+1)/10),dd=ee+14+1+eb-10*(el+1);if(dd<0)continue;
   if(!(dd>=9&&aa+5===dd&&aa>=4&&aa<=9&&eb===1&&el===1))throw Error("growing lower counterexample");growing++;
   if(dd===12||dd===13){if(!([2,3,11,12].includes(x)&&[7,8].includes(aa)&&n===b))throw Error("growing refinement counterexample");nextValues.add(x);refined++;}
  }
 }
 ck("growing base nonempty",growing>0);ck("refinement nonempty",refined>0);ck("all four F-next values retained",JSON.stringify([...nextValues].sort((a,b)=>a-b))==="[2,3,11,12]");
 findings.push("The forward29 SAME rows are12/5/11/3 or13/8/16/12 with exact next lower/reflected bits.");
 findings.push("Q-after reflected bit remains free in both rows.");
 findings.push("Growing19 derives A-next>=4, E-next=A-next+9, D-next=A-next+5>=9 without a D-next premise.");
 findings.push("Only its conclusion-side D-next12/13 condition yields F-next2/3/11/12 and A-next7/8.");
 findings.push("No new S14 guard is introduced.");
 findings.push("The competing all-zero-reflected bound is reused from Support185 existing full18; no duplicate local15 lemma was created.");
 findings.push("Private proof structure uses narrow scalar lemmas and explicit result construction.");
 findings.push("Bounded new-row DATA checks supplement source inspection; native and consumer attachment remain pending.");
 return{schema:"p196-one-four-five-fourteen-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,future_profiles:profiles,growing_rows:growing,refined_rows:refined,source:input.files.source.pin,audit:input.files.audit.pin,native:0,old_producer_replays:0};
}