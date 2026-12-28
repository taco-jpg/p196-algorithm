function reviewThreeZeroBacks18(input){
 const{H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[],findings=[];const ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,ok:true});};
 for(const[name,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(name+" exact whole identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 const s=input.files.source.raw,a=input.files.audit.raw,t=input.files.helper_template.raw;
 const name="nongrowing_three_zero_backs_small",z=U.signature(s,name);
 ck("sole Foundation import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ck("sole public theorem",(s.match(/^theorem /gm)||[]).length===1);
 ck("complete original18 arguments",z.names.join(" ")==="d u r L i hd hu hr hi hDNG hUNG hDU hUR hDLow hULow hDBack hUBack hRBack");
 for(const g of["(hd : Admissible L d)","(hu : Admissible L u)","(hr : Admissible L r)","(hi : i<L)","(hDNG : carry d L=0)","(hUNG : carry u L=0)","(hDU : nextColumns d L i=u i)","(hUR : nextColumns u L i=r i)","(hDLow : carry d i=1)","(hULow : carry u i=0)","(hDBack : backCarry d L i=0)","(hUBack : backCarry u L i=0)","(hRBack : backCarry r L i=0)"])ck("exact premise "+g,z.groups.includes(g));
 for(const n of["ng_emission","ng_relation","low_bounds","back_bounds"])ck("literal prior helper "+n,U.decl(s,n)===U.decl(t,n));
 const ret="d i≤1 ∧ u i≤4 ∧\n    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧\n    u i=2*d i+1+backCarry d L (i+1) ∧\n    r i=2*u i+backCarry u L (i+1)";
 ck("full result retains exact correlations",z.returnType.trim()===ret);
 ck("full literal imported audit",a.includes("example"+z.binderText+":\n    "+ret+" := by\n  exact @P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall."+name+" "+z.names.join(" ")));
 ck("compile zero reports",(s.match(/^#print axioms /gm)||[]).length===0);
 ck("audit one correct report",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall."+name));
 ck("no escape",!/\b(sorry|admit|native_decide|unsafe)\b|\baxiom\s/.test(s+a));
 const body=U.decl(s,name);
 for(const x of["back_bounds d L i hd hi","back_bounds u L i hu hi","back_bounds r L i hr hi","ng_relation d L i hd hi hDNG","ng_relation u L i hu hi hUNG","rw [hDU] at hDRelation","rw [hUR] at hURelation","exact ⟨hDOne,hUFour,hDLowNext,hULowNext,hUExact,hRExact⟩"])ck("same-frame proof "+x,body.includes(x));
 let rows=0;const projected=new Set();
 for(let d=0;d<=9;d++)for(let db=0;db<=9-d;db++)for(let dn=0;dn<=1;dn++){
  if(!(10*dn<=d+1&&d+1<=10*dn+9))continue;
  const u=2*d+1+db-10*dn;if(u<0||u>9)continue;
  for(let ub=0;ub<=9-u;ub++)for(let un=0;un<=1;un++){
   if(!(10*un<=u&&u<=10*un+9))continue;
   const r=2*u+ub-10*un;if(r<0||r>9)continue;
   for(let rb=0;rb<=9-r;rb++){
    if(!(d<=1&&u<=4&&dn===0&&un===0&&u===2*d+1+db&&r===2*u+ub))throw Error("scalar counterexample");
    rows++;projected.add(JSON.stringify([d,u,r,dn,un,db,ub,rb]));
   }
  }
 }
 ck("complete finite scalar domain nonempty",rows>0);ck("no duplicate scalar valuations",projected.size===rows);
 findings.push("Three reflected-zero inequalities bound D,U,R and following reflected values by9.");
 findings.push("U-current low0 gives next low0; SAME U→R is R=2U+UbackNext, hence U<=4.");
 findings.push("D=9 would force next low1 and following reflected0, then U=9, contradicting U<=4.");
 findings.push("Thus next D low0; U=2D+1+DbackNext forces D<=1.");
 findings.push("Both exact identities remain; no additional phase is selected.");
 findings.push("Complete finite scalar checking uses bounds implied by the reflected equations; this remains source review, not kernel admission.");
 findings.push("Root reuses this point in its one-four5/14 direction; no duplicate lemma was created.");
 findings.push("Only point18 is reviewed; Support185 generic7/canonical7 consumers remain outside scope.");
 findings.push("Source0 versus imported-audit1 axiom reports require separate native controls.");
 return{schema:"p196-independent-three-zero-backs18-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,complete_scalar_valuations:rows,source:input.files.source.pin,audit:input.files.audit.pin,full_arity:18,expected_reports:{compile:0,audit:1},native:0,author_builder_replays:0};
}