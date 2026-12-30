function checkSource252Current(ctx) {
 const src=ctx.source,aud=ctx.audit,old=ctx.parent251,defs=makeDefinitions(ctx.definition_sources.concat([src]));
 const names=["same_triple_nine_low110_has_finite_first_escape","same_matched_six_eighteen_return_eight_nine_finite_escape","same_small_low110_four_six_eleven_base_six_eight_nine_finite_escape"];
 const rows=[],add=(name,pass)=>{rows.push({name,pass});if(!pass)throw Error(name);};
 const canon=x=>JSON.stringify(canonicalAst(x));
 for(let n=0;n<names.length;n++){
  const name=names[n],d=literalDeclaration(src,name),l=literalDeclaration(aud,"literal_"+name);
  const args=binders(d.header),litargs=binders(l.header),arity=[18,17,17][n];
  add(name+": full public/literal arity",args.length===arity&&litargs.length===arity);
  for(let i=0;i<args.length;i++){
   add(name+": binder "+i+" name",args[i].name===litargs[i].name);
   add(name+": binder "+i+" complete expanded type",canon(expand(args[i].type,defs))===canon(litargs[i].type));
  }
  add(name+": whole complete result",canon(expand(parseLean(d.result),defs))===canon(parseLean(l.result)));
  add(name+": no residual project predicate in literal inputs/result",!lexLean(l.header+" "+l.result).some(x=>Object.hasOwn(defs,x)));
 }
 for(const [oldname,newname] of [["same_matched_six_eighteen_return_residual_next_support",names[1]],["same_small_low110_four_six_eleven_base_six_residual_next_support",names[2]]]){
  const x=literalDeclaration(old,oldname),y=literalDeclaration(src,newname),a=binders(x.header),b=binders(y.header);
  add(newname+": exact original17 input count",a.length===17&&b.length===17);
  for(let i=0;i<a.length;i++)add(newname+": original input type "+i,canon(a[i].type)===canon(b[i].type));
  const result=parseLean(y.result);add(newname+": entire original251 result retained left",result.k==="op"&&result.op==="∧"&&canon(result.a)===canon(parseLean(x.result)));
 }
 const oldDefs=definitionBlocks(old),newDefs=definitionBlocks(src);
 for(const [o,n] of [["BaseTwoExhaustiveFiniteReturnWithSixNextSupport","BaseTwoExhaustiveFiniteReturnWithSixFiniteEscape"],["LowerFourFirstMatchedExitWithBaseTwoSixNextSupport","LowerFourFirstMatchedExitWithBaseTwoSixFiniteEscape"]]){
  const x=oldDefs.find(d=>d.name===o),y=newDefs.find(d=>d.name===n);let p=x.ast,q=y.ast;
  add(n+": exact public parameters",JSON.stringify(x.params)===JSON.stringify(y.params));
  while(p.k==="∃"){add(n+": same bound witness "+p.v,q.k==="∃"&&q.v===p.v);p=p.body;q=q.body;}
  add(n+": whole prior witness body is the first conjunct",q.k==="op"&&q.op==="∧"&&canon(q.a)===canon(p));
 }
 add("sole project import exact251",JSON.stringify(src.match(/^import .*$/gm))===JSON.stringify(["import OneEightLow111FourBaseSixResidualNextSupport"]));
 add("three source checks and three axiom queries",src.match(/^#check /gm)?.length===3&&src.match(/^#print axioms /gm)?.length===3);
 add("three full literal checks and axiom queries",aud.match(/^#check /gm)?.length===3&&aud.match(/^#print axioms /gm)?.length===3);
 add("no admitted proof escape tokens",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*/gm,"")));
 const grab=(s,name)=>{const ms=[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:def|theorem)\s+(\w+)/gm)],n=ms.findIndex(x=>x[1]===name);if(n<0)throw Error(name);return s.slice(ms[n].index,ms[n+1]?.index??s.indexOf("#check",ms[n].index)).trim();};
 for(const name of names){const d=grab(src,name);add(name+": no public omega/native/decide proof",!/\b(omega|native_decide|decide)\b/.test(d.slice(d.indexOf(":= by"))));}
 for(const n of ["row_bit","row_high","row_ng","inside_extended","row_low"])add("exact251 helper copy "+n,grab(src,n)===grab(old,n));
 add("exact231 room helper copy",grab(src,"room_after_nonhead")===grab(ctx.reference231,"room_after_nonhead"));
 const definitions=src.slice(src.indexOf("def TripleNinePairAt"),src.indexOf("def BaseTwoExhaustiveFiniteReturnWithSixFiniteEscape"));
 add("exact declared actual c preserved in every frame",definitions.includes("carry R (L-(i+1))=c ∧ Q i+9*c=18"));
 add("finite interval includes both ends",definitions.includes("start≤s → s≤finish → TripleNineLow110Frame"));
 add("edge interval stops strictly before finish",definitions.includes("start≤s → s<finish → TripleNineLow110Edge"));
 add("honest strict exit-column room",definitions.includes("start≤finish ∧ finish+1<W"));
 add("no invented finish+2 bound in new finite definitions",!definitions.includes("finish+2<W"));
 add("actual matched1/U4 escape retained",definitions.includes("Matched P W j 1 ∧ U j=4"));
 add("actual c1 Lower2 escape retained",definitions.includes("c=1 ∧ LowerMismatch P W j ∧ U j=2"));
 add("actual c1 matched0/U3 escape retained",definitions.includes("c=1 ∧ Matched P W j 0 ∧ U j=3"));
 add("exact accepted reflected-one consumer",src.includes("same_head_ten_lower_reflected_one P U W L j\n      hP hU hLW hGrowP hPU hP0 room selectedNext.2"));
 add("all three new row aliases explicitly typed",["change T j=(U j+carry U j)%10+(U j+a)%10 at step","change R j=(T j+carry T j)%10+(T j+b)%10 at step","change Q j=(R j+carry R j)%10+(R j+d)%10 at step"].every(x=>src.includes(x)));
 add("finite fuel decreases before recursion",src.includes("ih (start+1) nextBound nextFrame"));
 add("finish=start immediate exit retained",src.includes("⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩"));
 add("same later witness directly unpacked and rebuilt",src.includes("obtain ⟨finish,base,parentBody,atSix⟩ := state\n  refine ⟨finish,base,⟨parentBody,atSix⟩,?_⟩"));
 add("same first witness directly unpacked and rebuilt",src.includes("obtain ⟨finish,parentBody,atSix⟩ := previous.2 qFour uSix qEleven\n  refine ⟨finish,⟨parentBody,atSix⟩,?_⟩"));
 add("no new scalar-table command or declarations axioms",!/^#(?:eval|reduce)|^axiom |^unsafe /m.test(src));
 add("bounded original options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(x=>src.includes(x)));
 add("no unavailable Nat.reduceEq",!src.includes("Nat.reduceEq"));
 add("no reserved cases local binder",!/\bhave cases\b/.test(src));
 const scalar=[];
 for(let u=2;u<=9;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let d=0;d<=1;d++)for(let c=0;c<=1;c++){
  const t=(u+1)%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+d)%10;
  const premise=Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===0&&Math.floor((r+d)/10)===c;
  const conclusion=(u===9&&t===9&&r===9&&a===0&&b===0&&d===c&&q+9*c===18&&Math.floor((u+1)/10)===1&&Math.floor((t+1)/10)===1&&Math.floor(r/10)===0)||
   (u===4&&t===9&&r===9&&a===0&&b===0&&d===c&&q+9*c===18&&Math.floor((u+1)/10)===0&&Math.floor((t+1)/10)===1&&Math.floor(r/10)===0)||
   (u===3&&c===1&&t===7+a&&r===15+2*a+b&&q===10+4*a+2*b+d&&Math.floor((u+1)/10)===0&&Math.floor((t+1)/10)===0&&Math.floor(r/10)===1)||
   (u===2&&c===1&&t===5+a&&r===11+2*a+b&&q===2+4*a+2*b+d&&Math.floor((u+1)/10)===0&&Math.floor((t+1)/10)===0&&Math.floor(r/10)===1);
  scalar.push({u,t,r,q,a,b,d,c,premise,conclusion,pass:!premise||conclusion});
 }
 if(scalar.some(x=>!x.pass))throw Error("numeric scalar mismatch");
 return {rows,scalar,old_suites_executed:false,native_execution:false};
}
