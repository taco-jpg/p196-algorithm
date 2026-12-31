function makeTypeReader(){
 const prec={"∈":50,"↔":20,"→":25,"∨":30,"∧":35,"=":50,"≠":50,"≤":50,"<":50,"≥":50,">":50,"+":65,"-":65,"*":70,"/":70,"%":70};
 const right=new Set(["↔","→","∨","∧"]);
 function strip(s){let o="",i=0,d=0;while(i<s.length){if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(d&&s.slice(i,i+2)==="-/"){d--;i+=2;continue;}if(d){o+=s[i]==="\n"?"\n":" ";i++;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){o+=" ";i++;}continue;}o+=s[i++];}if(d)throw Error("comment");return o;}
 function tokenize(s){let out=[],pos=0;const r=/\s+|:=|[A-Za-z_][A-Za-z0-9_'.]*|\d+|[(){}[\],;:∀∃↔→∨∧¬∈=≠≤<≥>+\-*\/%]/gy;while(pos<s.length){r.lastIndex=pos;let m=r.exec(s);if(!m)throw Error("token "+s.slice(pos,pos+40));pos=r.lastIndex;if(!/^\s+$/.test(m[0]))out.push(m[0]);}return out;}
 function parse(text){
  let s=strip(text).trim(),lets=[];while(s.startsWith("let ")){let m=s.match(/^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([^\n]+)\n/);if(!m)throw Error("let");lets.push([m[1],parse(m[2])]);s=s.slice(m[0].length).trimStart();}
  let ts=tokenize(s),p=0;const peek=()=>ts[p],take=x=>{if(ts[p++]!==x)throw Error("expected "+x+" "+p);};
  function starts(t){return t==="("||t==="∀"||t==="∃"||/^[A-Za-z_0-9]/.test(t||"");}
  function atom(){let t=ts[p++];if(t==="¬")return["not",expr(80)];if(t==="("){let a=expr(0);take(")");return a;}if(t==="∀"||t==="∃"){let ns=[];while(peek()!==","&&peek()!==":"){if(!/^[A-Za-z_]/.test(peek()||""))throw Error("binder");ns.push(ts[p++]);}let ty=null;if(peek()===":"){p++;ty=expr(0);}take(",");let b=expr(0);for(let k=ns.length-1;k>=0;k--)b=["bind",t,ns[k],ty,b];return b;}if(/^\d+$/.test(t||""))return["num",t];if(/^[A-Za-z_][A-Za-z0-9_'.]*$/.test(t||""))return["id",t];throw Error("atom "+t);}
  function expr(min){let a=atom();while(p<ts.length){let op=peek();if(starts(op)&&90>=min){a=["app",a,expr(91)];continue;}let bp=prec[op];if(bp===undefined||bp<min)break;p++;a=["op",op,a,expr(bp+(right.has(op)?0:1))];}return a;}
  let a=expr(0);if(p!==ts.length)throw Error("unconsumed "+ts.slice(p,p+8));for(let k=lets.length-1;k>=0;k--)a=["let",lets[k][0],lets[k][1],a];return a;
 }
 function declaration(text,name){
  let c=strip(text),m=new RegExp("^(?:private )?(theorem|def)\\s+"+name+"\\b","m").exec(c);if(!m)throw Error("missing "+name);
  let p=m.index+m[0].length,groups=[];const ws=()=>{while(/\s/.test(c[p]||""))p++;};ws();
  while(c[p]==="("){let begin=++p,d=1;while(d&&p<c.length){if(c[p]==="(")d++;if(c[p]===")")d--;p++;}if(d)throw Error("group");let g=c.slice(begin,p-1),q=0,depth=0;for(;q<g.length;q++){if(g[q]==="(")depth++;if(g[q]===")")depth--;if(g[q]===":"&&!depth)break;}if(q===g.length)throw Error("type");let ty=g.slice(q+1).trim();for(let n of g.slice(0,q).trim().split(/\s+/))groups.push({name:n,type:ty,ast:parse(ty)});ws();}
  if(c[p++]!==":")throw Error("result");let begin=p,d=0;while(p<c.length){if(c[p]==="(")d++;if(c[p]===")")d--;if(!d&&c.slice(p,p+2)===":="&&!/\blet\s+\w+\s*$/.test(c.slice(begin,p)))break;p++;}if(p===c.length)throw Error("body");let result=c.slice(begin,p).trim(),rest=c.slice(p+2),next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);
  return{name,kind:m[1],groups,result,resultAst:parse(result),body:rest.slice(0,next?next.index:rest.length).trim(),header:c.slice(m.index,p)};
 }
 function normalizer(defs){
  let fresh=0;
  function norm(a,env=new Map()){let k=a[0];if(k==="id")return env.has(a[1])?env.get(a[1]):defs[a[1]]&&defs[a[1]].params.length===0?norm(defs[a[1]].ast,env):["free",a[1]];if(k==="not")return["not",norm(a[1],env)];if(k==="num")return a;if(k==="let"){let e=new Map(env);e.set(a[1],norm(a[2],env));return norm(a[3],e);}if(k==="bind"){let id=fresh++,ty=a[3]===null?null:norm(a[3],env),e=new Map(env);e.set(a[2],["bound",id]);return["bind",a[1],id,ty,norm(a[4],e)];}if(k==="op")return["op",a[1],norm(a[2],env),norm(a[3],env)];if(k==="app"){let args=[],h=a;while(h[0]==="app"){args.unshift(h[2]);h=h[1];}let f=norm(h,env);args=args.map(x=>norm(x,env));if(f[0]==="free"&&defs[f[1]]){let d=defs[f[1]],e=new Map();if(args.length<d.params.length)throw Error("partial "+f[1]);d.params.forEach((n,i)=>e.set(n,args[i]));f=norm(d.ast,e);args=args.slice(d.params.length);}return args.reduce((x,y)=>["app",x,y],f);}throw Error("AST "+k);}
  function canon(a,stack=[]){if(a[0]==="bound"){let p=stack.lastIndexOf(a[1]);if(p<0)throw Error("escaped bound");return["bound",stack.length-1-p];}if(a[0]==="bind")return["bind",a[1],a[3]===null?null:canon(a[3],stack),canon(a[4],[...stack,a[2]])];return a.map(x=>Array.isArray(x)?canon(x,stack):x);}
  return a=>canon(norm(a));
 }
 function defFrom(text,name){let d=declaration(text,name);if(d.kind!=="def")throw Error("not def");return{params:d.groups.map(g=>g.name),ast:parse(d.body),raw:d};}
 return{strip,parse,declaration,normalizer,defFrom};
}
function expandListLiterals(text) {
 function scan(s) {
  let out="";
  for(let i=0;i<s.length;i++){
   if(s[i]!=="["){out+=s[i];continue;}
   let depth=1,j=i+1;
   for(;j<s.length&&depth;j++){if(s[j]==="[")depth++;if(s[j]==="]")depth--;}
   if(depth)throw Error("Unclosed list literal");
   const inner=s.slice(i+1,j-1),parts=[];let level=0,start=0;
   for(let k=0;k<inner.length;k++){
    if("([".includes(inner[k]))level++;
    if(")]".includes(inner[k]))level--;
    if(inner[k]===","&&level===0){parts.push(inner.slice(start,k).trim());start=k+1;}
   }
   if(inner.trim())parts.push(inner.slice(start).trim());
   if(parts.some(p=>!p))throw Error("Empty list element");
   let term="List.nil";
   for(let k=parts.length-1;k>=0;k--)term="(List.cons ("+scan(parts[k])+") "+term+")";
   out+=term;i=j-1;
  }
  return out;
 }
 return scan(text);
}

function scheduledTypeSyntax(s){
 s=s.replace(/\(prefixFrontier\s+([A-Za-z_]\w*)\s+([A-Za-z_]\w*)\)\.flatMap\s+(?:SevenColumn\.)?overflowPred/g,"List.flatMap SevenColumn.overflowPred (prefixFrontier $1 $2)");
 s=s.replace(/\b([A-Za-z_]\w*)\.getD\b/g,"List.getD $1");
 s=s.replace(/\b([A-Za-z_]\w*)\.length\b/g,"(List.length $1)");
 s=s.replace(/(?<![A-Za-z0-9_.])overflowPred\b/g,"SevenColumn.overflowPred");
 return expandListLiterals(s);
}
function scheduledNatAnnotations(a){
 if(!Array.isArray(a))return a;
 if(a[0]==="bind"){
  let ty=a[3];
  if(ty===null){if(!/^(?:i|j|k|m|b|s|_literal[0-9]+)$/.test(a[2]))throw Error("untyped binder "+a[2]);ty=["id","Nat"];}
  return["bind",a[1],a[2],scheduledNatAnnotations(ty),scheduledNatAnnotations(a[4])];
 }
 return a.map(x=>Array.isArray(x)?scheduledNatAnnotations(x):x);
}

function incomingSyntax(s){s=scheduledTypeSyntax(s);s=s.replace(/([∀∃])((?:\s*\([^()]+\))+)\s*,/g,(_,q,groups)=>[...groups.matchAll(/\(([^()]+)\)/g)].map(m=>q+" "+m[1]+", ").join(""));s=s.replace(/\bDirect196Nongrowth\.GlobalFrontier\.NongrowthRun\b/g,"NongrowthRun").replace(/\bDirect196Nongrowth\.FullProfiledFrontier\.FullProfiledRun\b/g,"FullProfiledRun").replace(/\bDecimalDigits\.carry\b/g,"carry");return s;}

function normalizeDefinitionalNot(a){if(!Array.isArray(a))return a;if(a[0]==="not")return ["op","→",normalizeDefinitionalNot(a[1]),["free","False"]];return a.map(x=>Array.isArray(x)?normalizeDefinitionalNot(x):x);}


function structuralCanonical(ast, definitions){
 let fresh=0;
 function norm(a,env){
  if(a[0]==="id"){if(env.has(a[1]))return env.get(a[1]);if(definitions[a[1]]&&definitions[a[1]].params.length===0)return norm(definitions[a[1]].ast,new Map());return["free",a[1]];}
  if(a[0]==="num")return a;
  if(a[0]==="not")return["not",norm(a[1],env)];
  if(a[0]==="op")return["op",a[1],norm(a[2],env),norm(a[3],env)];
  if(a[0]==="bind"){const id=fresh++,ty=a[3]===null?null:norm(a[3],env),next=new Map(env);next.set(a[2],["bound",id]);return["bind",a[1],id,ty,norm(a[4],next)];}
  if(a[0]==="let"){const value=norm(a[2],env),id=fresh++,next=new Map(env);next.set(a[1],["bound",id]);return["let",id,value,norm(a[3],next)];}
  if(a[0]==="app"){
   const args=[];let h=a;while(h[0]==="app"){args.unshift(h[2]);h=h[1];}const values=args.map(x=>norm(x,env));
   if(h[0]==="id"&&!env.has(h[1])&&definitions[h[1]]){const d=definitions[h[1]];if(values.length<d.params.length)throw Error("Partial predicate");const next=new Map(d.params.map((x,j)=>[x,values[j]]));return values.slice(d.params.length).reduce((v,x)=>["app",v,x],norm(d.ast,next));}
   return values.reduce((v,x)=>["app",v,x],norm(h,env));
  }throw Error("Unsupported AST "+a[0]);
 }
 function canon(a,stack){
  if(a[0]==="bound"){const k=stack.lastIndexOf(a[1]);if(k<0)throw Error("Escaped bound");return["bound",stack.length-1-k];}
  if(a[0]==="bind")return["bind",a[1],a[3]===null?null:canon(a[3],stack),canon(a[4],stack.concat(a[2]))];
  if(a[0]==="let")return["let",canon(a[2],stack),canon(a[3],stack.concat(a[1]))];
  return a.map(x=>Array.isArray(x)?canon(x,stack):x);
 }return canon(norm(ast,new Map()),[]);
}
function fullDeclarationAst(d){return d.groups.reduceRight((body,g)=>["bind","∀",g.name,g.ast,body],d.resultAst);}


function checkFourteenFourth(i,H,R,F){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass)=>{checks.push({name,pass:!!pass});if(i.observe)i.observe(checks);if(!pass)throw Error(name);};
 for(const k of ["source","audit","experiment","types","mapping"])check("whole exact "+k,eq(H.fingerprint(i[k].raw),i[k].pin));
 const s=i.source.raw,a=i.audit.raw,E=JSON.parse(i.experiment.raw),T=JSON.parse(i.types.raw),M=JSON.parse(i.mapping.raw);
 check("retained experiment identity",i.experiment.pin.git_blob_sha1==="5cf164731ceeccdd7379ffad8c9070d8c64ea28d"&&i.experiment.pin.bytes===279122);
 check("recorded counts retained without execution",E.experiment.cells===3648&&E.experiment.compatible===112&&E.experiment.all_rows.length===112&&E.experiment.selected_rows.length===20);
 check("once-only code retained as inert provenance",M.original_step_code===E.experiment_code&&M.runtime_evaluation_of_experiment===0&&M.arithmetic_truth_table_checks===0);
 check("prescribed head and growth schedules",E.experiment_code.includes("heads=[14,5,11,2,5,11],growth=[1,0,1,0,0]"));
 check("original backward carry recursion retained",E.experiment_code.includes("for(let j=3;j>=0;j--)hi[j]=Math.floor((q[j]+hi[j+1])/10)"));
 check("original forward carry recursion retained",E.experiment_code.includes("const low=[0];for(let j=0;j<4;j++)low.push(Math.floor((q[j]+low[j])/10))"));
 check("original initial-pair correlation retained",E.experiment_code.includes("initials=[[8,18],...[0,1,2,3,9].map(y=>[17,y])]"));
 check("exact source Std-only import",eq([...s.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),["Std"]));
 check("exact full-audit target import",eq([...a.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),["Actual196FourteenEntryFourthColumnScalarCore"]));
 check("no unsafe proof construct",!/\b(sorry|admit|native_decide|unsafe|implemented_by|axiom)\b/.test(R.strip(s)));
 check("resource options not enlarged",eq(s.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
 check("one public theorem one public predicate",([...s.matchAll(/^theorem /gm)]).length===1&&([...s.matchAll(/^def /gm)]).length===1);
 check("six private certificate declarations",([...s.matchAll(/^private theorem closed_/gm)]).length===6);
 const d=R.defFrom(s,"FourteenFourthLaw"),sp=R.declaration(s,"fourteen_entry_fourth_column_scalar"),ap=R.declaration(a,"fourteen_entry_fourth_column_scalar_literal");
 check("eight exact Nat parameters",eq(d.params,["x","y","z","a","b","c","d","e"])&&d.raw.groups.every(x=>x.type==="Nat"));
 check("fifteen complete outer inputs",sp.groups.length===15&&ap.groups.length===15);
 check("exact outer telescope source/full",eq(sp.groups,ap.groups));
 check("all initial correlation and six bounds explicit",sp.groups[8].name==="initial"&&sp.groups[8].type==="(x = 8 ∧ y = 18) ∨ (x = 17 ∧ (y ≤ 3 ∨ y = 9))"&&eq(sp.groups.slice(9).map(x=>x.type),["z ≤ 18","a ≤ 1","b ≤ 1","c ≤ 1","d ≤ 1","e ≤ 1"]));
 const sourceType=F.structuralCanonical(F.fullDeclarationAst(sp),{FourteenFourthLaw:{params:d.params,ast:d.ast}});
 const auditType=F.structuralCanonical(F.fullDeclarationAst(ap),{FourteenFourthLaw:{params:d.params,ast:d.ast}});
 check("complete alpha-safe type equality",eq(sourceType,auditType));
 check("full current canonical type retained",eq(sourceType,T.interfaces[0].complete_canonical_type));
 check("complete type uses current exact definition",eq(d.ast,T.definitions.FourteenFourthLaw.ast)&&eq(d.params,T.definitions.FourteenFourthLaw.params));
 const lets=[...d.raw.body.matchAll(/^\s*let\s+(\w+)\s*:=\s*(.*)$/gm)].map(x=>[x[1],x[2]]);
 check("all55 computation lets explicit",lets.length===55&&new Set(lets.map(x=>x[0])).size===55);
 const values=Object.fromEntries(lets),schedules=[["i",["14","x","y","z"],"a",1,"p"],["p",["p0","p1","p2","p3"],"b",0,"r"],["r",["r0","r1","r2","r3"],"c",1,"s"],["s",["s0","s1","s2","s3"],"d",0,"v"],["v",["v0","v1","v2","v3"],"e",0,"q"]];
 const compact=x=>x.replace(/\s+/g,"");
 for(const [stem,row,bit,g,out] of schedules){
  const [u0,u1,u2,u3]=row;
  const expected={
   [stem+"H3"]:"("+u3+"+"+bit+")/10",[stem+"H2"]:"("+u2+"+"+stem+"H3)/10",[stem+"H1"]:"("+u1+"+"+stem+"H2)/10",[stem+"H0"]:"("+u0+"+"+stem+"H1)/10",
   [stem+"L1"]:"("+u0+"+0)/10",[stem+"L2"]:"("+u1+"+"+stem+"L1)/10",[stem+"L3"]:"("+u2+"+"+stem+"L2)/10",
   [out+"0"]:g?u0+"%10+1":u0+"%10+("+u0+"+"+stem+"H1)%10",
   [out+"1"]:"("+u1+"+"+stem+"L1)%10+("+(g?u0:u1)+"+"+stem+(g?"H1":"H2")+")%10",
   [out+"2"]:"("+u2+"+"+stem+"L2)%10+("+(g?u1:u2)+"+"+stem+(g?"H2":"H3")+")%10",
   [out+"3"]:"("+u3+"+"+stem+"L3)%10+("+(g?u2:u3)+"+"+(g?stem+"H3":bit)+")%10"
  };
  for(const [name,term] of Object.entries(expected))check("original folded formula "+name,compact(values[name]??"")===term);
 }
 const expectedGuards=["iH0 = 1","p0 = 5","pH0 = 0","r0 = 11","rH0 = 1","s0 = 2","sH0 = 0","v0 = 5","vH0 = 0","q0 = 11","r1 = 7","(r2 = 2 ∨ r2 = 16)","q1 = 9","q2 = 9"];
 const tail=d.raw.body.slice(d.raw.body.indexOf("  iH0 = 1")).trim().split(/→/).map(x=>x.trim());
 check("exact fourteen compatibility implications",tail.length===15);
 for(let k=0;k<14;k++)check("retained compatibility guard "+k,tail[k]===expectedGuards[k]);
 check("exact restricted scalar conclusion",tail[14]==="x = 8 ∧ y = 18 ∧ r2 = 16 ∧ q3 ≤ 9");
 check("complete literal repeats all computations/guards",ap.result.trim()===d.raw.body.trim());
 const cases=[[8,18,"eight_eighteen"],[17,0,"seventeen_zero"],[17,1,"seventeen_one"],[17,2,"seventeen_two"],[17,3,"seventeen_three"],[17,9,"seventeen_nine"]];
 for(const [x,y,name] of cases){
  const exact="private theorem closed_"+name+" :\n    ∀ (z : Fin 19) (a b c d e : Fin 2),\n      FourteenFourthLaw "+x+" "+y+" z.val a.val b.val c.val d.val e.val := by\n  unfold FourteenFourthLaw\n  decide";
  check("closed bounded certificate "+name,s.split(exact).length===2);
 }
 check("six exact finite transports",["fz","fa","fb","fc","fd","fe"].every(n=>sp.body.includes("let "+n+" : Fin "))&&(sp.body.match(/Nat.lt_succ_of_le/g)||[]).length===6);
 check("public complete initial support split",sp.body.includes("rcases initial with ⟨rfl, rfl⟩ | ⟨rfl, ySupport⟩")&&sp.body.includes("y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 9"));
 check("public calls all six certificates",cases.every(x=>sp.body.includes("exact closed_"+x[2]+" fz fa fb fc fd fe")));
 check("one finite Nat support omega only",(sp.body.match(/\bomega\b/g)||[]).length===1&&!/\bdecide\b/.test(sp.body));
 check("literal exact application of original theorem",ap.body.includes("exact P196.Research.Actual196FourteenEntryFourthColumnScalar.fourteen_entry_fourth_column_scalar\n    x y z a b c d e initial zBound aBound bBound cBound dBound eBound"));
 check("source two exact query outputs",eq(s.split("\n").filter(x=>x.startsWith("#")),["#check P196.Research.Actual196FourteenEntryFourthColumnScalar.fourteen_entry_fourth_column_scalar","#print axioms P196.Research.Actual196FourteenEntryFourthColumnScalar.fourteen_entry_fourth_column_scalar"]));
 check("audit two exact query outputs",eq(a.split("\n").filter(x=>x.startsWith("#")),["#check P196.Research.Actual196FourteenEntryFourthColumnScalarLiteralAudit.fourteen_entry_fourth_column_scalar_literal","#print axioms P196.Research.Actual196FourteenEntryFourthColumnScalarLiteralAudit.fourteen_entry_fourth_column_scalar_literal"]));
 check("dedup preserves Root inspected distinct phase",E.dedup.inspected_distinct_old_source==="15ea6189495e64130969005bb462067952f08d44"&&E.dedup.old_experiment_rerun===false);
 return{status:"PASS_CURRENT_SCALAR_SOURCE_AUTHOR_STRUCTURE_TYPE_AND_FORMULA_CHECKS",current_comparisons:checks.length,checks,arithmetic_enumeration_executions:0,experiment_code_executions:0,recorded_compatible_rows_not_recomputed:112,native_execution:0,provider_execution:0};
}

function checkCurrentFourteenFourth(input,H) { return checkFourteenFourth(input,H,makeTypeReader(),{structuralCanonical,fullDeclarationAst}); }
